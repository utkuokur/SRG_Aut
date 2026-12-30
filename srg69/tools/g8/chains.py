"""Stabilizer-chain certificates for |Aut U| of Borcherds' 665 odd unimodular lattices U of rank 25.

S = all vectors of norm <= c (c = 3; 4 for Leech + Z), invariant under Aut U.  For a base b_1..b_25 in S
(spanning Q^25) with pointwise stabilizers A_i of b_1..b_{i-1}, |Aut U| = prod_i |A_i b_i|, and A_i b_i lies in the
class C_i of b_i: the v in S with the same norm and the same inner products with b_1..b_{i-1} ("linear test"), and,
at levels marked refined, the same value of an A_i-invariant function of v (see `refine`).  The certificate is
exact when prod |C_i| = |Aut U|.

The base is chosen with the true orbits: generators of Aut U from PARI's qfauto, orbits of the stabilizers from GAP.
Neither is trusted: the certificate is the base and the counts, which the Lean kernel recomputes.

usage: chains.py borcherds_norm4.txt OUTDIR [--c4] [--free] ROWS...   (ROWS: k or a:b; --c4: S = norm <= 4 for all
ROWS; --free: choose the base without the automorphism group, see `build_free`)"""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from lattices import read_rows, ii251, row_gram, short_vectors, pari, gp
from sage.all import libgap
from cysignals.alarm import alarm, AlarmInterrupt, cancel_alarm
from cypari2.handle_error import PariError

# after this time PARI's qfauto is abandoned and the base is chosen without the group (TIME_FACTOR: environment)
QFAUTO_SECONDS = int(900 * float(os.environ.get('TIME_FACTOR') or 1))


def perms_of(Gn, S):
    """Generators of Aut (PARI qfauto) as permutations of S (1-based lists), and the group order."""
    res = pari.qfauto(gp(Gn))
    order = int(res[0])
    index = {tuple(v): i for i, v in enumerate(S.tolist())}
    perms = []
    for g in res[1]:
        M = np.array([[int(g[i, j]) for j in range(25)] for i in range(25)], dtype=np.int64)
        T = (M @ S.T).T
        perms.append([index[tuple(v)] + 1 for v in T.tolist()])
    return order, perms


class Chain:
    def __init__(self, Gn, S):
        self.Gn, self.S = Gn, S
        self.SG = S @ Gn
        self.nrm = np.einsum('ij,ij->i', self.SG, S)
        self.ipcache = {}

    def ip(self, j):
        if j not in self.ipcache:
            self.ipcache[j] = self.SG @ self.S[j]
        return self.ipcache[j]

    def linear_class(self, v, base):
        m = self.nrm == self.nrm[v]
        for b in base:
            col = self.ip(b)
            m &= col == col[v]
        return np.nonzero(m)[0]

    def profile(self, v, base):
        """multiset over w in S of (|w|^2, <w,v>, <w,b_1>, ...): an A_i-invariant of v."""
        A = np.stack([self.nrm, self.ip(v)] + [self.ip(b) for b in base], axis=1)
        return A[np.lexsort(A.T[::-1])].tobytes()


def keys_split(ch, W, v, cand, base, orbit, max_keys=64, block=64):
    """Keys (tuples over w in W) whose counts separate the orbit from the other candidates; None if impossible.

    A key of a candidate u is (|w|^2, <w,u>, <w,b_1>, ..., <w,b_i>) for w in W; vectorized: the base part of w is
    one integer id, and the key of (w, u) is the pair (id_w, <w,u>).  The candidates are processed in blocks (memory
    |W| x block); a key is added for each non-orbit candidate not yet separated by the keys so far."""
    W = np.asarray(W)
    basecols = np.stack([ch.nrm[W]] + [ch.ip(b)[W] for b in base], axis=1)
    _, idw = np.unique(basecols, axis=0, return_inverse=True)
    idw = idw.reshape(-1).astype(np.int64)
    SHIFT = 1 << 20
    SGW = ch.SG[W]

    def sigs(us):
        IP = SGW @ ch.S[np.asarray(us)].T
        return np.sort(idw[:, None] * SHIFT + (IP + SHIFT // 2), axis=0)

    sig_v = sigs([v])[:, 0]
    vals_v, cnt_v = np.unique(sig_v, return_counts=True)
    tv = dict(zip(vals_v.tolist(), cnt_v.tolist()))
    orbit = set(int(o) for o in orbit)
    keys = []

    def counts(col, ks):
        return [int(np.searchsorted(col, kk, 'right') - np.searchsorted(col, kk, 'left')) for kk in ks]

    for lo in range(0, len(cand), block):
        us = [int(u) for u in cand[lo:lo + block]]
        sg = sigs(us)
        for j, u in enumerate(us):
            col = sg[:, j]
            same = np.array_equal(col, sig_v)
            if u in orbit:
                if not same:
                    raise AssertionError('orbit member with a different profile')
                continue
            if same:
                return None
            if keys and counts(col, keys) != [tv.get(kk, 0) for kk in keys]:
                continue
            vals_u, cnt_u = np.unique(col, return_counts=True)
            tu = dict(zip(vals_u.tolist(), cnt_u.tolist()))
            diff = min(kk for kk in set(tu) | set(tv) if tu.get(kk, 0) != tv.get(kk, 0))
            keys.append(diff)
            if len(keys) > max_keys:
                return None
    # decode the keys into tuples (|w|^2, <w,u>, <w,b_1>, ...)
    out = []
    for kk in keys:
        idv, ipv = divmod(kk, SHIFT)
        row = basecols[np.nonzero(idw == idv)[0][0]]
        out.append([int(row[0]), int(ipv - SHIFT // 2)] + [int(t) for t in row[1:]])
    return out


def int_tests(Bv):
    """Integrality tests for the base vectors `Bv = [b_0, ..., b_i]` (integer lists): pairs `(c, d)` with
    `d | sum_j c_j b_j` (a vector of the saturation of their span) and `d` not dividing `c_i`."""
    from fractions import Fraction
    from math import lcm
    i = len(Bv) - 1
    A = pari.matrix(i + 1, len(Bv[0]), [x for row in Bv for x in row]).mattranspose()
    Msat = pari.matrixqz(A, -2)
    out = []
    for c_ in range(int(pari.matsize(Msat)[1])):
        y = [int(Msat[r, c_]) for r in range(len(Bv[0]))]
        # solve A c = y over Q (A has full column rank)
        At = pari.mattranspose(A)
        cs = pari.matsolve(At * A, At * pari.matrix(len(y), 1, y))
        fr = [Fraction(int(pari.numerator(cs[j, 0])), int(pari.denominator(cs[j, 0]))) for j in range(i + 1)]
        d = 1
        for f in fr:
            d = lcm(d, f.denominator)
        c = [int(f * d) for f in fr]
        if d > 1 and c[-1] % d:
            out.append((c, d))
    return out


def int_ok(Bv, u, tests):
    """`u` passes the integrality tests of the level of `Bv[-1]`."""
    n = len(u)
    for c, d in tests:
        for a in range(n):
            if (sum(c[j] * Bv[j][a] for j in range(len(Bv) - 1)) + c[-1] * u[a]) % d:
                return False
    return True


def build(Gn, S, target, prefer_large=True, max_cand=4000, rng=None, perms_cache=None):
    try:
        alarm(QFAUTO_SECONDS)
        order, perms = perms_cache if perms_cache is not None else perms_of(Gn, S)
        cancel_alarm()
    except AlarmInterrupt:
        res = build_free(Gn, S, target)
        res['method'] = 'free (qfauto timed out)'
        return res
    except PariError:
        cancel_alarm()
        res = build_free(Gn, S, target)
        res['method'] = 'free (qfauto failed)'
        return res
    if order != target:
        return dict(error='qfauto order %d != %d' % (order, target))
    n = len(S)
    ch = Chain(Gn, S)
    R = np.nonzero(ch.nrm <= 2)[0]
    allS = np.arange(n)
    A = libgap.Group([libgap.PermList(p) for p in perms])
    base, levels = [], []
    mat = np.zeros((0, 25))
    prod = 1
    while len(base) < 25:
        orbs = [[int(x) - 1 for x in o] for o in libgap.Orbits(A, list(range(1, n + 1)))]
        # vectors outside the span of the base (one projection per level)
        if len(base):
            Bm = S[base].astype(float).T
            Qm, _ = np.linalg.qr(Bm)
            resid = S.astype(float) - (S.astype(float) @ Qm) @ Qm.T
            outside = np.linalg.norm(resid, axis=1) > 1e-6
        else:
            outside = np.any(S != 0, axis=1)
        # the linear classes (one partition per level)
        key = np.stack([ch.nrm] + [ch.ip(b) for b in base], axis=1)
        _, cls, csize = np.unique(key, axis=0, return_inverse=True, return_counts=True)
        cls = cls.reshape(-1)
        clean, other = [], []
        for O in orbs:
            v = O[0]
            if not outside[v]:
                continue
            nL = int(csize[cls[v]])
            if nL == len(O):
                clean.append((-len(O) if prefer_large else len(O), v, O, None))
            else:
                other.append((nL, v, O, None))
        if clean:
            _, v, O, _ = rng.choice(clean) if rng is not None else min(clean, key=lambda t: t[0])
            lev = dict(v=int(v), norm=int(ch.nrm[v]), count=len(O), lin=len(O), orbit=len(O), test='linear')
        else:
            lev = None
            for nL, v, O, _ in (rng.sample(other, len(other)) if rng is not None else sorted(other, key=lambda t: t[0])):
                if nL > max_cand:
                    break
                L = np.nonzero(cls == cls[v])[0]
                for wname, W in (('R', R), ('S', allS)):
                    ks = keys_split(ch, W, v, [int(u) for u in L], base, O)
                    if ks is not None:
                        lev = dict(v=int(v), norm=int(ch.nrm[v]), count=len(O), lin=len(L), orbit=len(O),
                                   test=wname, keys=[list(k) for k in ks])
                        break
                if lev:
                    break
            if lev is None:
                # integrality tests (and keys on what they leave)
                for nL, v, O, _ in sorted(other, key=lambda t: t[0]):
                    if nL > max_cand:
                        break
                    Bv = [S[b].tolist() for b in base] + [S[v].tolist()]
                    T = int_tests(Bv)
                    if not T:
                        continue
                    L = np.nonzero(cls == cls[v])[0]
                    F = [int(u) for u in L if int_ok(Bv, S[u].tolist(), T)]
                    Oset = set(int(o) for o in O)
                    if set(F) == Oset:
                        lev = dict(v=int(v), norm=int(ch.nrm[v]), count=len(O), lin=len(L), orbit=len(O), test='I',
                                   keys=[], ints=[[list(map(int, c)), int(d)] for c, d in T])
                        break
                    if Oset <= set(F):
                        for wname, W in (('R', R), ('S', allS)):
                            ks = keys_split(ch, W, v, F, base, O)
                            if ks is not None:
                                lev = dict(v=int(v), norm=int(ch.nrm[v]), count=len(O), lin=len(L), orbit=len(O),
                                           test='I' + wname, keys=[list(k) for k in ks],
                                           ints=[[list(map(int, c)), int(d)] for c, d in T])
                                break
                        if lev:
                            break
            if lev is None:
                nL, v, O, _ = min(other, key=lambda t: t[0])
                lev = dict(v=int(v), norm=int(ch.nrm[v]), count=nL, lin=nL, orbit=len(O), test='inexact')
        levels.append(lev)
        prod *= lev['count']
        base.append(lev['v'])
        mat = np.vstack([mat, S[lev['v']].astype(float)])
        A = libgap.Stabilizer(A, lev['v'] + 1)
    return dict(levels=levels, prod=prod, base=[S[v].tolist() for v in base])



def profile_partition(ch, W, cand, base):
    """Partition of the candidates by their profile over W (the multiset of (|w|^2, <w,u>, <w,b_1>, ...)):
    an array giving each candidate the number of its part."""
    W = np.asarray(W)
    basecols = np.stack([ch.nrm[W]] + [ch.ip(b)[W] for b in base], axis=1)
    _, idw = np.unique(basecols, axis=0, return_inverse=True)
    idw = idw.reshape(-1).astype(np.int64)
    SHIFT = 1 << 20
    parts = np.zeros(len(cand), dtype=np.int64)
    sigs = {}
    for lo in range(0, len(cand), 128):
        c = np.asarray(cand[lo:lo + 128])
        IP = ch.SG[W] @ ch.S[c].T
        sig = np.sort(idw[:, None] * SHIFT + (IP + SHIFT // 2), axis=0)
        for j in range(len(c)):
            parts[lo + j] = sigs.setdefault(sig[:, j].tobytes(), len(sigs))
    return parts


def build_free(Gn, S, target, max_cand=6000):
    """As `build`, without the automorphism group: at each level the smallest class after refinement by profiles
    (over S) is taken.  The product is an upper bound for |Aut|; the certificate is exact when it equals target."""
    n = len(S)
    ch = Chain(Gn, S)
    allS = np.arange(n)
    base, levels = [], []
    prod = 1
    while len(base) < 25:
        if len(base):
            Bm = S[base].astype(float).T
            Qm, _ = np.linalg.qr(Bm)
            resid = S.astype(float) - (S.astype(float) @ Qm) @ Qm.T
            outside = np.linalg.norm(resid, axis=1) > 1e-6
        else:
            outside = np.any(S != 0, axis=1)
        key = np.stack([ch.nrm] + [ch.ip(b) for b in base], axis=1)
        _, cls, csize = np.unique(key, axis=0, return_inverse=True, return_counts=True)
        cls = cls.reshape(-1)
        best = None
        for ci in np.unique(cls[outside]):
            L = np.nonzero(cls == ci)[0]
            if best is not None and best[:2] == (1, 0):
                break
            if len(L) == 1 or len(L) > max_cand:
                cand = (len(L), 0, int(L[0]), None, L)
            else:
                parts = profile_partition(ch, allS, [int(u) for u in L], base)
                sizes = np.bincount(parts)
                pbest = int(np.argmin(sizes))
                P = L[parts == pbest]
                cand = (len(P), 0 if len(P) == len(L) else 1, int(P[0]), None if len(P) == len(L) else P, L)
            if best is None or cand[:2] < best[:2]:
                best = cand
        size, _, v, P, L = best
        if P is None:
            lev = dict(v=v, norm=int(ch.nrm[v]), count=len(L), lin=len(L), orbit=len(L), test='linear')
        else:
            ks = keys_split(ch, allS, v, [int(u) for u in L], base, [int(u) for u in P])
            assert ks is not None
            lev = dict(v=v, norm=int(ch.nrm[v]), count=len(P), lin=len(L), orbit=len(P), test='S',
                       keys=[list(k) for k in ks])
        levels.append(lev)
        prod *= lev['count']
        base.append(v)
    return dict(levels=levels, prod=prod, base=[S[v].tolist() for v in base])

def main():
    src, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    rows = read_rows(src)
    B, G = ii251()
    ks = []
    c4 = '--c4' in sys.argv
    free = '--free' in sys.argv
    for a in sys.argv[3:]:
        if a in ('--c4', '--free'):
            continue
        if ':' in a:
            lo, hi = a.split(':')
            ks += list(range(int(lo), int(hi)))
        else:
            ks.append(int(a))
    for k in ks:
        t = time.time()
        r = rows[k]
        Gn = row_gram(B, G, r['c'])
        c = 4 if (k == 0 or c4) else 3
        S = short_vectors(Gn, c)
        if free:
            res = build_free(Gn, S, r['aut'])
            res['method'] = 'free'
        else:
            res = build(Gn, S, r['aut'])
        res.update(row=k, roots=r['roots'], aut=r['aut'], gram=Gn.tolist(), c=c, nS=len(S))
        json.dump(res, open(os.path.join(out, 'row%03d.json' % k), 'w'))
        if 'error' in res:
            print('row %3d ERROR %s' % (k, res['error']), flush=True)
            continue
        lv = res['levels']
        st = 'EXACT' if res['prod'] == r['aut'] else 'gap %.4g' % (res['prod'] / r['aut'])
        tests = ''.join({'linear': '.', 'R': 'r', 'S': 's', 'I': 'i', 'IR': 'j', 'IS': 'k', 'inexact': 'X'}[l['test']]
                        for l in lv)
        cost = sum(l['lin'] * (len(S) if l['test'] == 'S' else 0) for l in lv)
        print('row %3d %-22s |S|=%5d %s %s norms=%s Scost=%d %.1fs' % (
            k, r['roots'], len(S), st, tests, ''.join(str(l['norm']) for l in lv), cost, time.time() - t), flush=True)


if __name__ == '__main__':
    main()
