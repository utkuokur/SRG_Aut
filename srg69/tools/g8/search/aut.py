"""Automorphism group of a catalogue row as permutations of S (vectors of norm <= c).

PARI's qfauto on the row's Gram matrix fails when the LLL basis has long vectors (it enumerates all vectors up to
the largest diagonal entry).  Here: M = span(S) has a basis of short vectors, qfauto(M) is fast; Aut(L) is the
stabilizer of L in Aut(M) (Aut(L) preserves S, hence M), computed by orbit-stabilizer on the lattices g(L),
M <= g(L) <= M^#, with canonical form HNF(m g(L)) (m = [L:M]).  Untrusted: the certificates are checked anyway."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import numpy as np
from lattices import read_rows, ii251, row_gram, short_vectors, pari, gp
from sage.all import libgap

# DATA: the folder of the certificate data (environment variable; default srg69/runs/data)
DATA = os.environ.get('DATA') or os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *['..'] * 3, 'runs', 'data'))
SRC = os.path.join(DATA, 'untrusted_koval_archive', 'borcherds_norm4.txt')
GDIR = os.path.join(DATA, 'groups')      # the groups, kept for the next search in the same row
_rows = None
_B = None


def rows():
    global _rows, _B
    if _rows is None:
        _rows = read_rows(SRC)
        _B = ii251()
    return _rows


def row_data(k, c=3):
    rs = rows()
    B, G = _B
    Gn = row_gram(B, G, rs[k]['c'])
    S = short_vectors(Gn, c)
    return rs[k], Gn, S


def mat_to_np(M, n=25):
    return np.array([[int(M[i, j]) for j in range(n)] for i in range(n)], dtype=object)


def perm_of_matrix(T, S, index):
    """T: integer np matrix (L-coords) mapping S to S; returns the permutation (0-based array)."""
    TS = (np.array(T, dtype=np.int64) @ S.T).T
    return np.array([index[tuple(v)] for v in TS.tolist()], dtype=np.int64)


def basis_from_S(Gn, S, m, seed=0):
    """A Z-basis of M = span_Z(S) made of vectors of S (exchange: replace b_j by s when 0 < |y_j| < 1)."""
    from fractions import Fraction
    n = Gn.shape[0]
    rng = np.random.default_rng(seed)
    nrm = np.einsum('ij,ij->i', S @ Gn, S)
    for attempt in range(50):
        order = np.lexsort((rng.random(len(S)), nrm))
        B = []
        for j in order:
            if len(B) == n:
                break
            if np.linalg.matrix_rank(S[B + [j]].astype(float)) == len(B) + 1:
                B.append(int(j))
        P = pari.matrix(n, n, [int(x) for x in S[B].T.flatten()])
        d = abs(int(pari.matdet(P)))
        idx = d // m
        it = 0
        while idx > 1 and it < 20000:
            it += 1
            s = int(rng.integers(len(S)))
            y = pari.matsolve(P, pari.matrix(n, 1, [int(x) for x in S[s]]))
            best = None
            for j in range(n):
                q = Fraction(int(pari.numerator(y[j, 0])), int(pari.denominator(y[j, 0])))
                if q != 0 and abs(q) < 1 and (best is None or abs(q) < best[1]):
                    best = (j, abs(q))
            if best is not None:
                B[best[0]] = s
                P = pari.matrix(n, n, [int(x) for x in S[B].T.flatten()])
                d = abs(int(pari.matdet(P)))
                idx = d // m
        if idx == 1:
            return P
    raise RuntimeError('no basis of M in S found')


def aut_group(k, Gn, S, target, verbose=True):
    """(order, list of permutations of S) for Aut(L); kept in GDIR."""
    os.makedirs(GDIR, exist_ok=True)
    f = os.path.join(GDIR, 'row%03d_n%d.json' % (k, len(S)))
    if os.path.exists(f):
        d = json.load(open(f))
        return d['order'], [np.array(p, dtype=np.int64) for p in d['perms']]
    t0 = time.time()
    index = {tuple(v): i for i, v in enumerate(S.tolist())}
    n = Gn.shape[0]
    Hm = pari.mathnf(pari.matrix(n, len(S), [int(x) for x in S.T.flatten()]))
    m = abs(int(pari.matdet(Hm)))
    Gs = Hm.mattranspose() * gp(Gn) * Hm
    Ll = pari.qflllgram(Gs)
    Hb = Hm * Ll                       # basis of M (columns, L-coords)
    Gb = Ll.mattranspose() * Gs * Ll
    if max(int(Gb[i, i]) for i in range(n)) > int(max(np.einsum('ij,ij->i', S @ Gn, S))):
        Hb = basis_from_S(Gn, S, m)
        Gb = Hb.mattranspose() * gp(Gn) * Hb
        if verbose:
            print('  basis of M from S, diag', sorted(int(Gb[i, i]) for i in range(n)), flush=True)
    res = pari.qfauto(Gb)
    ordM = int(res[0])
    Hbi = pari.matsolve(Hb, pari.matid(n))
    gensT = []
    for g in res[1]:
        T = Hb * g * Hbi              # rational in general (integral iff g preserves L)
        gensT.append(T)
    if verbose:
        print('row %d: [L:M] = %d, |Aut M| = %d, |Aut M|/target = %s, qfauto %.1fs' % (
            k, m, ordM, ordM / target, time.time() - t0), flush=True)
    permsM = []
    for T in gensT:
        if all(int(pari.denominator(T[i, j])) == 1 for i in range(n) for j in range(n)):
            Tn = np.array([[int(T[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)
            TS = [tuple(w) for w in (S @ Tn.T).tolist()]
        else:
            # T maps S to S even if not integral on L: compute images exactly (common denominator)
            den = 1
            for i in range(n):
                for j in range(n):
                    den = den * int(pari.denominator(T[i, j])) // np.gcd(den, int(pari.denominator(T[i, j])))
            Tn = np.array([[int(T[i, j] * den) for j in range(n)] for i in range(n)], dtype=object)
            W = (S.astype(object)).dot(Tn.T)
            assert all(int(x) % den == 0 for x in W.flatten())
            TS = [tuple(int(x) // den for x in w) for w in W.tolist()]
        permsM.append(np.array([index[w] for w in TS], dtype=np.int64))
    if m == 1:
        perms = permsM
        order = ordM
    else:
        def key(T):
            H = pari.mathnf(T * m)
            return str(H)
        I = pari.matid(n)
        orbit = {key(I): 0}
        reps = [(I, np.arange(len(S), dtype=np.int64))]
        schreier = []
        q = 0
        while q < len(reps):
            X, pX = reps[q]; q += 1
            for T, p in zip(gensT, permsM):
                Y = T * X
                kY = key(Y)
                pY = p[pX]          # first t_X then g
                if kY not in orbit:
                    orbit[kY] = len(reps)
                    reps.append((Y, pY))
                else:
                    # Schreier generator: t_Y^{-1} o (g o t_X)
                    tY = reps[orbit[kY]][1]
                    inv = np.empty_like(tY); inv[tY] = np.arange(len(tY))
                    s = inv[pY]
                    if not np.array_equal(s, np.arange(len(s))):
                        schreier.append(s)
            if len(reps) > 2000000:
                raise RuntimeError('orbit too large')
        assert ordM % len(reps) == 0
        order = ordM // len(reps)
        if verbose:
            print('  orbit of L: %d, |Aut L| = %d (target %d), %d Schreier generators, %.1fs' % (
                len(reps), order, target, len(schreier), time.time() - t0), flush=True)
        # a small generating set: add Schreier generators until the order is reached
        rng = np.random.default_rng(1)
        chosen = []
        Gp = libgap.Group([libgap.PermList(list(range(1, len(S) + 1)))])
        order_now = 1
        cand = list(range(len(schreier)))
        rng.shuffle(cand)
        for j in cand:
            if order_now == order:
                break
            pl = libgap.PermList([int(x) + 1 for x in schreier[j]])
            if libgap.IsTrivial(Gp) or not (pl in Gp):
                chosen.append(schreier[j])
                Gp = libgap.Group([libgap.PermList([int(x) + 1 for x in c_]) for c_ in chosen])
                order_now = int(libgap.Size(Gp))
        assert order_now == order, (order_now, order)
        perms = chosen
    json.dump(dict(order=int(order), perms=[p.tolist() for p in perms]), open(f, 'w'))
    if verbose:
        print('  done: |Aut L| = %d, %d generators, %.1fs' % (order, len(perms), time.time() - t0), flush=True)
    return order, perms


if __name__ == '__main__':
    for k in map(int, sys.argv[1:]):
        r, Gn, S = row_data(k)
        try:
            o, p = aut_group(k, Gn, S, r['aut'])
        except Exception as e:
            print('row', k, 'FAILED', repr(e)[:300], flush=True)
            continue
        print('row', k, r['roots'], 'order', o, 'target', r['aut'], 'OK' if o == r['aut'] else 'MISMATCH', flush=True)
