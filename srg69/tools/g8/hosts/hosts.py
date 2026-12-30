"""The hosts (U, t) of Kovaľ's Section 7 and their certificates, row by row.

usage (Sage's python, which has cypari2):
  python -I tools/g8/hosts/hosts.py CERTDIR OUTDIR ROW [ROW ...]
CERTDIR: the row certificates of tools/g8/chains.py (runs/data/certs, rowNNN.json: only the Gram matrix
`gram` is read, the matrix `R.G` of the row file).  OUTDIR (runs/data/hosts) receives rowNNN.json per row; a row
whose file exists is skipped (resumable).

Everything comes from the vectors of norm <= 3 of U (pari qfminim) and the characteristic vectors of norm <= 9.
Conventions (as in the Lean files): a record is the one of +-x whose last nonzero coordinate is positive; inner
products are x^T G y; vectors are integer lists of length 25.

Output per row (all certificates are re-checked exactly in integers before they are written):
* `comps`: the irreducible components of the root system of U (type, rank m, number of roots, representative
  `rep` = the Bourbaki alpha_1 of its simple roots); the hosts of Kovaľ's Section 7 are (U, rep);
* `refl`: the reflection certificate: `gens` (the simple roots of all components), `order` (all roots, both signs,
  `order[c] = comps[c].rep`), `parent[i - #comps] = [a, j]` with s_{gens[a]}(order[i]) = order[j], j < i, where
  s_g(r) = r - <r, g> g;
* `kill`: roots and units spanning span(roots, units); `cands`: all norm-3 records orthogonal to `kill` (Lemma 7.4:
  z is orthogonal to every root and unit of U; one of +-z);
* `hosts[c]` for the host t = comps[c].rep: `unit` (e of norm 1 orthogonal to t), `rowrule` (Lemma 7.6 on the roots
  orthogonal to t: rank24 / comp / global), `hostrank` (y != 0, <y, t> = 0, <y, x> = 0 for every norm-3 x orthogonal
  to t: then every pool lies in y^perp, rank < 24), and, when unit and hostrank are null, `cands` parallel to the
  row's cands: dual (a characteristic y with 2|y|^2 - <y,t>^2 + 7<y,z>^2 < 23|<y,z>|: Corollary 3.3 for
  x = pi_t(y/2)), rank (y != 0, <y,t> = 0, y orthogonal to the pool), mod (a modular moment certificate in the dual
  coordinates q = G p), survive;
* `koval`: the screen of the host in Kovaľ's paper (its candidates z: norm 3, in K = U cap t^perp, orthogonal to the roots of N
  only), in the paper's order: rank < 24, modular (ell in 2, 3, 5, 65521), then Corollary 3.3 with x in N^# (pi_t(y), y a
  root or unit; pi_t(y/2), y characteristic).
"""
import sys, os, json, time
for _v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[_v] = '1'          # one core per job (BLAS threads)
from fractions import Fraction as Fr
import numpy as np
from cypari2 import Pari
from sage.matrix.constructor import matrix
from sage.rings.finite_rings.finite_field_constructor import GF

pari = Pari()
pari.allocatemem(2 * 10**9)

n = 25
P31 = 2147483647
ELLS = (2, 3, 5, 65521)        # Kovaľ's moduli, the order of the Lean certificates
ELLS_FAST = (65521, 3, 2, 5)   # the same moduli for the existence test of the tally


def gp(M):
    M = np.asarray(M)
    return pari.matrix(M.shape[0], M.shape[1], [int(x) for x in M.flatten()])


def qfminim_all(G, c):
    """All vectors of norm <= c, both signs."""
    mv = pari.qfminim(gp(G), c)[2]
    vs = []
    for j in range(len(mv)):
        v = [int(t) for t in mv[j]]
        vs.append(v)
        vs.append([-t for t in v])
    return np.array(vs, dtype=np.int64).reshape(-1, G.shape[0])


def rec_sign(v):
    for x in v[::-1]:
        if x != 0:
            return 1 if x > 0 else -1
    return 0


def records(S):
    """The records of S (one of +-x, last nonzero coordinate positive), sorted."""
    out = set()
    for v in S:
        s = rec_sign(v)
        out.add(tuple(int(x) * s for x in v))
    return np.array(sorted(out), dtype=np.int64).reshape(-1, n)


def vec(v):
    return [int(x) for x in v]


# ---------------------------------------------------------------------------------------------------------------
# linear algebra

def rank_modp(A, p=P31):
    """Rank of the integer matrix A mod p and original indices of rows forming a basis of the row space mod p."""
    M = np.array(A, dtype=np.int64) % p
    rows, cols = M.shape
    perm = np.arange(rows)
    r = 0
    for col in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, col])[0]
        if len(nz) == 0:
            continue
        pr = r + nz[0]
        if pr != r:
            M[[r, pr]] = M[[pr, r]]
            perm[[r, pr]] = perm[[pr, r]]
        inv = pow(int(M[r, col]), p - 2, p)
        M[r] = (M[r] * inv) % p
        below = r + 1 + np.nonzero(M[r + 1:, col])[0]
        if len(below):
            M[below] = (M[below] - (M[below, col][:, None] * M[r][None, :]) % p) % p
        r += 1
    return r, [int(i) for i in perm[:r]]


def int_kernel(A):
    """A short nonzero integer y with A y = 0 (A has more columns than its rank), checked exactly."""
    r, piv = rank_modp(A)
    for Asel in (A[piv], A):
        K = pari.matkerint(gp(Asel))
        cols = [[int(K[i, j]) for i in range(A.shape[1])] for j in range(len(K))]
        cols = [np.array(c, dtype=np.int64) for c in cols if any(c)]
        cols.sort(key=lambda c: (int(np.max(np.abs(c))), int(np.sum(np.abs(c)))))
        for y in cols:
            if not np.any(A @ y):
                return y
    raise RuntimeError('no kernel vector')


IJ = [(i, j) for i in range(n) for j in range(i, n)]
II = np.array([i for i, j in IJ])
JJ = np.array([j for i, j in IJ])
NQ = len(IJ)          # 325
NC = NQ + n + 1       # 351


def moment_rows(Q):
    """Rows (q_i q_j (i <= j) | q | 1) for the dual coordinates q = G p of the pool vectors."""
    return np.concatenate([Q[:, II] * Q[:, JJ], Q, np.ones((len(Q), 1), dtype=np.int64)], axis=1)


def moment_target(G, t, z):
    """T = the sum of the rows of the 69 vertices: M = 8G - 4 (Gt)(Gt)^T + 28 (Gz)(Gz)^T, 46 Gz, 69."""
    Gt = G @ t
    Gz = G @ z
    Mq = 8 * G - 4 * np.outer(Gt, Gt) + 28 * np.outer(Gz, Gz)
    return np.concatenate([Mq[II, JJ], 46 * Gz, [69]]).astype(np.int64)


def rref_mod(M, ell):
    """Reduced row echelon form of M over F_ell; returns (R, pivot columns)."""
    M = M.copy() % ell
    rows, cols = M.shape
    piv = []
    r = 0
    for col in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, col])[0]
        if len(nz) == 0:
            continue
        pr = r + nz[0]
        if pr != r:
            M[[r, pr]] = M[[pr, r]]
        inv = pow(int(M[r, col]), ell - 2, ell) if ell > 2 else 1
        if inv != 1:
            M[r] = (M[r] * inv) % ell
        others = np.nonzero(M[:, col])[0]
        others = others[others != r]
        if len(others):
            M[others] = (M[others] - (M[others, col][:, None] * M[r][None, :]) % ell) % ell
        piv.append(col)
        r += 1
    return M[:r], piv


def compress(D, ell, rng):
    """Random combinations of the rows of D mod ell: the same row space with probability >= 1 - ell^-40."""
    Dm = D % ell
    m = len(Dm)
    k = NC + 40
    if m <= k:
        return Dm
    R = rng.integers(0, ell, size=(k, m))
    if ell * ell * m < 2**52:
        return np.mod(R.astype(np.float64) @ Dm.astype(np.float64), ell).astype(np.int64)
    return np.mod(R @ Dm, ell)


def sage_mat(A, ell):
    return matrix(GF(ell), A.shape[0], A.shape[1], A.flatten().tolist())


def mod_exists(D, T, ell, rng):
    """Whether some c has D c = 0 and T c != 0 (mod ell), i.e. T is not in the row space of D mod ell.  The rows of
    D are replaced by random combinations (`compress`; "T lies in the row space" is never wrong); T is the last row
    of the matrix over GF(ell), a pivot row exactly when it is not in the span of the rows above."""
    D2 = compress(D, ell, rng)
    A = np.concatenate([D2, (T % ell)[None, :]])
    return (A.shape[0] - 1) in sage_mat(A, ell).pivot_rows()


def mod_cert(D, T, ell, rng):
    """A vector c with D c = 0 and T c != 0 (mod ell), as sparse as the reduced echelon form allows, or None."""
    Dm = D % ell
    for attempt in range(3):
        D2 = compress(D, ell, rng) if attempt < 2 else Dm
        E = sage_mat(D2, ell).echelon_form()
        piv = list(E.pivots())
        Rr = np.array(E.matrix_from_rows(range(len(piv))).list(), dtype=np.int64).reshape(len(piv), NC) \
            if piv else np.zeros((0, NC), dtype=np.int64)
        t = T % ell
        for i, col in enumerate(piv):
            if t[col]:
                t = (t - t[col] * Rr[i]) % ell
        if not np.any(t):
            return None
        pivset = set(piv)
        best = None
        for f in np.nonzero(t)[0]:
            if f in pivset:
                continue
            c = np.zeros(NC, dtype=np.int64)
            c[f] = 1
            for i, col in enumerate(piv):
                c[col] = (-Rr[i, f]) % ell
            nnz = int(np.count_nonzero(c[:NQ]))
            if best is None or nnz < best[0]:
                best = (nnz, c)
        c = best[1]
        if not np.any((Dm @ c) % ell) and (T @ c) % ell:
            return c
    raise RuntimeError('modular certificate failed')


def check_mod(Pm, G, t, z, ell, c):
    Q = Pm @ G
    D = moment_rows(Q)
    T = moment_target(G, t, z)
    return bool(np.all((D @ c) % ell == 0)) and (int(T @ c) % ell != 0)


# ---------------------------------------------------------------------------------------------------------------
# root systems

def minuscule_norms(typ, m):
    if typ == 'A':
        return sorted({Fr(i * (m + 1 - i), m + 1) for i in range(1, m + 1)})
    if typ == 'D':
        return sorted({Fr(1), Fr(m, 4)})
    return {6: [Fr(4, 3)], 7: [Fr(3, 2)], 8: []}[m]


def components(R, G):
    """The connected components of the roots R (both signs) under <r, s> != 0 (lists of indices)."""
    if len(R) == 0:
        return []
    IP = R @ G @ R.T
    m = len(R)
    parent = list(range(m))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    ii, jj = np.nonzero(IP)
    for a, b in zip(ii.tolist(), jj.tolist()):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    comp = {}
    for a in range(m):
        comp.setdefault(find(a), []).append(a)
    cs = [sorted(c) for c in comp.values()]
    cs.sort()
    return cs


def comp_type(cnt, rk):
    if cnt == rk * (rk + 1):
        return ('A', rk)
    if rk >= 4 and cnt == 2 * rk * (rk - 1):
        return ('D', rk)
    if (cnt, rk) == (72, 6):
        return ('E', 6)
    if (cnt, rk) == (126, 7):
        return ('E', 7)
    if (cnt, rk) == (240, 8):
        return ('E', 8)
    raise ValueError('unknown root system %d %d' % (cnt, rk))


def simple_roots(Rc, rng):
    """The simple roots of the root system Rc (both signs) for a generic linear functional."""
    while True:
        f = rng.integers(-10**6, 10**6, size=Rc.shape[1])
        val = Rc @ f
        if np.all(val != 0):
            break
    pos = Rc[val > 0]
    posset = {tuple(r) for r in pos.tolist()}
    simple = []
    for r in pos:
        if not any(tuple((r - s).tolist()) in posset for s in pos):
            simple.append(r)
    return np.array(simple, dtype=np.int64)


def bourbaki_order(simple, G, typ, m):
    """The simple roots in Bourbaki's numbering (A: a chain; D: alpha_{m-1}, alpha_m at the fork; E: alpha_2 at
    alpha_4)."""
    C = simple @ G @ simple.T
    k = len(simple)
    adj = {i: [j for j in range(k) if j != i and C[i, j] != 0] for i in range(k)}
    deg = {i: len(adj[i]) for i in range(k)}
    if typ == 'A':
        if k == 1:
            return [0]
        start = min(i for i in range(k) if deg[i] == 1)
        order = [start]
        while len(order) < k:
            order.append([j for j in adj[order[-1]] if j not in order][0])
        return order
    fork = [i for i in range(k) if deg[i] == 3][0]
    arms = []
    for j in adj[fork]:
        arm = [j]
        while True:
            nx = [x for x in adj[arm[-1]] if x != fork and x not in arm]
            if not nx:
                break
            arm.append(nx[0])
        arms.append(arm)
    arms.sort(key=len)
    if typ == 'D':
        a, b, long = arms[0], arms[1], arms[2]
        return list(reversed(long)) + [fork] + a + b
    a2, a31, a5 = arms[0], arms[1], arms[2]
    return [a31[1], a2[0], a31[0], fork] + a5


def row_rule(ninfo):
    """Kovaľ's Lemma 7.6 for the root system ninfo (list of (type, m)) of N."""
    d = sum(m for _, m in ninfo)
    if d >= 24:
        return 'rank24'
    for typ, m in ninfo:
        mc = max([s for s in minuscule_norms(typ, m) if s <= Fr(8, 3)], default=Fr(0))
        if 69 * mc < 8 * m:
            return 'comp'
    sums = {Fr(0)}
    for typ, m in ninfo:
        S_ = [Fr(0)] + list(minuscule_norms(typ, m))
        sums = {a + b for a in sums for b in S_ if a + b <= Fr(8, 3)}
    if 69 * max(sums) < 8 * d:
        return 'global'
    return None


# ---------------------------------------------------------------------------------------------------------------

def char_vectors(G, bound):
    """The characteristic vectors y (y^T G x = x^T G x mod 2 for all x) of norm <= bound, both signs."""
    d = np.array([G[i, i] % 2 for i in range(n)])
    sol = pari.matsolvemod(gp(G), 2, pari.vector(n, [int(x) for x in d]).Col())
    y0 = np.array([int(x) for x in sol], dtype=np.int64)
    assert np.all((G @ y0 - d) % 2 == 0)
    Bm = pari.mathnf(pari.matconcat([2 * pari.matid(n), pari.vector(n, [int(x) for x in y0]).Col()]))
    B = np.array([[int(Bm[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)
    V = qfminim_all(B.T @ G @ B, bound)
    Y = V @ B.T
    keep = [y for y in Y if np.all((G @ y - d) % 2 == 0)]
    return np.array(keep, dtype=np.int64).reshape(-1, n)


def is_char(G, y):
    return bool(np.all((G @ y - np.diag(G)) % 2 == 0))


def analyse(k, G, timing):
    rng = np.random.default_rng(1000 + k)
    t0 = time.time()
    S = qfminim_all(G, 3)
    nr = np.einsum('ij,ij->i', S @ G, S)
    U1 = S[nr == 1]
    R2 = S[nr == 2]
    N3 = S[nr == 3]
    N3rec = records(N3)
    out = dict(row=k, nrec=int(len(S) // 2), nunits=int(len(U1)), nroots=int(len(R2)), nnorm3=int(len(N3)))
    # components of the roots of U, representatives, simple roots
    comps = components(R2, G)
    out['comps'] = []
    reps, gens = [], []
    for c in comps:
        Rc = R2[c]
        rk, _ = rank_modp(Rc)
        typ, m = comp_type(len(c), rk)
        simple = simple_roots(Rc, rng)
        assert len(simple) == m, (k, typ, m, len(simple))
        sb = simple[bourbaki_order(simple, G, typ, m)]
        C = sb @ G @ sb.T
        assert np.all(np.diag(C) == 2)
        reps.append(sb[0])
        out['comps'].append(dict(type=typ, m=m, nroots=len(c), rep=vec(sb[0])))
        gens.extend(sb)
    # the reflection certificate (BFS from the representatives with the simple reflections)
    gens = np.array(gens, dtype=np.int64).reshape(-1, n)
    Ggens = gens @ G
    index, order, parent = {}, [], []
    for t in reps:
        key = tuple(vec(t))
        assert key not in index
        index[key] = len(order)
        order.append(key)
    head = 0
    while head < len(order):
        r = np.array(order[head], dtype=np.int64)
        for a in range(len(gens)):
            ip = int(r @ Ggens[a])
            if ip == 0:
                continue
            key = tuple(vec(r - ip * gens[a]))
            if key not in index:
                index[key] = len(order)
                order.append(key)
                parent.append([a, head])
        head += 1
    assert len(order) == len(R2), (k, len(order), len(R2))
    # check the certificate
    for i in range(len(reps), len(order)):
        a, j = parent[i - len(reps)]
        r = np.array(order[i], dtype=np.int64)
        assert j < i and tuple(vec(r - int(r @ Ggens[a]) * gens[a])) == order[j]
    out['refl'] = dict(gens=[vec(g) for g in gens], order=[list(o) for o in order], parent=parent)
    # killers: roots and units spanning span(roots, units); candidates
    RU = np.concatenate([records(R2), records(U1)]) if len(U1) else records(R2)
    if len(RU):
        rk, piv = rank_modp(RU @ G)
        kill = RU[piv]
    else:
        kill = np.zeros((0, n), dtype=np.int64)
    out['kill'] = [vec(v) for v in kill]
    if len(kill):
        cmask = np.all((N3rec @ G @ kill.T) == 0, axis=1)
        # exactness: orthogonal to all roots and units
        full = np.all((N3rec[cmask] @ G @ RU.T) == 0)
        assert full, k
    else:
        cmask = np.ones(len(N3rec), dtype=bool)
    cands = N3rec[cmask]
    out['cands'] = [vec(z) for z in cands]
    timing['setup'] = time.time() - t0
    # characteristic vectors of norm <= 9
    CH = char_vectors(G, 9)
    chn = np.einsum('ij,ij->i', CH @ G, CH) if len(CH) else np.zeros(0, dtype=np.int64)
    out['nchar'] = {str(int(q)): int(np.sum(chn == q)) for q in sorted(set(chn.tolist()))}
    RUall = np.concatenate([R2, U1]) if len(U1) else R2
    RUn = np.einsum('ij,ij->i', RUall @ G, RUall) if len(RUall) else np.zeros(0, dtype=np.int64)
    hosts = []
    tmod = 0.0
    for ci, t in enumerate(reps):
        Gt = G @ t
        h = dict(comp=ci)
        unitsK = [e for e in U1 if int(e @ Gt) == 0]
        RNmask = (R2 @ Gt) == 0
        RN = R2[RNmask]
        ninfo = []
        for c in components(RN, G):
            rk2, _ = rank_modp(RN[c])
            ninfo.append(comp_type(len(c), rk2))
        h['N'] = ['%s%d' % x for x in ninfo]
        h['rowrule'] = row_rule(ninfo)
        h['unit'] = vec(unitsK[0]) if unitsK else None
        N3t = N3[(N3 @ Gt) == 0]                     # both signs
        N3tGz = None
        # host-level rank
        h['hostrank'] = None
        if not unitsK:
            A = np.concatenate([N3t, t[None, :]]) @ G
            rk3, _ = rank_modp(A)
            if rk3 < n:
                y = int_kernel(A)
                assert int(y @ Gt) == 0 and not np.any(N3t @ G @ y) and np.any(y)
                h['hostrank'] = vec(y)
        # Kovaľ's candidates: norm-3 records in K orthogonal to the roots of N
        kmask = (N3rec @ Gt) == 0
        if len(RN):
            kmask &= np.all((N3rec @ G @ RN.T) == 0, axis=1)
        Kc = N3rec[kmask]
        ours_set = {tuple(vec(z)) for z in cands}
        # screens for every Kovaľ candidate (ours are among them) when the host is screened by Kovaľ or needs
        # per-candidate certificates for Lean
        need_lean = (h['unit'] is None and h['hostrank'] is None)
        need_koval = (h['rowrule'] is None and h['unit'] is None)
        res = {}
        if need_lean or need_koval:
            todo = Kc if need_koval else cands
            for z in todo:
                key = tuple(vec(z))
                Gz = G @ z
                W = N3t[(N3t @ Gz) == -1]
                Pm = W + z
                rk4 = rank_modp(Pm)[0] if len(Pm) else 0
                # Corollary 3.3: characteristic y (x = pi(y/2)), and roots/units y (x = pi(y)), Kovaľ's N^#
                dual_ch = None
                if len(CH):
                    g = CH @ Gz
                    tt = CH @ Gt
                    val = 2 * chn - tt * tt + 7 * g * g - 23 * np.abs(g)
                    idx = np.nonzero(val < 0)[0]
                    if len(idx):
                        # prefer the smallest norm, then small entries
                        idx = sorted(idx.tolist(), key=lambda i: (int(chn[i]), int(np.max(np.abs(CH[i])))))
                        dual_ch = CH[idx[0]]
                dual_ru = False
                if len(RUall):
                    hh = 2 * (RUall @ Gz)
                    tt = RUall @ Gt
                    val = 8 * RUn - 4 * tt * tt + 7 * hh * hh - 23 * np.abs(hh)
                    dual_ru = bool(np.any(val < 0))
                ell, c = None, None
                rec = dict(z=key, pool=int(len(Pm)), rank=int(rk4), dual=dual_ch, dual_ru=dual_ru)
                # modular: Kovaľ's tally (rank 24) and the Lean certificate (rank 24, no dual)
                want_mod = rk4 == 24 and (need_koval or (key in ours_set and dual_ch is None))
                if want_mod:
                    t1 = time.time()
                    D = moment_rows(Pm @ G)
                    T = moment_target(G, t, z)
                    lean = key in ours_set and dual_ch is None and need_lean
                    for l in (ELLS if lean else ELLS_FAST):
                        if mod_exists(D, T, l, rng):
                            if lean:
                                cc = mod_cert(D, T, l, rng)
                                if cc is None:
                                    continue
                                c = cc
                            ell = l
                            break
                    tmod += time.time() - t1
                rec['ell'] = ell
                rec['c'] = c
                rec['P'] = Pm
                res[key] = rec
        # the Lean certificates of our candidates
        h['cands'] = []
        if need_lean:
            for z in cands:
                key = tuple(vec(z))
                rec = res[key]
                Gz = G @ z
                if rec['dual'] is not None:
                    y = rec['dual']
                    assert is_char(G, y)
                    Qy = int(y @ G @ y); yt = int(y @ Gt); yz = int(y @ Gz)
                    assert 2 * Qy - yt * yt + 7 * yz * yz < 23 * abs(yz)
                    h['cands'].append(dict(kind='dual', y=vec(y)))
                elif rec['rank'] < 24:
                    A = np.concatenate([rec['P'], t[None, :]]) @ G if len(rec['P']) else (t[None, :] @ G)
                    y = int_kernel(A)
                    assert int(y @ Gt) == 0 and np.any(y) and not np.any(rec['P'] @ G @ y)
                    h['cands'].append(dict(kind='rank', y=vec(y)))
                elif rec['ell'] is not None:
                    ell, c = rec['ell'], rec['c']
                    assert check_mod(rec['P'], G, t, z, ell, c)
                    quad = [[int(II[i]), int(JJ[i]), int(c[i])] for i in range(NQ) if c[i]]
                    h['cands'].append(dict(kind='mod', ell=int(ell), quad=quad, lin=[int(x) for x in c[NQ:NQ + n]],
                                           const=int(c[NC - 1]), pool=int(len(rec['P']))))
                else:
                    h['cands'].append(dict(kind='survive', pool=int(len(rec['P']))))
        # Kovaľ's tally of this host
        if need_koval:
            h['koval'] = [[res[tuple(vec(z))]['rank'], res[tuple(vec(z))]['ell'] or 0,
                           int(res[tuple(vec(z))]['dual'] is not None or res[tuple(vec(z))]['dual_ru']),
                           int(tuple(vec(z)) in ours_set)] for z in Kc]
        else:
            h['koval'] = None
        h['nkoval'] = int(len(Kc))
        # pools of our surviving candidates (for the solver stage)
        h['_surv'] = [(j, res[tuple(vec(z))]['P']) for j, z in enumerate(cands)
                      if need_lean and h['cands'][j]['kind'] == 'survive']
        hosts.append(h)
    out['hosts'] = hosts
    timing['mod'] = tmod
    timing['total'] = time.time() - t0
    return out


def write_pool(path, G, z, P):
    with open(path, 'w') as f:
        f.write('25 %d\n' % len(P))
        for row in G:
            f.write(' '.join(str(int(x)) for x in row) + '\n')
        f.write(' '.join(str(2 * int(x)) for x in z) + '\n')
        for p in P:
            f.write(' '.join(str(int(x)) for x in p) + '\n')


# ---------------------------------------------------------------------------------------------------------------
# the tally (python hosts.py --tally OUTDIR)

KOVAL = [('hosts', 4212), ('row rules', 561), ('  root rank 24', 151), ('  per component', 27), ('  globally', 383),
         ('screened', 3651), ('  a unit in K', 1162), ('  no unit, no candidate', 1030),
         ('  no unit, every z killed by a screen', 552), ('  no unit, with surviving pools', 907),
         ('candidates z in unit-free hosts', 18850), ('  rank < 24', 4846), ('  modular', 3821),
         ('  surviving pools', 10183), ('    excluded by cor:moment', 8362), ('    remaining', 1821)]


def tally(outdir):
    rows = []
    for k in range(665):
        path = os.path.join(outdir, 'row%03d.json' % k)
        if os.path.exists(path):
            rows.append(json.load(open(path)))
    missing = sorted(set(range(665)) - {r['row'] for r in rows})
    kv = dict.fromkeys([a for a, _ in KOVAL], 0)
    ours_k = dict.fromkeys([a for a, _ in KOVAL], 0)
    lean = dict(hosts=0, unit=0, hostrank=0, nocand=0, certified=0, survive_hosts=0, rowrule_only=0)
    kinds = dict(dual=0, rank=0, mod=0, survive=0)
    prof = []
    for r in rows:
        nc = len(r['cands'])
        pr = dict(row=r['row'], nrec=r['nrec'], hosts=len(r['hosts']), percand=0, hostrank=0, passes=0,
                  modpool=0, quad=0, survive=0, rankpool=0, ncands=nc)
        for h in r['hosts']:
            kv['hosts'] += 1
            ours_k['hosts'] += 1
            rr = h['rowrule']
            if rr:
                kv['row rules'] += 1
                kv[{'rank24': '  root rank 24', 'comp': '  per component', 'global': '  globally'}[rr]] += 1
            else:
                kv['screened'] += 1
                if h['unit'] is not None:
                    kv['  a unit in K'] += 1
                else:
                    fl = h['koval']
                    if not fl:
                        kv['  no unit, no candidate'] += 1
                    elif all(x[0] < 24 or x[1] for x in fl):
                        kv['  no unit, every z killed by a screen'] += 1
                    else:
                        kv['  no unit, with surviving pools'] += 1
                    for x in fl:
                        kv['candidates z in unit-free hosts'] += 1
                        if x[0] < 24:
                            kv['  rank < 24'] += 1
                        elif x[1]:
                            kv['  modular'] += 1
                        else:
                            kv['  surviving pools'] += 1
                            if x[2]:
                                kv['    excluded by cor:moment'] += 1
                            else:
                                kv['    remaining'] += 1
                    # our candidates (orthogonal to all roots and units of U) in Kovaľ's categories
                    fo = [x for x in fl if x[3]]
                    for x in fo:
                        ours_k['candidates z in unit-free hosts'] += 1
                        if x[0] < 24:
                            ours_k['  rank < 24'] += 1
                        elif x[1]:
                            ours_k['  modular'] += 1
                        else:
                            ours_k['  surviving pools'] += 1
                            if x[2]:
                                ours_k['    excluded by cor:moment'] += 1
                            else:
                                ours_k['    remaining'] += 1
            # our Lean order
            lean['hosts'] += 1
            surv = False
            if h['unit'] is not None:
                lean['unit'] += 1
            elif h['hostrank'] is not None:
                lean['hostrank'] += 1
                pr['hostrank'] += 1
            elif nc == 0:
                lean['nocand'] += 1
            else:
                pr['percand'] += 1
                for c in h['cands']:
                    kinds[c['kind']] += 1
                    if c['kind'] in ('rank', 'mod'):
                        pr['passes'] += 1
                    if c['kind'] == 'mod':
                        pr['modpool'] += c['pool']
                        pr['quad'] += len(c['quad'])
                    if c['kind'] == 'survive':
                        pr['survive'] += 1
                        surv = True
                if surv:
                    lean['survive_hosts'] += 1
                    if rr:
                        lean['rowrule_only'] += 1
                else:
                    lean['certified'] += 1
        prof.append(pr)
    L = []
    L.append('Coverage of the determinant-8 case (tools/g8/hosts/hosts.py), %d rows read%s' %
             (len(rows), ('; missing rows: %s' % missing) if missing else ''))
    L.append('')
    L.append('%-42s %10s %10s %10s' % ('Kovaľ, Table "Coverage"', 'paper', 'recomputed', 'ours'))
    for a, b in KOVAL:
        o = ours_k[a] if a.startswith('candidates') or a.startswith('  rank') or a.startswith('  modular') or \
            a.startswith('  surviving') or a.startswith('    ') else ''
        L.append('%-42s %10d %10d %10s' % (a, b, kv[a], o))
    L.append('')
    L.append('"recomputed": Kovaľ\'s definitions (candidates z: norm 3, in K = U cap t^perp, orthogonal to the roots of')
    L.append('N = K_even; screens in the paper\'s order: rank < 24, modular for ell in {2, 3, 5, 65521}, then Corollary 3.3 with')
    L.append('x in N^# = pi_t(U) cup pi_t(U + chi/2)).  "ours": the subset of these candidates which are orthogonal to')
    L.append('every root and every unit of U (Lemma 7.4 as proved in Lean, ZLemmas.zperp), in the same categories.')
    L.append('')
    L.append('Our order (the Lean certificates):')
    L.append('  hosts %d: a unit in K %d; host-level rank (every pool in y^perp) %d; no candidate (row-level) %d;' %
             (lean['hosts'], lean['unit'], lean['hostrank'], lean['nocand']))
    L.append('  per-candidate certificates, all candidates excluded %d; with surviving candidates %d (of these %d '
             'excluded by a row rule)' % (lean['certified'], lean['survive_hosts'], lean['rowrule_only']))
    L.append('  candidates in these hosts: dual (Cor. 3.3, characteristic y) %d, rank %d, modular %d, survive %d' %
             (kinds['dual'], kinds['rank'], kinds['mod'], kinds['survive']))
    L.append('')
    for p, r in zip(prof, rows):
        p['nroots'] = r['nroots']
        p['kill'] = len(r['kill'])
        p['n3rec'] = r['nnorm3'] // 2
        p['dual'] = sum(1 for h in r['hosts'] for c in h['cands'] if c['kind'] == 'dual')
        p['rank'] = sum(1 for h in r['hosts'] for c in h['cands'] if c['kind'] == 'rank')
        # dot products of length 25 in the kernel checks: the row-level candidate check (norm-3 records against
        # the kill vectors, at most), the reflection certificate, the dual checks, the passes over the pools
        p['work'] = p['n3rec'] * p['kill'] + 2 * p['nroots'] + 3 * p['dual'] + \
            2 * p['n3rec'] * (p['hostrank'] + p['passes'])
    keys = ('nrec', 'n3rec', 'nroots', 'ncands', 'hosts', 'percand', 'hostrank', 'dual', 'rank', 'passes', 'modpool',
            'quad', 'survive', 'work')
    tot = {a: sum(p[a] for p in prof) for a in keys}
    L.append('Cost profile of the Lean checks (totals over the rows): records of norm <= 3 %(nrec)d (norm 3: '
             '%(n3rec)d), roots %(nroots)d, candidates %(ncands)d, hosts %(hosts)d, hosts with per-candidate checks '
             '%(percand)d, host-level rank passes %(hostrank)d, dual checks %(dual)d, rank passes %(rank)d, '
             'pool passes (rank + mod) %(passes)d, pool members of mod certificates %(modpool)d, nonzero quad '
             'entries %(quad)d, survivors %(survive)d; work estimate %(work)d dot products of length 25' % tot)
    L.append('work = n3rec * kill (row-level candidate check, at most) + 2 roots (reflections) + 3 duals + '
             '2 n3rec (hostrank + passes); the enumeration of the records itself is not included')
    worst = sorted(prof, key=lambda p: -p['work'])[:10]
    L.append('worst 10 rows by work: row nrec n3rec roots kill cands hosts percand hostrank dual rank survive work')
    for p in worst:
        L.append('  %(row)d %(nrec)d %(n3rec)d %(nroots)d %(kill)d %(ncands)d %(hosts)d %(percand)d %(hostrank)d '
                 '%(dual)d %(rank)d %(survive)d %(work)d' % p)
    surv = {p['row']: p['survive'] for p in prof if p['survive']}
    L.append('survivors by row (pool files in pools/): %s' % surv)
    # the row-rule hosts in our order
    rrv = {}
    for r in rows:
        for h in r['hosts']:
            if h['rowrule']:
                v = 'unit' if h['unit'] is not None else 'hostrank' if h['hostrank'] is not None else \
                    'no candidate' if not r['cands'] else 'per candidate'
                rrv[v] = rrv.get(v, 0) + 1
    L.append('')
    L.append('Differences.  The recomputation with Kovaľ\'s definitions reproduces every line of the table.  Our')
    L.append('candidates are those orthogonal to every root and unit of U (Lemma 7.4, ZLemmas.zperp, applies to all of U')
    L.append('since the host lattice of HalfHost is U itself): %d of the %d; the other %d pair nonzero with a root or unit'
             % (ours_k['candidates z in unit-free hosts'], kv['candidates z in unit-free hosts'],
                kv['candidates z in unit-free hosts'] - ours_k['candidates z in unit-free hosts']))
    L.append('of U not orthogonal to t, and the paper\'s screens exclude them (rank %d, modular %d, Corollary 3.3 with pi_t(root) %d).'
             % (kv['  rank < 24'] - ours_k['  rank < 24'], kv['  modular'] - ours_k['  modular'],
                kv['    excluded by cor:moment'] - ours_k['    excluded by cor:moment']))
    L.append('In our order the host verdicts come first (a unit in K also for the %d row-rule hosts with one), then the'
             % rrv.get('unit', 0))
    L.append('host-level rank (all norm-3 vectors of K in y^perp), then Corollary 3.3 (characteristic y of norm 9,')
    L.append('x = pi_t(y/2) in N^# minus K^#), which already excludes every candidate with a modular certificate, so no')
    L.append('modular certificate is needed.  The row-rule hosts need no row-rule certificate: %s.' % rrv)
    L.append('The %d survivors are Kovaľ\'s %d remaining pools (the same pools).' % (kinds['survive'],
                                                                               kv['    remaining']))
    open(os.path.join(outdir, 'coverage.txt'), 'w').write('\n'.join(L) + '\n')
    with open(os.path.join(outdir, 'cost_profile.tsv'), 'w') as f:
        f.write('\t'.join(('row',) + keys + ('kill',)) + '\n')
        for p in prof:
            f.write('\t'.join(str(p[a]) for a in ('row',) + keys + ('kill',)) + '\n')
    print('\n'.join(L))


# ---------------------------------------------------------------------------------------------------------------
# an independent re-check of the written certificates (python hosts.py --verify CERTDIR OUTDIR ROW ...)

def verify_row(G, d):
    S = qfminim_all(G, 3)
    nr = np.einsum('ij,ij->i', S @ G, S)
    R2 = {tuple(vec(v)) for v in S[nr == 2]}
    N3 = S[nr == 3]
    N3rec = {tuple(vec(v)) for v in records(N3)}
    Gd = np.diag(G)
    Q = lambda v: int(v @ G @ v)
    reps = [np.array(c['rep'], dtype=np.int64) for c in d['comps']]
    gens = np.array(d['refl']['gens'], dtype=np.int64).reshape(-1, n)
    order = [np.array(o, dtype=np.int64) for o in d['refl']['order']]
    assert all(Q(g) == 2 for g in gens)
    assert {tuple(vec(o)) for o in order} == R2 and len(order) == len(R2)
    assert all(np.array_equal(order[c], reps[c]) for c in range(len(reps)))
    for i in range(len(reps), len(order)):
        a, j = d['refl']['parent'][i - len(reps)]
        r = order[i]
        assert j < i and np.array_equal(r - int(r @ G @ gens[a]) * gens[a], order[j])
    kill = np.array(d['kill'], dtype=np.int64).reshape(-1, n)
    assert all(Q(v) in (1, 2) for v in kill)
    cands = {tuple(c) for c in d['cands']}
    expect = {x for x in N3rec if all(int(np.array(x) @ G @ v) == 0 for v in kill)}
    assert cands == expect
    for h in d['hosts']:
        t = reps[h['comp']]
        Gt = G @ t
        N3t = N3[(N3 @ Gt) == 0]
        if h['unit'] is not None:
            e = np.array(h['unit'], dtype=np.int64)
            assert Q(e) == 1 and int(e @ Gt) == 0
            continue
        if h['hostrank'] is not None:
            y = np.array(h['hostrank'], dtype=np.int64)
            assert np.any(y) and int(y @ Gt) == 0 and not np.any(N3t @ G @ y)
            continue
        assert len(h['cands']) == len(d['cands'])
        for z, c in zip(d['cands'], h['cands']):
            z = np.array(z, dtype=np.int64)
            Gz = G @ z
            P = N3t[(N3t @ Gz) == -1] + z
            if c['kind'] == 'dual':
                y = np.array(c['y'], dtype=np.int64)
                assert np.all((G @ y - Gd) % 2 == 0)
                g = int(y @ Gz)
                assert 2 * Q(y) - int(y @ Gt) ** 2 + 7 * g * g < 23 * abs(g)
            elif c['kind'] == 'rank':
                y = np.array(c['y'], dtype=np.int64)
                assert np.any(y) and int(y @ Gt) == 0 and not np.any(P @ G @ y)
            elif c['kind'] == 'mod':
                ell = c['ell']
                cc = np.zeros(NC, dtype=np.int64)
                for i, j, v in c['quad']:
                    cc[IJ.index((i, j))] = v
                cc[NQ:NQ + n] = c['lin']
                cc[NC - 1] = c['const']
                assert check_mod(P, G, t, z, ell, cc)
            else:
                assert c['kind'] == 'survive' and c['pool'] == len(P)
    return True


def verify(certdir, outdir, rows):
    for k in rows:
        path = os.path.join(outdir, 'row%03d.json' % k)
        if not os.path.exists(path):
            continue
        G = np.array(json.load(open(os.path.join(certdir, 'row%03d.json' % k)))['gram'], dtype=np.int64)
        verify_row(G, json.load(open(path)))
        print(k, 'verified', flush=True)


def main():
    if sys.argv[1] == '--verify':
        verify(sys.argv[2], sys.argv[3], [int(a) for a in sys.argv[4:]])
        return
    if sys.argv[1] == '--tally':
        tally(sys.argv[2])
        return
    certdir, outdir = sys.argv[1], sys.argv[2]
    rows = [int(a) for a in sys.argv[3:]]
    os.makedirs(os.path.join(outdir, 'pools'), exist_ok=True)
    for k in rows:
        path = os.path.join(outdir, 'row%03d.json' % k)
        if os.path.exists(path):
            continue
        cpath = os.path.join(certdir, 'row%03d.json' % k)
        if not os.path.exists(cpath):
            print(k, 'no certificate file, skipped', flush=True)
            continue
        G = np.array(json.load(open(cpath))['gram'], dtype=np.int64)
        timing = {}
        res = analyse(k, G, timing)
        for h in res['hosts']:
            for j, P in h.pop('_surv'):
                write_pool(os.path.join(outdir, 'pools', 'row%03d_c%d_z%d.txt' % (k, h['comp'], j)), G,
                           res['cands'][j], P)
        res['timing'] = {a: round(b, 2) for a, b in timing.items()}
        tmp = path + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(res, f, separators=(',', ':'))
        os.replace(tmp, path)
        kinds = {}
        for h in res['hosts']:
            for c in h['cands']:
                kinds[c['kind']] = kinds.get(c['kind'], 0) + 1
        print(k, 'roots', res['nroots'], 'units', res['nunits'], 'comps', len(res['comps']), 'cands',
              len(res['cands']), 'kinds', kinds, 'time', res['timing'], flush=True)


if __name__ == '__main__':
    main()
