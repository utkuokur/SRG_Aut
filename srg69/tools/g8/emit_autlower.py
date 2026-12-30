"""Writes the Lean file of a lower bound `N ≤ |Aut G|` for one row of Borcherds' table
(lean/KovalSRG69/Catalogue/Rows/AutLowerNNN.lean): a transversal certificate (`AutLower.lean`).

The Gram matrix is `row_gram` of the table (equal to the one of the row's certificate in CERTDIR, which the row files
use).  The automorphism group comes from PARI's qfauto (stack 4.5 GB: for row 639 it overflows the 2 GB of
`lattices.py`; at most about 2 min), the base and the stabilisers from GAP (permutations of the
vectors of norm <= 2 or 3); neither is trusted, the kernel checks the certificate.  The base is chosen greedily (the
smallest orbit of the current stabiliser); the generators level by level from the deepest: reflections in vectors of
norm 1 and 2 orthogonal to the earlier base vectors first (cheap for the kernel), matrices from GAP's generators of the
stabiliser only where reflections do not give the whole orbit; the Schreier trees by breadth-first search.

usage: emit_autlower.py borcherds_norm4.txt CERTDIR ROW OUTDIR   (needs the sage environment: cypari2, libgap)"""
import os, sys, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from lattices import read_rows, ii251, row_gram, short_vectors, pari, gp
from sage.all import libgap

N_DIM = 25
PART = 64          # entries per literal list part (each vector with the ascription `: List ℤ`: without it the
                   # elaborator postpones the numerals, and 64 entries exceed the default maxHeartbeats)
BUDGET = 120.0     # kernel work per declaration, in units of one matrix-vector product
COST_MAT_OK = 50.0
COST_REFL_OK = 1.0
COST_MAT_ACT = 1.0
COST_REFL_ACT = 0.15
COST_ND = 0.02     # one comparison of vectors (the kernel keeps about 20 KB per comparison until the end of the
                   # declaration; this bounds a block of a tree to about 6000 comparisons)


def bareiss(G):
    """Fraction-free Cholesky factor (as in emit_row.py): Λ G = Lᵀ diag(w) L."""
    n = len(G); M = [list(map(int, r)) for r in G]; prev = 1
    for k in range(n - 1):
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[k][k] * M[i][j] - M[i][k] * M[k][j]
                assert num % prev == 0
                M[i][j] = num // prev
        prev = M[k][k]
    L = [[M[k][j] if j >= k else 0 for j in range(n)] for k in range(n)]
    d = [1] + [L[k][k] for k in range(n)]
    return L, d


def il(xs):
    return '[' + ', '.join(str(int(x)) for x in xs) + ']'


def iil(rows):
    return '[' + ', '.join(il(r) for r in rows) + ']'


class Group:
    def __init__(self, Gn, S):
        self.G = Gn
        self.S = S
        self.index = {tuple(v): i for i, v in enumerate(S.tolist())}
        self.nrm = np.einsum('ij,ij->i', S @ Gn, S)

    def perm_of(self, M):
        T = (M @ self.S.T).T
        return [self.index[tuple(v)] for v in T.tolist()]


def perm_to_mat(perm, S, J, Binv_pari):
    """The matrix M with M S[i] = S[perm[i]] (perm 0-based), from the independent vectors S[J]."""
    img = S[[perm[j] for j in J]].T
    Mi = pari.matrix(N_DIM, N_DIM, [int(x) for x in img.flatten()]) * Binv_pari
    M = np.array([[int(pari.numerator(Mi[i, j])) for j in range(N_DIM)] for i in range(N_DIM)], dtype=np.int64)
    assert all(int(pari.denominator(Mi[i, j])) == 1 for i in range(N_DIM) for j in range(N_DIM))
    return M


# The 13 pairs of rows which the invariants of `InvRow.lean` (numbers of vectors of norm 1, 2, 3, profiles of the
# norm-3 vectors) do not separate: (larger |Aut|, smaller |Aut|).
# the pairs of rows with equal isometry invariants, the row with the larger group first (tools/g8/generate_all.sh)
PAIRS = [(76, 75), (350, 349), (388, 387), (529, 528), (555, 554), (564, 563), (573, 572), (592, 590), (620, 619),
         (631, 632), (639, 641), (658, 657), (660, 659)]


def main():
    src, certdir, k_row, outdir = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    t0 = time.time()
    pari.allocatemem(4500 * 10 ** 6)
    rows = read_rows(src)
    B2, G2 = ii251()
    Gn = row_gram(B2, G2, rows[k_row]['c'])
    cert = json.load(open(os.path.join(certdir, 'row%03d.json' % k_row)))
    assert cert['gram'] == Gn.tolist(), 'Gram matrix differs from the certificate'
    N = rows[k_row]['aut']
    n = N_DIM
    G = Gn.astype(np.int64)
    assert (G == G.T).all()
    res = pari.qfauto(gp(Gn))
    order = int(res[0])
    assert order == N, (order, N)
    qgens = [np.array([[int(g[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64) for g in res[1]]
    for M in qgens:
        assert (M.T @ G @ M == G).all()
    for c in (2, 3):
        S = short_vectors(Gn, c)
        if np.linalg.matrix_rank(S.astype(float)) == n:
            break
    grp = Group(G, S)
    m = len(S)
    A = libgap.Group([libgap.PermList([p + 1 for p in grp.perm_of(M)]) for M in qgens])
    assert int(libgap.Size(A)) == N
    # independent vectors of S (for permutation -> matrix)
    J = []
    for i in range(m):
        if np.linalg.matrix_rank(S[J + [i]].astype(float)) == len(J) + 1:
            J.append(i)
        if len(J) == n:
            break
    Bm = S[J].T
    Binv = pari.matrix(n, n, [int(x) for x in Bm.flatten()]) ** -1
    # greedy base: the smallest orbit (then the smallest norm) of the current stabiliser
    H = A
    base_idx, sizes, stabs = [], [], []
    while int(libgap.Size(H)) > 1:
        orbs = [[int(x) - 1 for x in O] for O in libgap.Orbits(H, list(range(1, m + 1)))]
        cand = [(len(O), int(grp.nrm[O[0]]), O[0]) for O in orbs if len(O) > 1]
        sz, _, p = min(cand)
        base_idx.append(p); sizes.append(sz); stabs.append(H)
        H = libgap.Stabilizer(H, p + 1)
    K = len(base_idx)
    assert math.prod(sizes) == N
    base = [S[p].copy() for p in base_idx]
    # generators: ('refl', r, c) or ('mat', M); act on rows X (vectors as rows)
    gensel = []

    def act(g, X):
        if g[0] == 'refl':
            r, cc = g[1], g[2]
            return X - cc * (X @ G @ r)[:, None] * r[None, :]
        return X @ g[1].T

    def level_of(g):
        for j in range(K):
            if not (act(g, base[j][None, :])[0] == base[j]).all():
                return j
        return K

    def closure(bk, gl):
        seen = {tuple(bk.tolist())}
        frontier = [bk]
        while frontier:
            X = np.array(frontier)
            new = []
            for g in gl:
                for v in act(g, X).tolist():
                    tv = tuple(v)
                    if tv not in seen:
                        seen.add(tv); new.append(np.array(v, dtype=np.int64))
            frontier = new
        return seen

    def extends(orbit, g):
        X = np.array([list(v) for v in orbit], dtype=np.int64)
        return any(tuple(v) not in orbit for v in act(g, X).tolist())

    roots = [i for i in range(m) if grp.nrm[i] in (1, 2) and next(x for x in S[i] if x != 0) > 0]
    refl_all = [('refl', S[i].copy(), 2 // int(grp.nrm[i])) for i in roots]
    refl_lvl = [level_of(g) for g in refl_all]
    chosen_refl = set()
    for k in reversed(range(K)):
        target = sizes[k]
        avail = [g for g, l in gensel if l >= k]
        orbit = closure(base[k], avail)
        if len(orbit) < target:
            for ri, g in enumerate(refl_all):
                if ri in chosen_refl or refl_lvl[ri] < k:
                    continue
                if extends(orbit, g):
                    chosen_refl.add(ri)
                    gensel.append((g, refl_lvl[ri]))
                    avail.append(g)
                    orbit = closure(base[k], avail)
                    if len(orbit) == target:
                        break
        if len(orbit) < target:
            for perm in libgap.GeneratorsOfGroup(stabs[k]):
                pl = [int(x) - 1 for x in libgap.ListPerm(perm, m)]
                M = perm_to_mat(pl, S, J, Binv)
                assert (M.T @ G @ M == G).all()
                g = ('mat', M)
                if extends(orbit, g):
                    l = level_of(g)
                    assert l >= k
                    gensel.append((g, l))
                    avail.append(g)
                    orbit = closure(base[k], avail)
                    if len(orbit) == target:
                        break
        assert len(orbit) == target, (k, len(orbit), target)
    # order: matrices first, then reflections
    gensel.sort(key=lambda gl: 0 if gl[0][0] == 'mat' else 1)
    gens = [g for g, l in gensel]
    lvls = [l for g, l in gensel]
    # Schreier trees (breadth first; reflections before matrices)
    order_idx = sorted(range(len(gens)), key=lambda s: 0 if gens[s][0] == 'refl' else 1)
    trees = []
    for k in range(K):
        avs = [s for s in order_idx if lvls[s] >= k]
        ents = [(base[k].copy(), 0, 0)]
        pos = {tuple(base[k].tolist()): 0}
        q = 0
        while q < len(ents):
            v = ents[q][0]
            for s in avs:
                w = act(gens[s], v[None, :])[0]
                tw = tuple(w.tolist())
                if tw not in pos:
                    pos[tw] = len(ents); ents.append((w, q, s))
            q += 1
        assert len(ents) == sizes[k], (k, len(ents), sizes[k])
        trees.append(ents)
    # independent re-check of the certificate in Python
    for s, g in enumerate(gens):
        if g[0] == 'mat':
            assert (g[1].T @ G @ g[1] == G).all()
        else:
            assert g[2] * int(g[1] @ G @ g[1]) == 2
        for j in range(lvls[s]):
            assert (act(g, base[j][None, :])[0] == base[j]).all()
    for k, ents in enumerate(trees):
        assert (ents[0][0] == base[k]).all()
        assert len({tuple(e[0].tolist()) for e in ents}) == len(ents)
        for t, (v, p, s) in enumerate(ents[1:], 1):
            assert p < t and lvls[s] >= k
            assert (act(gens[s], ents[p][0][None, :])[0] == v).all()
    assert math.prod(len(e) for e in trees) == N
    nmat = sum(1 for g in gens if g[0] == 'mat')
    nref = len(gens) - nmat
    nent = sum(len(e) for e in trees)
    # positive definiteness certificate
    L, d = bareiss(G.tolist())
    assert d[n] == 1
    Lam = 1
    for i in range(n):
        Lam = Lam * d[i] * d[i + 1] // math.gcd(Lam, d[i] * d[i + 1])
    w = [Lam // (d[i] * d[i + 1]) for i in range(n)]
    sc = [Lam // d[i] for i in range(n + 1)]
    Lmax = max(abs(x) for r in L for x in r)
    F = 64
    while n * 2 * Lmax >= 2 ** F or n * 2 * 2 >= 2 ** F:
        F *= 2
    name = 'AutLower%03d' % k_row
    out = []
    out.append('import KovalSRG69.Catalogue.AutLower\n')
    out.append(('/-! Row %d of Borcherds\' table (root system `%s`): `%d ≤ |Aut|` (`aut_ge`), from a transversal '
                'certificate (`AutLower.lean`): %d base vectors (orbit sizes %s), %d %s, %d reflections, %d tree '
                'entries.  Generated by `tools/g8/emit_autlower.py`. -/\n')
               % (k_row, rows[k_row]['roots'], N, K, ', '.join(str(s) for s in sizes), nmat,
                  'matrix' if nmat == 1 else 'matrices', nref, nent))
    out.append('namespace KovalSRG69.Catalogue.Rows.%s\n\nopen KovalSRG69.Catalogue KovalSRG69.Catalogue.AutLower\n' % name)
    out.append('/-- The Gram matrix (`row_gram` of the table; the one of the row\'s certificate). -/\n'
               'noncomputable def gram : List (List ℤ) := %s\n' % iil(G.tolist()))
    out.append('/-- The certificate of positive definiteness: `Λ G = Lᵀ diag(w) L` (`RowData.staticB`; no base). -/\n'
               'noncomputable def R : RowData where\n  n := %d\n  gram := gram\n  L := %s\n  d := %s\n  w := %s\n'
               '  sc := %s\n  Λ := %d\n  c := 0\n  F := %d\n  OFF := 1\n  Lmax := %d\n  fuel := 0\n  k0 := 0\n'
               '  E0 := 0\n  base := []\n  hvec := []\n  OFF2 := 1\n  adjB := []\n  δ := 1\n  lv := []\n  tests := []\n'
               '  ONESv := 0\n  ZERO := 0\n'
               % (n, iil(L), il(d), il(w), il(sc), Lam, F, Lmax))
    out.append('noncomputable def base : List (List ℤ) := %s\n' % iil([b.tolist() for b in base]))
    gterms = []
    for s, g in enumerate(gens):
        if g[0] == 'mat':
            M = g[1]
            out.append('noncomputable def gen%d : Gen :=\n  .mat (%s : List (List ℤ))\n    (%s : List (List ℤ))\n'
                       '    (%s : List (List ℤ))\n'
                       % (s, iil(M.tolist()), iil(M.T.tolist()), iil((G @ M).T.tolist())))
            gterms.append('gen%d' % s)
        else:
            r, cc = g[1], g[2]
            gterms.append('.refl (%s : List ℤ) (%s : List ℤ) %d' % (il(r.tolist()), il((G @ r).tolist()), cc))
    out.append('noncomputable def gens : List Gen := [%s]\n' % ',\n  '.join(gterms))
    out.append('noncomputable def lvl : List ℕ := %s\n' % il(lvls))
    for k, ents in enumerate(trees):
        parts = []
        for a in range(0, len(ents), PART):
            pn = 'orb%d_%d' % (k, a // PART)
            out.append('noncomputable def %s : List Entry := [%s]\n'
                       % (pn, ', '.join('((%s : List ℤ), %d, %d)' % (il(v.tolist()), p, s)
                                        for v, p, s in ents[a:a + PART])))
            parts.append(pn)
        out.append('noncomputable def orb%d : List Entry := %s\n' % (k, ' ++ '.join(parts)))
    out.append('noncomputable def C : Cert := ⟨gram, base, gens, lvl, [%s]⟩\n'
               % ', '.join('orb%d' % k for k in range(K)))
    out.append('theorem static_ok : R.staticB = true := by decide +kernel\n')
    out.append('theorem det_ok : nget R.d R.n = 1 := by decide +kernel\n')
    out.append('theorem base_ok : C.baseOK %d = true := by decide +kernel\n' % n)
    # generator blocks
    gcost = []
    for s, g in enumerate(gens):
        cst = (COST_MAT_OK + COST_MAT_ACT * lvls[s]) if g[0] == 'mat' else (COST_REFL_OK + COST_REFL_ACT * lvls[s])
        gcost.append(cst)

    def blocks(costs):
        bl, cur, cw = [], 0, 0.0
        for cst in costs:
            if cur and cw + cst > BUDGET:
                bl.append(cur); cur, cw = 0, 0.0
            cur += 1; cw += cst
        if cur:
            bl.append(cur)
        return bl

    gb = blocks(gcost)
    a = 0
    for bi, mm in enumerate(gb):
        out.append('theorem g_%d : (List.range\' %d %d).all (C.genOK %d) = true := by decide +kernel\n' % (bi, a, mm, n))
        a += mm
    out.append('theorem gens_ok : ∀ s < C.gens.length, C.genOK %d s = true :=\n'
               '  forall_lt_of_blocksOK _ %s ⟨%s, trivial⟩ _ (by decide +kernel)\n'
               % (n, il(gb), ', '.join('g_%d' % bi for bi in range(len(gb)))))
    for k, ents in enumerate(trees):
        L_ = len(ents)
        costs = []
        for t, (v, p, s) in enumerate(ents):
            cst = 0.05 + COST_ND * (L_ - t)
            if t > 0:
                cst += COST_MAT_ACT if gens[s][0] == 'mat' else COST_REFL_ACT
            costs.append(cst)
        tb = blocks(costs)
        a = 0
        for bi, mm in enumerate(tb):
            out.append('theorem t_%d_%d : (List.range\' %d %d).all (C.treeOK %d %d) = true := by decide +kernel\n'
                       % (k, bi, a, mm, n, k))
            a += mm
        out.append('theorem tree_%d : ∀ t < (C.orbs.getD %d []).length, C.treeOK %d %d t = true :=\n'
                   '  forall_lt_of_blocksOK _ %s ⟨%s, trivial⟩ _ (by decide +kernel)\n'
                   % (k, k, n, k, il(tb), ', '.join('t_%d_%d' % (k, bi) for bi in range(len(tb)))))
    out.append('theorem trees_ok : ∀ k < C.orbs.length, ∀ t < (C.orbs.getD k []).length, C.treeOK %d k t = true := by\n'
               '  intro k hk\n  have hK : C.orbs.length = %d := by decide +kernel\n  rw [hK] at hk\n'
               '  interval_cases k\n  exacts [%s]\n' % (n, K, ', '.join('tree_%d' % k for k in range(K))))
    out.append('theorem prod_eq : C.prod = %d := by decide +kernel\n' % N)
    out.append('/-- **`|Aut G| ≥ %d`** for the Gram matrix of row %d. -/\n'
               'theorem aut_ge : %d ≤ Nat.card (autGroup (toMat %d gram)) := by\n'
               '  have hs := RowData.staticB_spec static_ok\n'
               '  have hpd : SMSFormula.Statements.IsPosDefGram (toMat %d gram) := RowData.isPosDefGram hs\n'
               '  have hdet : (toMat %d gram).det = 1 := by\n'
               '    have h := RowData.det_G hs\n    rw [det_ok] at h\n    exact_mod_cast h\n'
               '  rw [← prod_eq]\n'
               '  exact card_ge_of_checks %d C (finite_autGroup_of_posDef hpd) hpd.1\n'
               '    (by show (toMat %d gram).det ≠ 0; rw [hdet]; exact one_ne_zero)'
               ' base_ok gens_ok trees_ok\n'
               % (N, k_row, N, n, n, n, n, n))
    out.append('end KovalSRG69.Catalogue.Rows.%s\n' % name)
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, name + '.lean')
    open(path, 'w').write('\n'.join(out))
    print('row %d: N = %d, K = %d, sizes %s, %d matrices, %d reflections, %d entries, %d gen blocks, %.1f s -> %s'
          % (k_row, N, K, sizes, nmat, nref, nent, len(gb), time.time() - t0, path), flush=True)


if __name__ == '__main__':
    main()
