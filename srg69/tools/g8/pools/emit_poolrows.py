"""Writes lean/KovalSRG69/Catalogue/Rows/PoolsNNN.lean for the rows with surviving pools (Kovaľ, Section 8): the pools of
the survivors of HostsNNN.lean contain no configuration if the formula of their Gram class is unsatisfiable.

usage: python3 -I tools/g8/pools/emit_poolrows.py ORBITSDIR CLASSES.json HOSTSDIR ROWSDIR ROW [ROW ...]
         [--block B] [--group G]
  ORBITSDIR     runs/data/pools/orbits (orbits.py: the Schreier tree of the survivors of each row)
  CLASSES.json  runs/data/pools/classes.json (classes.py: the classes and the isomorphism of row 77)
  HOSTSDIR      runs/data/hosts (pool files, rowNNN.json)
  ROWSDIR       lean/KovalSRG69/Catalogue/Rows (reads RowNNN.lean for the chunks; writes PoolsNNN.lean)
  --block B     survivors per kernel check of the tree (default 200); --group G chunks per record check (default 3)

PoolsNNN.lean imports HostsNNN.lean and KovalSRG69.Det8.PoolCover and proves by `decide +kernel`: the generators
of the tree are automorphisms, the steps of the tree, the record pass of the pool of the root survivor (every
record of norm 3 of the row's enumeration with <x, t> = 0, <x, z> = -+1 gives a listed pool vector z +- x), and the
data checks of the formula of the class (PoolData.lean).  `pools_ok`: no survivor of the row has a configuration
in its pool if the formula of the class is unsatisfiable; `no_host_of_unsat`: the analogue of `no_host`.
"""
import sys, os, json, re, bisect

F, OFF = 32, 128
KEYP = 2 ** 61 - 1
CH = 100


def lint(x):
    x = int(x)
    return 'Int.ofNat %d' % x if x >= 0 else 'Int.negSucc %d' % (-x - 1)


def ilist(v):
    return '[' + ', '.join(lint(x) for x in v) + ']'


def nlist(v):
    return '[' + ', '.join(str(int(x)) for x in v) + ']'


def read_front(rowfile):
    s = open(rowfile).read()
    h = 'def front : List (ℕ × ℕ) := ['
    i = s.index(h) + len(h)
    j = s.index(']', i)
    xs = [int(a) for a, b in re.findall(r'\((\d+), (\d+)\)', s[i:j])]
    k0 = int(re.search(r'\bk0 := (\d+)', s).group(1))
    return xs, k0


def packv(x):
    return sum((int(t) + OFF) << (F * a) for a, t in enumerate(x))


def pkey(x):
    return packv(x) % KEYP


def chunk_of(xs, k0, x):
    P = packv(x)
    j = bisect.bisect_right(xs, P) - 1
    assert j >= 0 and xs[j] <= P < xs[j] + (1 << (F * k0)), 'record outside the chunks'
    return j


def rec_of(x):
    for t in reversed(x):
        if t != 0:
            return list(x) if t > 0 else [-u for u in x]
    raise ValueError('zero vector')


def read_pool(path):
    w = [int(a) for a in open(path).read().split()]
    d, n = w[0], w[1]
    G = [w[2 + d * i: 2 + d * i + d] for i in range(d)]
    u = w[2 + d * d: 2 + d * d + d]
    V = [w[2 + d * d + d + d * i: 2 + d * d + d + d * i + d] for i in range(n)]
    return G, u, V


def mv(M, x):
    return [sum(a * b for a, b in zip(row, x)) for row in M]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def biglist(name, typ, items, out):
    if len(items) <= CH:
        out.append('noncomputable def %s : %s := [%s]\n\n' % (name, typ, ',\n  '.join(items)))
        return
    parts = []
    for p in range(0, len(items), CH):
        pn = '%s_%d' % (name, p // CH)
        parts.append(pn)
        out.append('noncomputable def %s : %s := [%s]\n\n' % (pn, typ, ',\n  '.join(items[p:p + CH])))
    out.append('noncomputable def %s : %s := %s\n\n' % (name, typ, ' ++ '.join(parts)))


def gen_item(G, M):
    cols = [list(c) for c in zip(*M)]
    Pc = [mv(G, c) for c in cols]
    return '(%s, %s, %s)' % ('[' + ', '.join(ilist(r) for r in M) + ']', '[' + ', '.join(ilist(c) for c in cols) + ']',
                             '[' + ', '.join(ilist(c) for c in Pc) + ']')


def ranges_proof(name, f, blocks, total):
    """`∀ s < total, f s = true` from the block theorems name_b (List.range' a b).all f = true."""
    L = []
    L.append('theorem %s : ∀ s < %d, %s s = true := by\n  intro s hs\n' % (name, total, f))
    for b, (a, l) in enumerate(blocks):
        if b < len(blocks) - 1:
            L.append('  by_cases h%d : s < %d\n  · exact List.all_eq_true.1 %s_%d s (List.mem_range\'_1.2 ⟨by omega, by omega⟩)\n' % (
                b, a + l, name, b))
        else:
            L.append('  exact List.all_eq_true.1 %s_%d s (List.mem_range\'_1.2 ⟨by omega, by omega⟩)\n' % (name, b))
    return ''.join(L) + '\n'


def emit(k, orbitsdir, classes, hostsdir, rowsdir, block, group, dualsdir):
    o = json.load(open(os.path.join(orbitsdir, 'row%03d.json' % k)))
    d = json.load(open(os.path.join(hostsdir, 'row%03d.json' % k)))
    rowfile = os.path.join(rowsdir, 'Row%03d.lean' % k)
    xs, k0 = read_front(rowfile)
    nf = len(xs)
    S = o['survivors']
    n = len(S)
    assert o['roots'] == [0]
    order = d['refl']['order']
    c0, z0 = S[0]
    t0 = order[c0]
    G, u, V = read_pool(os.path.join(hostsdir, 'pools', o['pools'][0]))
    assert u == [2 * a for a in z0]
    cl = next(c for c in classes['classes'] if k in c['rows'])
    rep = cl['rep']
    if rep != k:
        # the pool in the order of the representative's pool: position sigma[i] holds p'_i (L p'_i = m p_sigma(i))
        sg = classes['certs'][str(k)]['sigma']
        W = [None] * len(V)
        for i, j in enumerate(sg):
            W[j] = V[i]
        V = W
    nm = 'p%03d' % rep
    # the Gram matrix of the row (the pool file) is R.gram (checked in Lean)
    out = []
    out.append('import KovalSRG69.Catalogue.Rows.Hosts%03d\nimport KovalSRG69.Det8.PoolCover\n\n' % k)
    out.append('/-! The surviving pools of row %d (Kovaľ, Section 8): %d survivors in one orbit of automorphisms of the '
               'row (a Schreier tree with %d generators, depth %d), the pool of the root (%d vectors, complete by a '
               'record pass), %s.  Generated by tools/g8/pools/emit_poolrows.py. -/\n\n' % (
                   k, n, len(o['gens']), max(o['level']), len(V),
                   'the formula of its class `Pools.%s_spec`' % nm if rep == k else
                   'mapped to the pool of row %d (rational isometry `L / %d`) and its formula `Pools.%s_spec`' % (
                       rep, classes['certs'][str(k)]['m'], nm)))
    out.append('namespace KovalSRG69.Catalogue.Rows.Row%03d.Pools\n\n' % k)
    out.append('open KovalSRG69.Catalogue KovalSRG69.Det8 KovalSRG69.Det8.Host KovalSRG69.Det8.PoolCNF '
               'KovalSRG69.Det8.PoolCover KovalSRG69.Catalogue.Rows.Row%03d.Hosts\n\n' % k)
    # the tree
    used = o['used']
    gidx = {a: i for i, a in enumerate(used)}
    for i, a in enumerate(used):
        out.append('noncomputable def gen%d : List (List ℤ) × List (List ℤ) × List (List ℤ) :=\n  %s\n\n' % (
            i, gen_item(G, o['gens'][a])))
    via = [gidx[o['via'][s]] if o['level'][s] > 0 else 0 for s in range(n)]
    out.append('noncomputable def T : Tree where\n  gens := [%s]\n  via := %s\n  parent := %s\n  level := %s\n\n' % (
        ', '.join('gen%d' % i for i in range(len(used))), nlist(via), nlist(o['parent']), nlist(o['level'])))
    out.append('theorem gens_ok : ∀ g ∈ T.gens, isomB 25 R.gram g.1 g.2.1 g.2.2 = true := by decide +kernel\n\n')
    blocks = [(a, min(block, n - a)) for a in range(0, n, block)]
    for b, (a, l) in enumerate(blocks):
        out.append('theorem steps_%d : (List.range\' %d %d).all (T.stepB 25 D.order survL 0) = true := by decide +kernel\n\n'
                   % (b, a, l))
    out.append('theorem survL_length : survL.length = %d := by decide +kernel\n\n' % n)
    out.append(ranges_proof('steps', 'T.stepB 25 D.order survL 0', blocks, n).replace(
        'theorem steps : ∀ s < %d,' % n, 'theorem steps_all : ∀ s < %d,' % n).replace('exact List.all_eq_true.1 steps_', 'exact List.all_eq_true.1 steps_'))
    out.append('theorem steps_ok : ∀ s < survL.length, T.stepB 25 D.order survL 0 s = true := by\n'
               '  rw [survL_length]; exact steps_all\n\n')
    # the root host
    Gt, Gz = mv(G, t0), mv(G, z0)
    out.append('noncomputable def tl : List ℤ := %s\n\nnoncomputable def zl : List ℤ := %s\n\n' % (ilist(t0), ilist(z0)))
    out.append('noncomputable def htl : List ℤ := %s\n\nnoncomputable def hzl : List ℤ := %s\n\n' % (ilist(Gt), ilist(Gz)))
    out.append('theorem tl_eq : D.order.getD (survL.getD 0 (0, [])).1 [] = tl := by decide +kernel\n\n')
    out.append('theorem zl_eq : (survL.getD 0 (0, [])).2 = zl := by decide +kernel\n\n')
    out.append('theorem htl_eq : htl = gmul 25 R.gram tl := by decide +kernel\n\n')
    out.append('theorem hzl_eq : hzl = gmul 25 R.gram zl := by decide +kernel\n\n')
    out.append('theorem tl_norm : dotN 25 tl htl = 2 := by decide +kernel\n\n')
    # the pool of the root: the class representative's vectors, or own data (row 77)
    if rep == k:
        poolname = 'Pools.%s_vecs' % nm
        out.append('theorem gram_eq : R.gram = Pools.%s_gram := by decide +kernel\n\n' % nm)
        out.append('theorem u_eq : Pools.%s_u = (List.range 25).map fun i => 2 * zl.getD i 0 := by decide +kernel\n\n' % nm)
    else:
        poolname = 'poolL'
        biglist('poolL', 'List (List ℤ)', [ilist(p) for p in V], out)
        out.append('noncomputable def ul : List ℤ := %s\n\n' % ilist(u))
        out.append('theorem u_eq : ul = (List.range 25).map fun i => 2 * zl.getD i 0 := by decide +kernel\n\n')
    # the record pass
    hits = [[] for _ in range(nf)]
    for i, p in enumerate(V):
        w = [a - b for a, b in zip(p, z0)]
        assert dot(w, mv(G, w)) == 3 and dot(w, Gz) == -1 and dot(w, Gt) == 0
        x = rec_of(w)
        hits[chunk_of(xs, k0, x)].append('(%d, %d)' % (pkey(x), i))
    for j in range(nf):
        biglist('hits%d' % j, 'List (ℕ × ℕ)', hits[j], out)
    out.append('noncomputable def hitsL : List (List (ℕ × ℕ)) := [%s]\n\n' % ', '.join('hits%d' % j for j in range(nf)))
    chk = ('fun j => (R.toSetup.chunk R.fuel R.k0 (front.getD j (0, 0))).all fun r => '
           'poolRecB 25 %s zl htl hzl (hitsL.getD j []) r.1 (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)' % poolname)
    groups = [(a, min(group, nf - a)) for a in range(0, nf, group)]
    for g, (a, b) in enumerate(groups):
        out.append('theorem pgroup_%d : (List.range\' %d %d).all (%s) = true := by decide +kernel\n\n' % (g, a, b, chk))
    out.append('theorem front_length : front.length = %d := by decide +kernel\n\n' % nf)
    out.append('theorem pchunks_ok : ∀ j < front.length, (%s) j = true := by\n  rw [front_length]\n  intro j hj\n' % chk)
    for g, (a, b) in enumerate(groups):
        if g < len(groups) - 1:
            out.append('  by_cases h%d : j < %d\n  · exact List.all_eq_true.1 pgroup_%d j (List.mem_range\'_1.2 ⟨by omega, by omega⟩)\n' % (
                g, a + b, g))
        else:
            out.append('  exact List.all_eq_true.1 pgroup_%d j (List.mem_range\'_1.2 ⟨by omega, by omega⟩)\n\n' % g)
    out.append('''theorem ppass : ∀ p ∈ (R.allRecs front).map (fun r => (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)),
    ∃ hs X, poolRecB 25 %s zl htl hzl hs X p = true := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨st, hst, hrc⟩ := List.mem_flatMap.1 hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
  exact ⟨_, _, List.all_eq_true.1 (pchunks_ok j hj) r (by rwa [List.getD_eq_getElem _ _ hj])⟩

''' % poolname)
    # the data of the formula of the class
    rd = json.load(open(os.path.join(hostsdir, 'row%03d.json' % rep)))
    rrep = classes['reps'][str(rep)]
    trep = rd['refl']['order'][rrep['c']]
    out.append('noncomputable def tcl : List ℤ := %s\n\n' % ilist(trep))
    out.append('theorem wf_ok : wfL 25 Pools.%s_gram Pools.%s_u Pools.%s_vecs = true := by decide +kernel\n\n' % (nm, nm, nm))
    out.append('theorem data_base : (nonzeroB 25 tcl && Pools.%s_vecs.all (fun p => decide (dotN 25 p (gmul 25 Pools.%s_gram tcl) = 0))) = true := by\n'
               '  decide +kernel\n\n' % (nm, nm))
    nd = len(json.load(open(os.path.join(dualsdir, rrep['pool'][:-4] + '.json'))))
    DB = 8
    nb = max(1, (nd + DB - 1) // DB)
    fx = 'dataExtraB 25 Pools.%s_gram Pools.%s_vecs Pools.%s_u tcl' % (nm, nm, nm)
    for b in range(nb):
        out.append('theorem data_%d : ((Pools.%s_duals.drop (%d * %d)).take %d).all (%s) = true := by decide +kernel\n\n' % (
            b, nm, b, DB, DB, fx))
    out.append('theorem data_ok : dataB 25 Pools.%s_gram Pools.%s_vecs Pools.%s_u tcl Pools.%s_duals = true := by\n' % (nm, nm, nm, nm))
    out.append('  have he := all_of_blocks (%s) %d %d Pools.%s_duals (by decide +kernel) fun k hk => by\n'
               '    match k, hk with\n' % (fx, DB, nb, nm))
    for b in range(nb):
        out.append('    | %d, _ => exact data_%d\n' % (b, b))
    out.append('    | _ + %d, h => exact absurd h (by omega)\n' % nb)
    out.append('  simp only [dataB, he, Bool.and_true]\n  exact data_base\n\n')
    if rep != k:
        c = classes['certs'][str(k)]
        L, m, sigma = c['L'], c['m'], c['sigma']
        Lc = [list(col) for col in zip(*L)]
        Gr = rd and read_pool(os.path.join(hostsdir, 'pools', rrep['pool']))[0]
        Pc = [mv(Gr, col) for col in Lc]
        out.append('noncomputable def Lr : List (List ℤ) := [%s]\n\n' % ',\n  '.join(ilist(r) for r in L))
        out.append('noncomputable def Lc : List (List ℤ) := [%s]\n\n' % ',\n  '.join(ilist(r) for r in Lc))
        out.append('noncomputable def Pc : List (List ℤ) := [%s]\n\n' % ',\n  '.join(ilist(r) for r in Pc))
        out.append('theorem sim_ok : simB 25 Pools.%s_gram R.gram Lr Lc Pc %d = true := by decide +kernel\n\n' % (nm, m))
        out.append('theorem align_ok : alignB 25 Lr %d poolL Pools.%s_vecs = true := by decide +kernel\n\n' % (m, nm))
        out.append('theorem lu_ok : mulEqB 25 Lr %d ul Pools.%s_u = true := by decide +kernel\n\n' % (m, nm))
    # the theorems
    out.append('''theorem hG : R.G = toMatL 25 R.gram := rfl

/-- **The surviving pools of row %d contain no configuration** if the formula of the class is unsatisfiable. -/
theorem pools_ok (hF : GraphCert.Sat.CNF.Unsat Pools.%s_spec.cnf) {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (p : ℕ × List ℤ) (hp : p ∈ D.survivors) (v : V → Fin R.n → ℚ)
    (H : HalfHost (formG R.G) Γ v (latZ R.n) (ofInt (toVec R.n p.2)))
    (htv : ∀ k, formG R.G (v k) (ofInt (D.rep p.1)) = 0) : False := by
  rw [survivors_eq] at hp
  obtain ⟨s, hs, hps⟩ := List.getElem_of_mem hp
  have hsp : survL.getD s (0, []) = p := by rw [List.getD_eq_getElem _ _ hs, hps]
  have h0 : SurvHost (n := 25) (toMatL 25 R.gram) Γ D.order survL s := by
    unfold SurvHost HostAt
    rw [hsp]
    exact ⟨v, H, htv⟩
  have hhost := T.root rfl gens_ok steps_ok s hs h0
  obtain ⟨v₀, H₀, h₀⟩ : HostAt (n := 25) (toMatL 25 R.gram) Γ (D.order.getD (survL.getD 0 (0, [])).1 []) (survL.getD 0 (0, [])).2 :=
    hhost
  rw [zl_eq] at H₀
  rw [tl_eq] at h₀
  have hdot := dotN_gmul (n := 25) R.gram (toMatL 25 R.gram) (fun _ _ => rfl)
  have htQ : Q (toMatL 25 R.gram) (toVec 25 tl) = 2 := by
    rw [Q_eq_Bf, ← hdot, ← htl_eq, tl_norm]
  have hzt : Bf (toMatL 25 R.gram) (toVec 25 zl) (toVec 25 tl) = 0 := by
    rw [HalfHostZ.Bf_comm H₀]
    exact HalfHostZ.zperp_int H₀ rfl _ (Or.inr htQ)
  have hcomp := pool_complete (n := 25) (by norm_num) (fun _ _ => rfl) (HalfHostZ.Bf_comm H₀)
    (complete : Complete (toMatL 25 R.gram) 3 _) htl_eq hzl_eq
    ppass (HalfHostZ.Q_z H₀ rfl) hzt
''' % (k, nm))
    if rep == k:
        out.append('''  have hul : toVec 25 Pools.%s_u = (2 : ℤ) • toVec 25 zl := by
    rw [u_eq]
    funext i
    show ((List.range 25).map fun i => 2 * zl.getD i 0).getD i 0 = _
    rw [getD_range_map _ _ i.2]
    rfl
  obtain ⟨hpool, hu⟩ := space_of_host hul hcomp H₀ h₀
  have hw := H₀.config
  rw [gram_eq] at hw
  obtain ⟨X, hX⟩ := holds_of_space rfl wf_ok data_ok hw hpool hu
  exact Spec.not_holds_of_unsat hF X hX

''' % nm)
    else:
        out.append('''  have hul : toVec 25 ul = (2 : ℤ) • toVec 25 zl := by
    rw [u_eq]
    funext i
    show ((List.range 25).map fun i => 2 * zl.getD i 0).getD i 0 = _
    rw [getD_range_map _ _ i.2]
    rfl
  obtain ⟨hpool, hu⟩ := space_of_host hul hcomp H₀ h₀
  have hw := H₀.config
  have hσ := sigma_of_alignB align_ok
  obtain ⟨w', hw', hpool', hu'⟩ := space_map (by norm_num) sim_ok hσ lu_ok hw hpool hu
  obtain ⟨X, hX⟩ := holds_of_space rfl wf_ok data_ok hw' hpool' hu'
  exact Spec.not_holds_of_unsat hF X hX

''')
    out.append('''/-- **No host of row %d contains a configuration with `u = 2z`** if the formula of the class is unsatisfiable. -/
theorem no_host_of_unsat (hF : GraphCert.Sat.CNF.Unsat Pools.%s_spec.cnf) {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {v : V → Fin R.n → ℚ} {z : Fin R.n → ℚ} {t : Fin R.n → ℤ}
    (H : HalfHost (formG R.G) Γ v (latZ R.n) z) (ht : Q R.G t = 2) (htv : ∀ k, formG R.G (v k) (ofInt t) = 0) :
    False := by
  obtain ⟨p, hp, v', H', h'⟩ := hosts_ok H ht htv
  exact pools_ok hF p hp v' H' h'

end KovalSRG69.Catalogue.Rows.Row%03d.Pools
''' % (k, nm, k))
    path = os.path.join(rowsdir, 'Pools%03d.lean' % k)
    with open(path, 'w') as f:
        f.write(''.join(out))
    return path


def main():
    args = sys.argv[1:]
    block, group = 50, 1
    if '--block' in args:
        i = args.index('--block'); block = int(args[i + 1]); del args[i:i + 2]
    if '--group' in args:
        i = args.index('--group'); group = int(args[i + 1]); del args[i:i + 2]
    orbitsdir, classesp, hostsdir, rowsdir = args[:4]
    classes = json.load(open(classesp))
    for a in args[4:]:
        print(emit(int(a), orbitsdir, classes, hostsdir, rowsdir, block, group, os.path.join(os.path.dirname(orbitsdir.rstrip('/')), 'duals')))


if __name__ == '__main__':
    main()
