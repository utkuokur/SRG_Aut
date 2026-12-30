"""Writes the Lean file of the hosts of one catalogue row (Kovaľ, Section 7).

usage: python3 -I tools/g8/hosts/emit_hosts.py HOSTSDIR ROWSDIR ROW [ROW ...] [--group G]
  HOSTSDIR  the certificates of tools/g8/hosts/hosts.py (runs/data/hosts, rowNNN.json); the row certificates are
            read from the folder certs next to it
  ROWSDIR   lean/KovalSRG69/Catalogue/Rows: reads RowNNN.lean (the length of `front`, the Gram matrix), writes HostsNNN.lean
  --group G chunks of the enumeration per kernel check (default 3).  In the rows with a c = 4 enumeration (tens of
            thousands of small chunks) the chunks of a check are those of a check `block_N` of RowNNN.lean, and the
            checks have the form of Det8/HostBlocks.lean

HostsNNN.lean imports RowNNN.lean (`R`, `front`, `enum_ok`) and KovalSRG69.Det8.HostCheck, defines the certificates
`D : HostsData` and proves by `decide +kernel`: `D.staticB = true`, `R.staticB = true`, the front, and per group of
chunks the records' checks `D.recB`.  The result `hosts_ok`: a host with `u = 2z` at any root of the row is a host at
a representative with `z` one of `D.survivors` (`survivors_eq` states the list); `no_host` when there is none.
"""
import sys, os, json, re

CH = 100  # list entries per definition
MAXCHUNKS = 300  # a row with more chunks is written in the form of Det8/HostBlocks.lean (as in tools/g8/emit_row.py)


def lint(x):
    """An integer literal as a constructor of `Int` (fast to elaborate and to evaluate in the kernel)."""
    x = int(x)
    return 'Int.ofNat %d' % x if x >= 0 else 'Int.negSucc %d' % (-x - 1)


def ilist(v):
    return '[' + ', '.join(lint(x) for x in v) + ']'


def gmul(G, y):
    n = len(G)
    return [sum(G[i][j] * y[j] for j in range(n)) for i in range(n)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


F, OFF = 32, 128  # the packing of the records (tools/g8/emit_row.py)
KEYP = 2 ** 61 - 1  # keys modulo this prime (`keyP` in HostCheck.lean)


def pkey(x):
    """The key of a record: its packed value `packFrom 0 x` (digits x_a + OFF in base 2^F) modulo KEYP."""
    return sum((int(t) + OFF) << (F * a) for a, t in enumerate(x)) % KEYP


def biglist(name, typ, items, out):
    """`name : typ` as the concatenation of definitions of at most CH entries."""
    if len(items) <= CH:
        out.append('noncomputable def %s : %s := [%s]\n' % (name, typ, ',\n  '.join(items)))
        return
    parts = []
    for p in range(0, len(items), CH):
        pn = '%s_%d' % (name, p // CH)
        parts.append(pn)
        out.append('noncomputable def %s : %s := [%s]\n' % (pn, typ, ',\n  '.join(items[p:p + CH])))
    out.append('noncomputable def %s : %s := %s\n' % (name, typ, ' ++ '.join(parts)))


def read_front(rowfile):
    """The packed starts X of the chunks (the list `front` of RowNNN.lean, or for a row with many chunks the salted list
    `frontS`, the `List.flatten` of parts `frontS_pN`) and `k0`."""
    s = open(rowfile).read()

    def body(name):
        h = 'def %s : List (ℕ × ℕ) := [' % name
        i = s.index(h) + len(h)
        return s[i:s.index(']', i)]

    if 'def front : List (ℕ × ℕ) := [' in s:
        text = body('front')
    else:
        h = 'def frontS : List (ℕ × ℕ) := List.flatten ['
        i = s.index(h) + len(h)
        parts = [p.strip() for p in s[i:s.index(']', i)].split(',')]
        assert parts == ['frontS_p%d' % j for j in range(len(parts))], 'parts of front'
        text = ', '.join(body(p) for p in parts)
    xs = [int(a) for a, b in re.findall(r'\((\d+), (\d+)\)', text)]
    if 'def frontS :' in s:
        xs = [x >> 64 for x in xs]       # without the salt
    k0 = int(re.search(r'\bk0 := (\d+)', s).group(1))
    assert xs == sorted(xs)
    return xs, k0


def chunk_lists(name, typ, per, many, out):
    """`nameCL : List typ`, the entries `per[j] : typ` of the chunks j, each with its own definition `nameCj`; with many
    chunks only the entries which are not empty have one, the empty ones at the end are left out (the checks read the
    entry j as `getD j []`), and the list is the `List.flatten` of parts."""
    if not many:
        for j, items in enumerate(per):
            biglist('%sC%d' % (name, j), typ, items, out)
        out.append('noncomputable def %sCL : List (%s) := [%s]\n'
                   % (name, typ, ', '.join('%sC%d' % (name, j) for j in range(len(per)))))
        return
    entries = []
    for j, items in enumerate(per):
        if items:
            biglist('%sC%d' % (name, j), typ, items, out)
        entries.append('%sC%d' % (name, j) if items else '[]')
    while entries and entries[-1] == '[]':
        entries.pop()
    parts = []
    for p in range(0, len(entries), 10 * CH):
        parts.append('%sCL_%d' % (name, p // (10 * CH)))
        out.append('noncomputable def %s : List (%s) := [%s]\n' % (parts[-1], typ, ', '.join(entries[p:p + 10 * CH])))
    out.append('noncomputable def %sCL : List (%s) := List.flatten [%s]\n' % (name, typ, ', '.join(parts)))


def read_groups(rowfile, nf):
    """The chunks of the checks `block_N : R.chunksB b (front.drop a) …` of RowNNN.lean, in order, as groups of chunks;
    a chunk which the row file checks in blocks of candidates (not in a block of chunks) is a group of its own."""
    s = open(rowfile).read()
    gs = [(int(n), int(a), int(b)) for n, b, a in
          re.findall(r"^theorem block_(\d+) : R\.chunksB (\d+) \(front\.drop (\d+)\)", s, re.M)]
    assert [g[0] for g in gs] == list(range(len(gs))) and all(b > 0 for _, a, b in gs), 'group checks'
    groups, j = [], 0
    for _, a, b in gs:
        assert a >= j, 'groups overlap'
        groups += [(c, 1) for c in range(j, a)]
        groups.append((a, b))
        j = a + b
    assert j <= nf, 'groups beyond the chunks'
    groups += [(c, 1) for c in range(j, nf)]
    return groups


def packv(x):
    return sum((int(t) + OFF) << (F * a) for a, t in enumerate(x))


def rec_of(x):
    """The record of +-x (last nonzero coordinate positive)."""
    for t in reversed(x):
        if t != 0:
            return list(x) if t > 0 else [-u for u in x]
    raise ValueError('zero vector')


def chunk_of(xs, k0, x):
    """The chunk j of the record x: xs[j] <= packv(x) < xs[j] + 2^(F k0)."""
    P = packv(x)
    import bisect
    j = bisect.bisect_right(xs, P) - 1
    assert j >= 0 and xs[j] <= P < xs[j] + (1 << (F * k0)), 'record outside the chunks'
    return j


def groups_text(groups, nf, chk):
    """The checks `chk` of the records per group of chunks, and `chunks_ok` for all chunks."""
    out = []
    for g, (a, b) in enumerate(groups):
        out.append('theorem group_%d : (List.range\' %d %d).all (%s) = true := by decide +kernel\n\n' % (g, a, b, chk))
    out.append('theorem chunks_ok : ∀ j < front.length, (%s) j = true := by\n' % chk)
    out.append('  intro j hj\n  have hl : front.length = %d := by decide +kernel\n' % nf)
    mem = 'List.range\' %d %d' % groups[-1]
    for gb in reversed(groups[:-1]):
        mem = 'List.range\' %d %d ++ (%s)' % (gb[0], gb[1], mem)
    lems = 'List.mem_append, List.mem_range\'_1' if len(groups) > 1 else 'List.mem_range\'_1'
    out.append('  have hj\' : j ∈ %s := by simp only [%s]; omega\n' % (mem, lems))
    if len(groups) == 1:
        # one group: nothing to split (`simp ... at hj'` would make no progress and fail)
        out.append('  exact List.all_eq_true.1 group_0 j hj\'\n\n')
    else:
        out.append('  simp only [List.mem_append] at hj\'\n')
        out.append('  rcases hj\' with %s\n' % ' | '.join('h' for _ in groups))
        for g in range(len(groups)):
            out.append('  · exact List.all_eq_true.1 group_%d j h\n' % g)
        out.append('\n')
    return ''.join(out)


def blocks_text(groups, nf):
    """The same in the form of Det8/HostBlocks.lean, for a row with many chunks."""
    out, last, done = [], 'recsUpTo_zero', 0         # `last` proves the checks of the first `done` chunks
    for g, (a, b) in enumerate(groups):
        assert a == done
        out.append('theorem block_%d : recsB R D %d (front.drop %d) (D.candsC.drop %d) (D.rootsC.drop %d) = true := by '
                   'decide +kernel\n\n' % (g, b, a, a, a))
        done = a + b
        out.append('theorem upto_%d : RecsUpTo R D front %d := %s.step %d block_%d\n\n' % (done, done, last, b, g))
        last = 'upto_%d' % done
    assert done == nf
    out.append('theorem chunks_ok : RecsUpTo R D front front.length := by\n'
               '  have hl : front.length = %d := by decide +kernel\n  exact hl ▸ %s\n\n' % (nf, last))
    return ''.join(out)


def emit(k, hostsdir, rowsdir, group):
    d = json.load(open(os.path.join(hostsdir, 'row%03d.json' % k)))
    cert = json.load(open(os.path.join(os.path.dirname(hostsdir.rstrip('/')), 'certs', 'row%03d.json' % k)))
    if cert['c'] == 4:
        group = None                         # the groups of the row file
    G = cert['gram']
    n = len(G)
    rowfile = os.path.join(rowsdir, 'Row%03d.lean' % k)
    xs, k0 = read_front(rowfile)
    nf = len(xs)
    many = nf > MAXCHUNKS
    assert many == (group is None), 'the form of the checks'
    # the candidates in the order of the chunks (the order of `D.cands`, the flattened `candsC`)
    perm = sorted(range(len(d['cands'])), key=lambda i: (chunk_of(xs, k0, d['cands'][i]), i))
    kill = d['kill']
    cands = [d['cands'][i] for i in perm]
    gens = d['refl']['gens']
    order = d['refl']['order']
    m = len(d['comps'])
    parent = d['refl']['parent']
    hosts = []
    survivors = []
    duals = []      # the distinct characteristic vectors of the certificates
    dual_index = {}
    for c, h in enumerate(d['hosts']):
        t = order[c]
        ht = gmul(G, t)
        assert dot(t, ht) == 2
        if not cands:
            hosts.append('(%s, .cands [] [])' % ilist(ht))
        elif h['unit'] is not None:
            hosts.append('(%s, .unit %s)' % (ilist(ht), ilist(h['unit'])))
        elif h['hostrank'] is not None:
            y = h['hostrank']
            hosts.append('(%s, .hostrank %s %s)' % (ilist(ht), ilist(y), ilist(gmul(G, y))))
        else:
            cs = []
            rk = []
            assert len(h['cands']) == len(cands)
            for i, (z, cc) in enumerate(zip(cands, [h['cands'][i] for i in perm])):
                hz = gmul(G, z)
                if cc['kind'] == 'dual':
                    y = tuple(cc['y'])
                    if y not in dual_index:
                        dual_index[y] = len(duals)
                        duals.append(y)
                    cs.append('(%s, %s, .dual %d)' % (ilist(z), ilist(hz), dual_index[y]))
                elif cc['kind'] == 'rank':
                    cs.append('(%s, %s, .rank %s %s)' % (ilist(z), ilist(hz), ilist(cc['y']), ilist(gmul(G, cc['y']))))
                    rk.append('(%s, %s, %s)' % (ilist(hz), ilist(cc['y']), ilist(gmul(G, cc['y']))))
                elif cc['kind'] == 'survive':
                    cs.append('(%s, %s, .survive)' % (ilist(z), ilist(hz)))
                    survivors.append((c, z))
                else:
                    raise ValueError('certificate kind %s not supported' % cc['kind'])
            hosts.append(('cs', c, ht, cs, rk))
    out = []
    out.append('import KovalSRG69.Catalogue.Rows.Row%03d\nimport KovalSRG69.Det8.%s\n\n'
               % (k, 'HostBlocks' if many else 'HostCheck'))
    kinds = {}
    for h in d['hosts']:
        key = 'unit' if h['unit'] is not None else 'hostrank' if h['hostrank'] is not None else 'cands'
        kinds[key] = kinds.get(key, 0) + 1
    out.append('/-! Hosts of row %d of Borcherds\' table (Kovaľ, Section 7): %d representatives, %d candidates, '
               '%d records of norm ≤ 3, %d roots; %d survivors.  Generated by tools/g8/hosts/emit_hosts.py. -/\n\n'
               % (k, m, len(cands), d['nrec'], len(order), len(survivors)))
    out.append('namespace KovalSRG69.Catalogue.Rows.Row%03d.Hosts\n\n' % k)
    out.append('open KovalSRG69.Catalogue KovalSRG69.Det8 KovalSRG69.Det8.Host\n\n')
    biglist('killL', 'List (List ℤ)', [ilist(r) for r in kill], out)
    biglist('killDL', 'List (List ℤ)', [ilist(gmul(G, r)) for r in kill], out)
    cc = [[] for _ in range(nf)]
    for z in cands:
        assert rec_of(z) == list(z)
        cc[chunk_of(xs, k0, z)].append('(%d, %s)' % (pkey(z), ilist(z)))
    chunk_lists('cands', 'List (ℕ × List ℤ)', cc, many, out)
    biglist('gensL', 'List (List ℤ)', [ilist(g) for g in gens], out)
    biglist('gensDL', 'List (List ℤ)', [ilist(gmul(G, g)) for g in gens], out)
    biglist('orderL', 'List (List ℤ)', [ilist(r) for r in order], out)
    pos = {tuple(r): i for i, r in enumerate(order)}
    rc = [[] for _ in range(nf)]
    for r in order:
        if rec_of(r) == list(r):
            rc[chunk_of(xs, k0, r)].append('(%d, %d, %d)' % (pkey(r), pos[tuple(r)], pos[tuple(-u for u in r)]))
    chunk_lists('roots', 'List (ℕ × ℕ × ℕ)', rc, many, out)
    biglist('parentL', 'List (ℕ × ℕ)', ['(%d, %d)' % (a, j) for a, j in parent], out)
    hitems = []
    for c, h in enumerate(hosts):
        if isinstance(h, tuple):
            _, c_, ht, cs, rk = h
            biglist('cs%d' % c, 'List (List ℤ × List ℤ × CandCert)', cs, out)
            biglist('rk%d' % c, 'List (List ℤ × List ℤ × List ℤ)', rk, out)
            hitems.append('(%s, .cands cs%d rk%d)' % (ilist(ht), c, c))
        else:
            hitems.append(h)
    biglist('hostsL', 'List (List ℤ × HostCert)', hitems, out)
    biglist('dualsL', 'List (List ℤ × List ℤ)', ['(%s, %s)' % (ilist(y), ilist(gmul(G, list(y)))) for y in duals], out)
    out.append('\nnoncomputable def D : HostsData where\n  n := 25\n  gram := R.gram\n  kill := killL\n'
               '  killD := killDL\n  candsC := candsCL\n  gens := gensL\n  gensD := gensDL\n  order := orderL\n'
               '  rootsC := rootsCL\n  m := %d\n  parent := parentL\n  hosts := hostsL\n  duals := dualsL\n\n' % m)
    biglist('survL', 'List (ℕ × List ℤ)', ['(%d, %s)' % (c, ilist(z)) for c, z in survivors], out)
    out.append('\n')
    out.append('theorem static_core : D.coreB = true := by decide +kernel\n\n')
    for c in range(m):
        out.append('theorem host_%d : D.hostOK %d = true := by decide +kernel\n\n' % (c, c))
    out.append('theorem static_ok : D.staticB = true :=\n  D.staticB_of static_core fun c hc => match c, hc with\n')
    for c in range(m):
        out.append('    | %d, _ => host_%d\n' % (c, c))
    out.append('    | _ + %d, h => absurd h (by show ¬ _ < %d; omega)\n\n' % (m, m))
    out.append('theorem staticR : R.staticB = true := by decide +kernel\n\n')
    out.append('theorem front_eq\' : R.toSetup.front R.fuel R.k0 R.E0 = front := %s\n\n'
               % ('front_eq' if many else 'by decide +kernel'))
    if group is None:
        groups = read_groups(rowfile, nf)
    else:
        groups = [(a, min(group, nf - a)) for a in range(0, nf, group)]
    chk = ('fun j => (R.toSetup.chunk R.fuel R.k0 (front.getD j (0, 0))).all fun r => '
           'decide (r ≠ bad) && D.recB (D.candsC.getD j []) (D.rootsC.getD j []) r.1 (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)')
    if many:
        out.append(blocks_text(groups, nf))
    else:
        out.append(groups_text(groups, nf, chk))
    out.append('''theorem recs_ok : ∀ j < front.length, ∀ r ∈ R.toSetup.chunk R.fuel R.k0 (front.getD j (0, 0)),
    decide (r ≠ bad) = true ∧ D.recB (D.candsC.getD j []) (D.rootsC.getD j []) r.1
      (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1) = true := by
  intro j hj r hr
  have h := List.all_eq_true.1 (chunks_ok j hj) r hr
  simpa only [Bool.and_eq_true] using h

theorem enum_ok' : R.EnumOK :=
  enumOK_of R enum_ok front_eq' fun st hst hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    simpa using (recs_ok j hj bad (by rwa [List.getD_eq_getElem _ _ hj])).1

theorem complete : Complete R.G 3 ((R.allRecs front).map fun r => (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)) :=
  (complete_of_enum R (RowData.staticB_spec staticR) enum_ok' front_eq').mono (by decide +kernel)

theorem recB_ok : ∀ p ∈ (R.allRecs front).map (fun r => (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)),
    ∃ cs : List (ℕ × List ℤ), (∀ c ∈ cs, c.2 ∈ D.cands) ∧ ∃ rs X, D.recB cs rs X p = true := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨st, hst, hrc⟩ := List.mem_flatMap.1 hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
  exact ⟨_, cands_of_getD D j, _, _, (recs_ok j hj r (by rwa [List.getD_eq_getElem _ _ hj])).2⟩

theorem survivors_eq : D.survivors = survL := by decide +kernel

''')
    out.append('''/-- **The hosts of row %d**: a host with `u = 2z` at a root `t` of the row gives a host at a representative
`D.rep c` with `z` a survivor `(c, z)` of `D.survivors`. -/
theorem hosts_ok {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {v : V → Fin R.n → ℚ} {z : Fin R.n → ℚ} {t : Fin R.n → ℤ} (H : HalfHost (formG R.G) Γ v (latZ R.n) z)
    (ht : Q R.G t = 2) (htv : ∀ k, formG R.G (v k) (ofInt t) = 0) :
    ∃ p ∈ D.survivors, ∃ v' : V → Fin R.n → ℚ, HalfHost (formG R.G) Γ v' (latZ R.n) (ofInt (toVec R.n p.2)) ∧
      ∀ k, formG R.G (v' k) (ofInt (D.rep p.1)) = 0 :=
  rowHostsOK D rfl R.G (fun _ _ => rfl) complete static_ok recB_ok H ht htv
''' % k)
    if not survivors:
        out.append('''
/-- **No host of row %d contains a configuration with `u = 2z`.** -/
theorem no_host {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {v : V → Fin R.n → ℚ} {z : Fin R.n → ℚ} {t : Fin R.n → ℤ} (H : HalfHost (formG R.G) Γ v (latZ R.n) z)
    (ht : Q R.G t = 2) (htv : ∀ k, formG R.G (v k) (ofInt t) = 0) : False := by
  obtain ⟨p, hp, -⟩ := hosts_ok H ht htv
  rw [survivors_eq] at hp
  exact List.not_mem_nil hp
''' % k)
    out.append('\nend KovalSRG69.Catalogue.Rows.Row%03d.Hosts\n' % k)
    path = os.path.join(rowsdir, 'Hosts%03d.lean' % k)
    with open(path, 'w') as f:
        f.write(''.join(out))
    return path, len(survivors)


def main():
    args = sys.argv[1:]
    group = 3
    if '--group' in args:
        i = args.index('--group')
        group = int(args[i + 1])
        del args[i:i + 2]
    hostsdir, rowsdir = args[0], args[1]
    for a in args[2:]:
        path, ns = emit(int(a), hostsdir, rowsdir, group)
        print(path, 'survivors', ns)


if __name__ == '__main__':
    main()
