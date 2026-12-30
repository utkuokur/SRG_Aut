"""Writes the Lean files which assemble `NoG8Configuration` from the catalogue rows (Det8/Assembly.lean).

usage: python3 -I tools/g8/emit_facts.py ROWSDIR OUTDIR [--block B] [--rows A-B] [--partial] [--pooldata FILE]
  ROWSDIR   lean/KovalSRG69/Catalogue/Rows: reads RowNNN.lean (hist0/1/2), HostsNNN.lean (no_host or survivors),
            PoolsNNN.lean (the class of the formula of a row with survivors), AutLowerNNN.lean (aut_ge) for the 13
            larger rows of the look-alike pairs
  OUTDIR    lean/KovalSRG69/Catalogue/Facts: writes Table.lean, BlockBB.lean (B rows each, default 20), All.lean
  --rows    only the blocks meeting rows A..B, restricted to these rows (a test)
  --partial rows without row files get the entry (0, 0) in the table; no `sep_ok`, no All.lean (a test)
  --pooldata  lean/KovalSRG69/Det8/PoolData.lean (default: found from the location of this script): the order of
            `Pools.specs`

Table.lean: `sepTable` (the fingerprint `invFp` and the lower bound of each row, computed here from the histograms of
the row files with `profW`) and `sep_ok : sepB sepTable = true` (decide +kernel).  BlockBB.lean: per row `facts_NNN :
∃ G, RowFacts G (autOrder NNN) (loOf sepTable NNN) (fpOf sepTable NNN)` from `static_ok`, `aut_le`, `prof0..2`,
`hists0..2` of RowNNN.lean, `aut_ge` of AutLowerNNN.lean, and the hosts:
  * `no_host` of HostsNNN.lean (no survivors);
  * `no_host_of_unsat` of PoolsNNN.lean (rows with survivors), with the verdict on the formula of the row's class from
    the hypothesis `hcnf : ∀ F ∈ Pools.formulas, Unsat F` of the main theorem (`unsat_of_spec`); these `facts_NNN`, the
    blocks containing them, `catalogueFacts` and `noG8Configuration` take `hcnf`;
  * `noHalfHost_of_no_root` with `row_ok` and `prof1` of RowNNN.lean for a row whose histogram of the vectors of norm 2
    is empty (rows 0 and 1; they have no hosts file);
`block : ∀ k : Fin 665, a ≤ k → k < b → …`.  All.lean: `catalogueFacts : CatalogueFacts sepTable` and
`noG8Configuration : NoG8Configuration`.
"""
import sys, os, re

N_ROWS = 665
P61 = 2 ** 61 - 1
M89 = 2 ** 89 - 1
# the hypothesis of the main theorem on the six formulas of the pool classes (the verdicts of cake_lpr)
HYP = '(hcnf : ∀ F ∈ KovalSRG69.Det8.PoolCNF.Pools.formulas, GraphCert.Sat.CNF.Unsat F)'
HYPARG = 'hcnf'
SPECS = None  # the names of `Pools.specs` in order (PoolData.lean)


def profW(q, p):
    """`profW` of Assembly.lean."""
    x = 1000003
    for a in [q] + list(p):
        x = x * 4294967311 + a + 1
    return (x ** 3 % P61) ** 3 % M89


def defbody(s, name):
    """The body of `noncomputable def NAME : … := BODY` (up to the next blank line)."""
    m = re.search(r'noncomputable def %s : [^\n]*?:= ' % re.escape(name), s)
    if m is None:
        raise KeyError(name)
    return s[m.end():s.index('\n\n', m.end())]


def evalhist(s, name):
    """The value of a histogram definition (blocks may be sub-definitions joined by ++)."""
    body = defbody(s, name)
    env = {n: evalhist(s, n) for n in set(re.findall(r'\b(hist\d+_b\d+)\b', body))}
    return eval(body.replace(' ++ ', ' + '), {'__builtins__': {}}, env)


_rows = {}


def rowtext(rowsdir, k):
    if k not in _rows:
        _rows[k] = open(os.path.join(rowsdir, 'Row%03d.lean' % k)).read()
    return _rows[k]


def fingerprint(rowsdir, k):
    s = rowtext(rowsdir, k)
    fp = 0
    for q, name in ((1, 'hist0'), (2, 'hist1'), (3, 'hist2')):
        for blk in evalhist(s, name):
            keys = [tuple(p) for p, c in blk]
            assert len(keys) == len(set(keys)), (k, name)
            fp += sum(c * profW(q, p) for p, c in blk)
    return fp


def rootless(rowsdir, k):
    """The row has no vector of norm 2: its histogram `hist1` is empty."""
    return sum(c for blk in evalhist(rowtext(rowsdir, k), 'hist1') for p, c in blk) == 0


def read_orders(path):
    """The table orders `autOrders` of Catalogue/Orders.lean (one per line, with the row in a comment)."""
    s = open(path).read()
    i = s.index('def autOrders : List ℕ := [')
    rows = re.findall(r'^\s*(\d+),?\s*--\s*(\d+) ', s[i:s.index(']', i)], re.M)
    assert [int(k) for n, k in rows] == list(range(N_ROWS)), 'autOrders'
    return [int(n) for n, k in rows]


def lower(rowsdir, k):
    path = os.path.join(rowsdir, 'AutLower%03d.lean' % k)
    if not os.path.exists(path):
        return 0
    return int(re.search(r'theorem aut_ge : (\d+) ≤', open(path).read()).group(1))


def hostkind(rowsdir, k):
    """'root' (no roots), 'none' (no survivors) or the class name of the formula of the surviving pools."""
    if rootless(rowsdir, k):
        return 'root'
    hp = os.path.join(rowsdir, 'Hosts%03d.lean' % k)
    if not os.path.exists(hp):
        raise SystemExit('row %d: roots but no hosts file' % k)
    if 'theorem no_host ' in open(hp).read():
        return 'none'
    pp = os.path.join(rowsdir, 'Pools%03d.lean' % k)
    if not os.path.exists(pp):
        raise SystemExit('row %d: survivors but no pools file' % k)
    m = re.search(r'theorem no_host_of_unsat \(hF : GraphCert\.Sat\.CNF\.Unsat Pools\.(\w+)_spec\.cnf\)',
                  open(pp).read())
    assert m and m.group(1) in SPECS, ('pools file', k)
    return m.group(1)


def surv(rowsdir, k):
    return hostkind(rowsdir, k) not in ('root', 'none')


def hb(on):
    """The binder of the hypothesis (with a leading space), if it is used."""
    return ' ' + HYP if on else ''


def ha(on):
    return ' ' + HYPARG if on else ''


def mem_proof(i):
    """A proof of `specs[i] ∈ specs` (`specs` unfolds to a list literal)."""
    t = 'List.mem_cons_self'
    for _ in range(i):
        t = 'List.mem_cons_of_mem _ (%s)' % t
    return t


def rowfacts(rowsdir, k):
    R = 'Rows.Row%03d' % k
    H = 'Rows.Row%03d.Hosts' % k
    P = 'Rows.Row%03d.Pools' % k
    kind = hostkind(rowsdir, k)
    out = []
    for q in range(3):
        out.append('theorem nd_%03d_%d : ∀ H ∈ %s.hist%d, (H.map Prod.fst).Nodup := forall_mem_of_getD fun k hk => by\n'
                   '  have := %s.hists%d k hk\n'
                   '  simp only [RowData.histOKr, Bool.and_eq_true, decide_eq_true_eq] at this\n'
                   '  exact this.1.1\n\n' % (k, q, R, q, R, q))
    out.append('theorem fp_%03d : invFp (%s.R.gramAt 25) = fpOf sepTable %d :=\n'
               '  (invFp_row %s.R rfl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩\n'
               '    %s.prof0 %s.prof1 %s.prof2 nd_%03d_0 nd_%03d_1 nd_%03d_2).trans (by decide +kernel)\n\n'
               % (k, R, k, R, R, R, R, k, k, k))
    if lower(rowsdir, k):
        lo = ('aut_ge_of_gram (M := Rows.AutLower%03d.gram) (by decide +kernel) (by decide +kernel)\n'
              '      Rows.AutLower%03d.aut_ge' % (k, k))
    else:
        lo = '(by decide +kernel : loOf sepTable %d = 0).trans_le (Nat.zero_le _)' % k
    if kind == 'root':
        hosts = ('noHalfHost_of_no_root rfl %s.row_ok (by decide +kernel) (by decide +kernel) %s.prof1\n'
                 '      (by decide +kernel)' % (R, R))
    elif kind == 'none':
        hosts = 'fun _ _ _ _ _ _ _ _ H ht htv => %s.no_host H ht htv' % H
    else:
        i = SPECS.index(kind)
        hosts = ('fun _ _ _ _ _ _ _ _ H ht htv => %s.no_host_of_unsat\n'
                 '      (unsat_of_spec %s (s := ("%s", KovalSRG69.Det8.PoolCNF.Pools.%s_spec))\n'
                 '        (%s)) H ht htv' % (P, HYPARG, kind, kind, mem_proof(i)))
    out.append('theorem facts_%03d%s :\n    ∃ G, RowFacts.{u} G (autOrder %d) (loOf sepTable %d) (fpOf sepTable %d) :=\n'
               '  ⟨_, rowFacts_of_row rfl %s.static_ok (by decide +kernel) (by decide +kernel)\n'
               '    (%s.aut_le.trans_eq (by decide +kernel))\n    (%s)\n    fp_%03d\n    (%s)⟩\n\n'
               % (k, hb(surv(rowsdir, k)), k, k, k, R, R, lo, k, hosts))
    return ''.join(out)


def emit_block(rowsdir, outdir, b, a, e):
    imps = []
    for k in range(a, e):
        kind = hostkind(rowsdir, k)
        if kind == 'root':
            imps.append('import KovalSRG69.Catalogue.Rows.Row%03d\n' % k)
        elif kind == 'none':
            imps.append('import KovalSRG69.Catalogue.Rows.Hosts%03d\n' % k)
        else:
            imps.append('import KovalSRG69.Catalogue.Rows.Pools%03d\n' % k)
        if lower(rowsdir, k):
            imps.append('import KovalSRG69.Catalogue.Rows.AutLower%03d\n' % k)
    out = [''.join(imps), 'import KovalSRG69.Catalogue.Facts.Table\n\n',
           '/-! The facts of the rows %d to %d of Borcherds\' table (`RowFacts`, Det8/Assembly.lean).  Generated by\n'
           'tools/g8/emit_facts.py. -/\n\n' % (a, e - 1),
           'namespace KovalSRG69.Catalogue.Facts.Block%02d\n\n' % b,
           'open KovalSRG69.Catalogue KovalSRG69.Catalogue.Facts KovalSRG69.Det8.Assembly\n\nuniverse u\n\n']
    for k in range(a, e):
        out.append(rowfacts(rowsdir, k))
    bs = any(surv(rowsdir, k) for k in range(a, e))
    out.append('theorem block%s : ∀ k : Fin 665, %d ≤ k.1 → k.1 < %d →\n'
               '    ∃ G, RowFacts.{u} G (autOrder k) (loOf sepTable k) (fpOf sepTable k) := by\n'
               '  intro ⟨k, hk⟩ h1 h2\n  simp only at h1 h2\n  interval_cases k\n'
               '  exacts [%s]\n\n' % (hb(bs), a, e, ', '.join('facts_%03d%s' % (k, ha(surv(rowsdir, k)))
                                                              for k in range(a, e))))
    out.append('end KovalSRG69.Catalogue.Facts.Block%02d\n' % b)
    with open(os.path.join(outdir, 'Block%02d.lean' % b), 'w') as f:
        f.write(''.join(out))


def main():
    global SPECS
    args = sys.argv[1:]
    block, partial, only = 20, False, None
    pooldata = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean', 'KovalSRG69', 'Det8', 'PoolData.lean')
    if '--block' in args:
        i = args.index('--block'); block = int(args[i + 1]); del args[i:i + 2]
    if '--rows' in args:
        i = args.index('--rows'); a, b = args[i + 1].split('-'); only = (int(a), int(b)); del args[i:i + 2]
    if '--partial' in args:
        args.remove('--partial'); partial = True
    if '--pooldata' in args:
        i = args.index('--pooldata'); pooldata = args[i + 1]; del args[i:i + 2]
    rowsdir, outdir = args
    s = open(pooldata).read()
    i = s.index('def specs : List (String × Spec) :=')
    SPECS = re.findall(r'\("(\w+)", (\w+)_spec\)', s[i:s.index('\n\n', i)])
    assert all(a == b for a, b in SPECS), SPECS
    SPECS = [a for a, b in SPECS]
    os.makedirs(outdir, exist_ok=True)
    table = []
    for k in range(N_ROWS):
        path = os.path.join(rowsdir, 'Row%03d.lean' % k)
        if os.path.exists(path) and 'noncomputable def hist0 ' in rowtext(rowsdir, k):
            table.append((fingerprint(rowsdir, k), lower(rowsdir, k)))
        elif partial:
            table.append((0, 0))
        else:
            raise SystemExit('row %d: no row file with histograms' % k)
    if not partial:
        # the check `sepB` of the kernel: equal fingerprints only with disjoint bounds lo <= |Aut| <= N
        orders = read_orders(os.path.join(os.path.dirname(pooldata), '..', 'Catalogue', 'Orders.lean'))
        for i in range(N_ROWS):
            for j in range(i + 1, N_ROWS):
                if table[i][0] == table[j][0]:
                    assert orders[i] < table[j][1] or orders[j] < table[i][1], ('fingerprints collide', i, j)
    t = ['import KovalSRG69.Det8.Assembly\n\n',
         '/-! The separation table of the 665 rows of Borcherds\' table: `(invFp, lower bound on |Aut|)` per row (the\n'
         'fingerprints from the histograms of the row files, the lower bounds from `aut_ge` of AutLowerNNN.lean).\n'
         'Generated by tools/g8/emit_facts.py. -/\n\n',
         'namespace KovalSRG69.Catalogue.Facts\n\nopen KovalSRG69.Det8.Assembly\n\n',
         '/-- `(fingerprint, lower bound)` of the rows 0 to 664. -/\n',
         'def sepTable : List (ℕ × ℕ) := [%s]\n\n' % ',\n  '.join('(%d, %d)' % e for e in table)]
    if not partial:
        t.append('theorem sep_ok : sepB sepTable = true := by decide +kernel\n\n')
    t.append('end KovalSRG69.Catalogue.Facts\n')
    with open(os.path.join(outdir, 'Table.lean'), 'w') as f:
        f.write(''.join(t))
    blocks = [(b, a, min(a + block, N_ROWS)) for b, a in enumerate(range(0, N_ROWS, block))]
    for b, a, e in blocks:
        if only is None or (a <= only[1] and only[0] < e):
            emit_block(rowsdir, outdir, b, max(a, only[0]) if only else a, min(e, only[1] + 1) if only else e)
    if partial:
        return
    bsurv = {b: any(surv(rowsdir, k) for k in range(a, e)) for b, a, e in blocks}
    anys = any(bsurv.values())
    out = [''.join('import KovalSRG69.Catalogue.Facts.Block%02d\n' % b for b, _, _ in blocks), '\n',
           '/-! **Kovaľ, Sections 7 and 8**: `NoG8Configuration` from the facts of the 665 rows and the verdicts on the\n'
           'six formulas of the pool classes.  Generated by tools/g8/emit_facts.py. -/\n\n',
           'namespace KovalSRG69.Catalogue.Facts\n\nopen KovalSRG69.Det8.Assembly\n\nuniverse u\n\n',
           '/-- The facts of the 665 rows of Borcherds\' table (`CatalogueFacts`). -/\n'
           'theorem catalogueFacts%s : CatalogueFacts.{u} sepTable where\n  rows k :=\n' % hb(anys)]
    for b, a, e in blocks[:-1]:
        out.append('    if h%d : k.1 < %d then Block%02d.block%s k (by omega) h%d else\n' % (b, e, b, ha(bsurv[b]), b))
    b, a, e = blocks[-1]
    out.append('    Block%02d.block%s k (by omega) k.2\n  sep := sep_ok\n\n' % (b, ha(bsurv[b])))
    out.append('/-- **Kovaľ, Sections 7 and 8**: no configuration lies in a lattice of the genus `G8`. -/\n'
               'theorem noG8Configuration%s : KovalSRG69.NoG8Configuration.{u} :=\n'
               '  noG8Configuration_of_facts (catalogueFacts%s)\n\nend KovalSRG69.Catalogue.Facts\n'
               % (hb(anys), ha(anys)))
    with open(os.path.join(outdir, 'All.lean'), 'w') as f:
        f.write(''.join(out))


if __name__ == '__main__':
    main()
