#!/usr/bin/env python3
"""The orbit matrix of every listed solution, as Lean data.

  classes_data.py om OUT.lean
      writes `omP5` (the 138 orbit matrices of the census, from ../lattice5/data/om_p5_f3.json).
  classes_data.py cls DIR PREFIX COUNT NAME OUT.lean [--no-as]
      for k = 0 .. COUNT-1 reads DIR/PREFIX_k.cands (the piece, printed by Lean), DIR/PREFIX_k.sols.json (the listed
      solutions) and DIR/PREFIX.fixed (the three fixed-vertex vectors), finds for every solution its class among the
      138 and the reordering (nauty), checks it, and writes `def NAME_k : List (Nat × List Nat × List Nat)`
      (class, the 17 positions in the order of the orbits of the class, the order of the fixed vertices), aligned
      with the list of solutions, and the tables `NAMET_k`, `NAMEA_k` of the inner products of the candidates
      (one number per row, three bits per entry), the piece `NAMEpc_k` and the fixed-vertex vectors `NAMEas` as
      literal lists (`--no-as`: without `NAMEas`, for a caller that has a Lean term for these vectors and gives
      it to `proof` as AS).  Not trusted: Lean checks every entry (`SRG88K.gramTableOK`, `fixedTableOK`, `classOK`).
  classes_data.py proof COUNT NAME SOLS PIECE MODULE IMPORTS OUT.lean [AS [COUNTS]]
      the Lean file with the kernel checks for the pieces 0 .. COUNT-1: `pc_k` (the piece `PIECE k` is the literal
      list), `tab_k`, `fix_k`, `sol_k`, `cls_k`, and `piece_k : ∀ s ∈ SOLS_k, HasClass (PIECE k) AS omP5 s`.  SOLS is
      the name of the solution lists (`SOLS_k`), MODULE the Lean namespace, IMPORTS a comma-separated list, AS the
      Lean term for the three fixed-vertex vectors (default `NAMEas`), COUNTS the numbers of solutions of the
      pieces (comma-separated): then the solutions are checked in bins of 300 (`cls_k_j`) and every piece gets
      its own file `OUT_k.lean` (the memory of the kernel checks adds up within a file: about 3 GB per piece).

Project venv (pynauty).
"""
import sys, os, json, ast
import pynauty
HERE = os.path.dirname(os.path.abspath(__file__))
BSIZE = 300      # solutions per kernel check (about 4.5 MB of kernel memory per solution)
OM = json.load(open(os.path.join(HERE, "..", "lattice5", "data", "om_p5_f3.json")))
F = OM["f"]; MATS = OM["matrices"]
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def lit(x): return str(x) if x >= 0 else f"({x} : Int)"

def graph(Q):
    """the coloured graph of orbit_matrices.canonical"""
    M = len(Q); vcol = {}
    for i in range(M): vcol.setdefault(("v", i < F, Q[i][i]), []).append(i)
    adj = {i: [] for i in range(M)}; n = M
    for i in range(M):
        for j in range(i + 1, M):
            c = (Q[i][j], Q[j][i])
            if c == (0, 0): continue
            adj[n] = [i, j]; vcol.setdefault(("e", c), []).append(n); n += 1
    keys = sorted(vcol)
    g = pynauty.Graph(n, directed=False, adjacency_dict=adj, vertex_coloring=[set(vcol[k]) for k in keys])
    return (tuple((k, len(vcol[k])) for k in keys), pynauty.certificate(g)), pynauty.canon_label(g)

def pack(digits): return sum(q << (3 * j) for j, q in enumerate(digits))

if sys.argv[1] == "om":
    o = ["/-!", "# The 138 orbit matrices of the census (generated)", "",
         "Written by `tools/srg88/census_parent/classes_data.py om` from `tools/srg88/lattice5/data/om_p5_f3.json`:",
         "`omP5` (rows and columns: three fixed vertices, then 17 orbits of length 5).", "-/", "",
         "namespace SRG88K", "", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", "",
         "def omP5 : List (List (List Nat)) := [\n" + ",\n".join(
             "  [" + ", ".join("[" + ", ".join(map(str, r)) + "]" for r in Q) + "]" for Q in MATS) + "]", "",
         "end SRG88K"]
    open(sys.argv[2], "w").write("\n".join(o) + "\n"); print("omP5:", len(MATS), "matrices"); sys.exit()

if sys.argv[1] == "proof":
    count, name, sols, piece, module, imports, out = int(sys.argv[2]), *sys.argv[3:9]
    asx = sys.argv[9] if len(sys.argv) > 9 else name + "as"
    counts = [int(x) for x in sys.argv[10].split(",")] if len(sys.argv) > 10 else None
    def head(k=None):
        return [f"import {m}" for m in imports.split(",")] + ["", "/-!",
                f"# The orbit matrices of the listed solutions `{sols}`" + ("" if k is None else f", piece {k}") + ": kernel checks (generated)", "",
                "Written by `tools/srg88/census_parent/classes_data.py proof`.", "-/", "",
                f"namespace {module}", "", "open SRG88K SRG88O5O11.Census", ""]
    def checks(k):
        o = [f"theorem pc_{k} : ({piece} {k} == {name}pc_{k}) = true := by decide +kernel",
             f"theorem tab_{k} : gramTableOK {name}pc_{k} {name}pc_{k} {name}T_{k} 0 = true := by decide +kernel",
             f"theorem fix_{k} : fixedTableOK {name}pc_{k} {asx} {name}A_{k} = true := by decide +kernel",
             f"theorem sol_{k} : {sols}_{k}.all solOK = true := by decide +kernel"]
        if counts is None:
            return o + [f"theorem cls_{k} : zipAllOK (classOK {name}T_{k} {name}A_{k} omP5) {sols}_{k} {name}_{k} = true := by",
                        "  decide +kernel",
                        f"theorem piece_{k} : ∀ s ∈ {sols}_{k}, HasClass ({piece} {k}) {asx} omP5 s :=",
                        f"  class_of_piece _ _ pc_{k} {asx} rfl _ _ tab_{k} fix_{k} omP5 omP5_small _ sol_{k} _ cls_{k}", ""]
        nb = -(-counts[k] // BSIZE)
        for j in range(nb):
            o += [f"theorem cls_{k}_{j} : zipAllOK (classOK {name}T_{k} {name}A_{k} omP5)",
                  f"    (({sols}_{k}.drop ({j} * {BSIZE})).take {BSIZE}) (({name}_{k}.drop ({j} * {BSIZE})).take {BSIZE}) = true := by",
                  "  decide +kernel"]
        return o + [f"theorem piece_{k} : ∀ s ∈ {sols}_{k}, HasClass ({piece} {k}) {asx} omP5 s :=",
                    f"  class_of_piece' _ _ pc_{k} {asx} rfl _ _ tab_{k} fix_{k} omP5 omP5_small _ sol_{k}",
                    f"    (exists_of_bins _ _ {name}_{k} {BSIZE} {nb} (by norm_num) (by decide +kernel) (by",
                    "      intro j hj", "      interval_cases j"] + [f"      · exact cls_{k}_{j}" for j in range(nb)] + ["      ))", ""]
    if counts is None:          # one file
        o = head()
        for k in range(count): o += checks(k)
        o += [f"end {module}"]
        open(out, "w").write("\n".join(o) + "\n"); print("written", out); sys.exit()
    # one file per piece (the kernel checks of one file share its memory), and a file that imports them
    base = out[:-len(".lean")]; mod = base[base.index("lean/") + 5:].replace("/", ".") if "lean/" in base else os.path.basename(base)
    for k in range(count):
        open(f"{base}_{k}.lean", "w").write("\n".join(head(k) + checks(k) + [f"end {module}"]) + "\n")
    open(out, "w").write("\n".join(f"import {mod}_{k}" for k in range(count)) + "\n")
    print("written", out, "and", count, "piece files"); sys.exit()


d, prefix, count, name, out = sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6]
with_as = sys.argv[7:] != ["--no-as"]
assert sys.argv[7:] in ([], ["--no-as"]), "usage: classes_data.py cls DIR PREFIX COUNT NAME OUT.lean [--no-as]"
classes = {}
for c, Q in enumerate(MATS):
    cert, lab = graph(Q); classes[cert] = (c, lab)
fixed = ast.literal_eval(open(os.path.join(d, prefix + ".fixed")).read())
def LL(v): return "[" + ", ".join(lit(x) for x in v) + "]"
o = ["/-!", f"# The orbit matrices of the listed solutions `{name}` (generated)", "",
     "Written by `tools/srg88/census_parent/classes_data.py cls`: per solution the number of its orbit matrix, the 17",
     "positions in the order of the orbits of that matrix, and the order of the fixed vertices.", "-/", "",
     "namespace SRG88K", "", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
if with_as: o.append(f"def {name}as : List (List Int) := [" + ", ".join(LL(a) for a in fixed) + "]"); o.append("")
seen = {}; total = 0
for k in range(count):
    pc = ast.literal_eval(open(os.path.join(d, f"{prefix}_{k}.cands")).read())
    sols = json.load(open(os.path.join(d, f"{prefix}_{k}.sols.json"))); rows = []
    n = len(pc); T = []; A = []
    for i in range(n):
        ds = []
        for j in range(n):
            q, r = divmod((160 if i == j else 100) - dot(pc[i][1], pc[j][1]), 20)
            ds.append(q if r == 0 and 0 <= q <= 6 else 7)
        T.append(pack(ds))
    for a in fixed:
        ds = []
        for j in range(n):
            q, r = divmod(20 - dot(a, pc[j][1]), 4)
            ds.append(q if r == 0 and 0 <= q <= 6 else 7)
        A.append(pack(ds))
    o.append(f"def {name}pc_{k} : List (Nat × List Int) := [\n" + ",\n".join(f"  ({nm}, {LL(v)})" for nm, v in pc) + "]"); o.append("")
    o.append(f"def {name}T_{k} : List Nat := [" + ", ".join(map(str, T)) + "]"); o.append("")
    o.append(f"def {name}A_{k} : List Nat := [" + ", ".join(map(str, A)) + "]"); o.append("")
    for s in sols:
        vs = [pc[j][1] for j in s]; Q = [[0] * 20 for _ in range(20)]
        for i in range(3):
            for j in range(3): Q[i][j] = int(i != j)
            for t in range(17):
                ip = dot(fixed[i], vs[t]); assert ip in (0, 20)
                Q[i][3 + t] = 5 - ip // 4; Q[3 + t][i] = Q[i][3 + t] // 5
        for a in range(17):
            for b in range(17):
                ip = dot(vs[a], vs[b]); q, r = divmod(100 + (60 if a == b else 0) - ip, 20); assert r == 0 and 0 <= q <= 5
                Q[3 + a][3 + b] = q
        cert, lab = graph(Q); c, labc = classes[cert]
        sig = {labc[p]: lab[p] for p in range(len(lab)) if labc[p] < 20}        # index of the class -> index of Q
        Qc = MATS[c]; assert all(Q[sig[i]][sig[j]] == Qc[i][j] for i in range(20) for j in range(20))
        assert sorted(sig[i] for i in range(3)) == [0, 1, 2]
        order = [s[sig[3 + t] - 3] for t in range(17)]; pi = [sig[i] for i in range(3)]
        assert all((T[order[i]] >> (3 * order[j])) & 7 == Qc[3 + i][3 + j] for i in range(17) for j in range(i, 17))
        assert all((A[pi[i]] >> (3 * order[t])) & 7 == Qc[i][3 + t] for i in range(3) for t in range(17))
        rows.append(f"  ({c}, [" + ", ".join(map(str, order)) + "], [" + ", ".join(map(str, pi)) + "])")
        seen[c] = seen.get(c, 0) + 1; total += 1
    o.append(f"def {name}_{k} : List (Nat × List Nat × List Nat) := [\n" + ",\n".join(rows) + "]"); o.append("")
o.append("end SRG88K")
open(out, "w").write("\n".join(o) + "\n")
print(name, total, "solutions in", len(seen), "classes:", sorted(seen))
