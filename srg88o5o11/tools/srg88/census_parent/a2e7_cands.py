#!/usr/bin/env python3
"""The candidates of the orbit vectors for the representatives of A_2 + E_7, as Lean files.

For each representative (m, a_0, a_1, a_2): the data of the joint bound (joint_cert.py), the candidates of
norm 40 and 30, the batches (pattern, first half, parity, prefix of the second half; a batch with more than
BIN search nodes is split by the next coordinate) grouped into bins of at most BIN search nodes, and
the Lean lemmas: one kernel evaluation per certificate depth, per coverage statement and per bin, and the
theorem `cand` (an instance of `Census.cand_complete2`).  Nothing here is trusted.

  a2e7_cands.py OUTDIR [K I]          (sage python, for sympy; all 15 representatives, or number I for m number K)
"""
import sys, os, ast, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from joint_cert import joint_cert

BIN = int(os.environ.get("BIN", "5000"))          # nodes per kernel lemma, representatives written as one file
BIN2 = int(os.environ.get("BIN2", "2500"))        # the same for representatives written in parts
ONE_FILE = int(os.environ.get("ONE_FILE", "75"))  # at most this many kernel lemmas in a file of the first kind
PART = int(os.environ.get("PART", "40"))          # kernel lemmas per part file
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def sq(a): return sum(x * x for x in a)
def lit(x):
    x = int(x); return str(x) if x >= 0 else f"({x} : Int)"
def L(v): return "[" + ", ".join(lit(x) for x in v) + "]"
STD = [[-1,-1,-1,-1,1,1,1,1]+[0]*8, [0,0,0,2,-2,0,0,0]+[0]*8, [0,0,2,-2,0,0,0,0]+[0]*8, [0,2,-2,0,0,0,0,0]+[0]*8,
       [2,-2,0,0,0,0,0,0]+[0]*8, [0,0,0,2,2,0,0,0]+[0]*8, [0]*8+[2,2,0,0,0,0,0,0]]
PATTERNS = [list(e) for e in itertools.product((0, 20), repeat=3)]
M = {1: [0]*8 + [6, -6, 4, 0, 0, 0, 0, 0], 2: [0, 0, 0, 0, 0, 4, 0, -4, 4, -4, 2, 2, 2, 2, 2, 2]}

def grab(src, name):
    t = src[src.index(f"def {name} "):]; t = t[t.index(":= [")+3:]; depth = 0
    for i, ch in enumerate(t):
        depth += ch == "["; depth -= ch == "]"
        if depth == 0: return ast.literal_eval(t[:i+1].replace(": Int", ""))

def enumP(rows, cert, par, p, rest, c):
    """the search of SRG88K.enumP below the prefix p; returns (number of nodes, lists found)"""
    nodes = [0]; out = []
    def ok(d, r2, c2):
        Mx, D = cert[d + 1]
        return all(ck * ck <= sq(r[d + 1:]) * r2 for ck, r in zip(c2, rows)) and \
            sum(c2[i] * Mx[i][j] * c2[j] for i in range(5) for j in range(5)) <= D * r2
    def rec(d, rest, c, pre):
        if d == 8:
            if rest == 0: out.append(pre)
            return
        for v in rng(rest, par):
            nodes[0] += 1
            c2 = [ck - v * r[d] for ck, r in zip(c, rows)]; r2 = rest - v * v
            if ok(d, r2, c2): rec(d + 1, r2, c2, pre + [v])
    for d, v in enumerate(p):
        nodes[0] += 1
        c = [ck - v * r[d] for ck, r in zip(c, rows)]; rest = rest - v * v
        if not ok(d, rest, c): return nodes[0], []
    rec(len(p), rest, c, list(p)); return max(nodes[0], 1), out

def rng(S, par):       # the order of SRG88K.sqRange S (S + 1) par
    out = []; x = par
    while x * x <= S:
        out += [x] if x == 0 else [x, -x]; x += 2
    return out

def batches(m, rep, cert, S, BIN):
    """per key with the empty prefix (in the order of SRG88K.keys0): the prefixes that are split, and the
    keys (pattern, first half, parity, prefix, nodes, vectors found) in the order of SRG88K.keysK"""
    rows = [[2, 2, 0, 0, 0, 0, 0, 0], m[8:]] + [a[8:] for a in rep]; splits = []; out = []
    def expand(e, A, par, p, vals, sp):
        n, ys = enumP(rows, cert, par, p, S - sq(A), vals)
        if n > BIN and len(p) < 8:
            sp.append(p)
            for x in rng(S - sq(A) - sq(p), par): expand(e, A, par, p + [x], vals, sp)
        else:
            out.append((e, A, par, p, n, [A + y for y in ys if sum(y) % 4 == 0]))
    for e in PATTERNS:
        cs = [(s, 0) for s in STD] + [(m, 80)] + list(zip(rep, e))
        for P in rng(S, 0):
            for Q in rng(S, 0):
                A = [0, 0, 0, 0, 0, P, Q, -P - Q]
                if sq(A) > S: continue
                if not all((v - dot(A, f[:8])) ** 2 <= sq(f[8:]) * (S - sq(A)) for f, v in cs): continue
                vals = [0, 80 - dot(A, m[:8])] + [ei - dot(A, a[:8]) for a, ei in zip(rep, e)]
                for par in (0, 1):
                    sp = []; expand(e, A, par, [], vals, sp); splits.append(sp)
    return splits, out

def rep_lines(K, I, rep, BIN, small_defs=False):
    m = M[K]; rows = [[2, 2, 0, 0, 0, 0, 0, 0], m[8:]] + [a[8:] for a in rep]
    cert = joint_cert(rows); name = f"Rep{K}_{I}"
    o = [f"import SRG88O5O11.CensusBatch", "", "/-!",
         f"# Candidates of the orbit vectors: representative {I} for the vector `m` number {K} (generated)", "",
         "Written by `tools/srg88/census_parent/a2e7_cands.py`.  `cand`: every orbit vector of a configuration with",
         "these fixed-vertex vectors is in `c40` or `c30`.", "-/", "",
         f"namespace SRG88O5O11.Census.{name}", "", "open SRG88K SRG88O5O11.Census", "",
         "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
    for j, a in enumerate(rep): o.append(f"def a{j} : List ℤ := {L(a)}")
    o.append("")
    o.append("def cert : List (List (List ℤ) × ℕ) := [\n" + ",\n".join(
        "  ([" + ", ".join(L(r) for r in Mx) + "], " + str(D) + ")" for Mx, D in cert) + "]")
    o.append("")
    mname = f"m{K}L"
    stats = {}
    for S, tag in ((160, "40"), (120, "30")):
        splits, bs = batches(m, rep, cert, S, BIN); cands = [u for b in bs for u in b[5]]
        assert len({tuple(u) for u in cands}) == len(cands)
        bins = [[]]; load = 0
        for b in bs:
            if bins[-1] and load + b[4] > BIN: bins.append([]); load = 0
            bins[-1].append(b); load += b[4]
        stats[tag] = (len(bs), sum(b[4] for b in bs), len(bins), len(cands), max(b[4] for b in bs))
        o.append(f"def c{tag} : List (List ℤ) := [\n" + ",\n".join("  " + L(u) for u in cands) + "]")
        o.append("")
        o.append(f"def splits{tag} : List (List (List ℤ)) := [\n" + ",\n".join(
            "  " + ", ".join("[" + ", ".join(L(q) for q in sp) + "]" for sp in splits[i:i + 12])
            for i in range(0, len(splits), 12)) + "]")
        o.append("")
        key = lambda e, A, par, q: "(" + L(e) + ", " + L(A) + ", " + str(par) + ", " + L(q) + ")"
        if small_defs:      # one definition per bin: a single literal with thousands of keys elaborates very slowly
            for j, bn in enumerate(bins):
                o.append(f"def bins{tag}_{j} : List KeyJ := [" + ", ".join(key(e, A, par, q) for e, A, par, q, _, _ in bn) + "]")
            o.append("")
            o.append(f"def bins{tag} : List (List KeyJ) := [\n" + ",\n".join(
                "  " + ", ".join(f"bins{tag}_{j}" for j in range(i, min(i + 10, len(bins)))) for i in range(0, len(bins), 10)) + "]")
        else:
            o.append(f"def bins{tag} : List (List KeyJ) := [\n" + ",\n".join(
                "  [" + ", ".join(key(e, A, par, q) for e, A, par, q, _, _ in bn) + "]" for bn in bins) + "]")
        o.append("")
        o.append(f"theorem cover{tag} : coverOK (stdC true) {mname} a0 a1 a2 {S} splits{tag} bins{tag} = true := by decide +kernel")
        o.append("")
        for j in range(len(bins)):
            o.append(f"theorem bin{tag}_{j} : (bins{tag}.getD {j} []).all (batchOK {mname} a0 a1 a2 cert {S} c{tag}) = true := by\n  decide +kernel")
        o.append("")
        o.append(f"theorem bins{tag}_ok : ∀ bin ∈ bins{tag}, bin.all (batchOK {mname} a0 a1 a2 cert {S} c{tag}) = true := by")
        o.append("  intro bin hbin")
        o.append("  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbin")
        o.append(f"  have hlen : bins{tag}.length = {len(bins)} := rfl")
        o.append(f"  have hj' : j < {len(bins)} := by rw [← hlen]; exact hj")
        o.append(f"  rw [← List.getD_eq_getElem bins{tag} [] hj]")
        o.append("  interval_cases j")
        for j in range(len(bins)): o.append(f"  · exact bin{tag}_{j}")
        o.append("")
    for d in range(1, 9):
        o.append(f"theorem cert_{d} : CertM (rowsJ {mname} a0 a1 a2) {d} (cert.getD {d} ([], 0)) := by decide +kernel")
    o.append("")
    o.append(f"theorem cert_ok : ∀ d, 1 ≤ d → d ≤ 8 → CertM (rowsJ {mname} a0 a1 a2) d (cert.getD d ([], 0)) := by")
    o.append("  intro d h1 h8")
    o.append("  interval_cases d")
    for d in range(1, 9): o.append(f"  · exact cert_{d}")
    o.append("")
    o.append("open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.AmbientShortVectors in")
    o.append("/-- **The candidates are complete.** -/")
    o.append("theorem cand {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}")
    o.append(f"    (h : IsConfig true (vec16 (fn16 {mname})) a u) (ha : ∀ i, a i = vec16 (fn16 (![a0, a1, a2] i)))")
    o.append("    (t : Fin 17) : ∃ L : List ℤ, L.length = 16 ∧ u t = vec16 (fn16 L) ∧")
    o.append("      ((e8e8Form (u t) (u t) = 40 ∧ L ∈ c40) ∨ (e8e8Form (u t) (u t) = 30 ∧ L ∈ c30)) :=")
    o.append(f"  cand_complete2 {mname} ![a0, a1, a2] rfl (fun i => by fin_cases i <;> rfl) cert cert_ok c40 c30 splits40 splits30")
    o.append("    bins40 bins30")
    o.append("    cover40 bins40_ok cover30 bins30_ok h ha t")
    o.append("")
    o.append(f"end SRG88O5O11.Census.{name}")
    return name, o, stats

def write_rep(outdir, K, I, rep):
    """one file if the representative needs at most ONE_FILE kernel lemmas; otherwise a data file `_D` (data,
    coverage, certificates), part files `_Pn` (PART kernel lemmas each, bins of BIN2 nodes) and the main file:
    the memory of the kernel checks adds up within a file"""
    name, o, stats = rep_lines(K, I, rep, BIN); os.makedirs(outdir, exist_ok=True)
    for f in os.listdir(outdir):
        if f.startswith(name + "_") and f.endswith(".lean") and (f[len(name) + 1] in "DP"): os.remove(os.path.join(outdir, f))
    if sum(v[2] for v in stats.values()) <= ONE_FILE:
        open(os.path.join(outdir, name + ".lean"), "w").write("\n".join(o) + "\n")
    else:
        name, o, stats = rep_lines(K, I, rep, BIN2, small_defs=True)
        head = lambda imports, what: imports + ["", "/-!", f"# Candidates of the orbit vectors: representative {I} for the vector `m` number {K}, {what} (generated)", "",
                                                "Written by `tools/srg88/census_parent/a2e7_cands.py`.", "-/", "",
                                                f"namespace SRG88O5O11.Census.{name}", "", "open SRG88K SRG88O5O11.Census", "",
                                                "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
        data = []; main = []; lemmas = []; mode = "data"
        for line in o:
            if line.startswith("theorem bin40_") or line.startswith("theorem bin30_"): lemmas.append(line); continue
            if line.startswith("end SRG88O5O11.Census."): continue
            if line.startswith("theorem bins40_ok") or line.startswith("theorem bins30_ok"): mode = "block"   # up to the next empty line
            if line.startswith("open IntegralLattices"): mode = "main"
            (data if mode == "data" else main).append(line)
            if mode == "block" and line == "": mode = "data"
        end = [f"end SRG88O5O11.Census.{name}"]
        open(os.path.join(outdir, name + "_D.lean"), "w").write("\n".join(data + [""] + end) + "\n")
        parts = [lemmas[i:i + PART] for i in range(0, len(lemmas), PART)]
        for n, part in enumerate(parts):
            open(os.path.join(outdir, f"{name}_P{n}.lean"), "w").write("\n".join(
                head([f"import SRG88O5O11.CensusA2E7.{name}_D"], f"kernel checks, part {n}") + part + [""] + end) + "\n")
        open(os.path.join(outdir, name + ".lean"), "w").write("\n".join(
            head([f"import SRG88O5O11.CensusA2E7.{name}_P{n}" for n in range(len(parts))], "the candidate lists are complete") + main + end) + "\n")
        stats["files"] = (len(parts),) * 5
    print(name, {k: (dict(batches=v[0], nodes=v[1], bins=v[2], candidates=v[3], largest=v[4]) if k != "files" else v[0]) for k, v in stats.items()}, flush=True)

if __name__ == "__main__":
    src = open(os.path.join(ROOT, "lean", "SRG88K", "Data", "TriplesA2E7.lean")).read()
    reps = {1: grab(src, "reps1"), 2: grab(src, "reps2")}
    todo = [(int(sys.argv[2]), int(sys.argv[3]))] if len(sys.argv) > 2 else [(K, I) for K in (1, 2) for I in range(len(reps[K]))]
    for K, I in todo: write_rep(sys.argv[1], K, I, reps[K][I])
