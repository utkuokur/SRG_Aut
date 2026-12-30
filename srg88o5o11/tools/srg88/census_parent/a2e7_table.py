#!/usr/bin/env python3
"""The representatives of the triples of fixed-vertex vectors in A_2 + E_7 and the paths to them, as a Lean
data file.  Nothing here is trusted: Lean checks the table (`SRG88K.tableOK`).

Input: the two lists printed by Lean (`SRG88K.triplesOf ... m1L`, then a line "=====", then `... m2L`), so that
the order of the triples is Lean's.  For every triple without a tied pair: a list of moves ([] = -1 on the first
factor, a root = the reflection in it), an order of the three vectors and the number of the representative,
such that the moves followed by the reordering give the representative and fix m.

  a2e7_table.py LEAVES.txt OUT.lean
"""
import sys, ast, re, itertools, collections

def dot(a, b): return sum(x * y for x, y in zip(a, b))
def e8_vectors(norm):
    out = []; s2 = 4 * norm
    def rec(pre, rest, par):
        if len(pre) == 8:
            if rest == 0 and sum(pre) % 4 == 0: out.append(tuple(pre))
            return
        x = par
        while x * x <= rest:
            for v in ((x,) if x == 0 else (x, -x)): rec(pre + [v], rest - x * x, par)
            x += 2
    rec([], s2, 0); rec([], s2, 1); return out
z8 = (0,) * 8
w2 = (24, -24, 14, 10, 8, 6, 4, 2)
posE7 = [r for r in e8_vectors(2) if r[0] + r[1] == 0 and dot(w2, r) > 0]
A2r = [(0, 0, 0, 0, 0, 2, -2, 0), (0, 0, 0, 0, 0, 0, 2, -2), (0, 0, 0, 0, 0, 2, 0, -2)]
ROOTS = [r + z8 for r in A2r] + [z8 + r for r in posE7]
def half_in_lattice(v):
    for h in (v[:8], v[8:]):
        if any(x % 2 for x in h): return False
        hh = [x // 2 for x in h]
        if len({x % 2 for x in hh}) > 1 or sum(hh) % 4: return False
    return True
def tied(t): return any(half_in_lattice(tuple(p - q for p, q in zip(t[i], t[j]))) for i, j in ((0, 1), (0, 2), (1, 2)))
def reflect(v, r):
    d = dot(v, r) // 4
    return tuple(x - d * y for x, y in zip(v, r))
def neg1(v): return tuple(-x for x in v[:8]) + tuple(v[8:])
def apply(moves, v):
    for mv in moves: v = neg1(v) if mv == () else reflect(v, mv)
    return v
def normalise(m, tri):
    tri = list(tri); fixed = [m]; path = []
    for k in range(3):
        rs = [r for r in ROOTS if all(dot(r, f) == 0 for f in fixed)]
        while True:
            r = next((r for r in rs if dot(tri[k], r) < 0), None)
            if r is None: break
            tri = [reflect(a, r) for a in tri]; path.append(r)
        fixed.append(tri[k])
    return tuple(tri), path
def lit(x):
    """an integer literal; negative ones with a type annotation (Lean elaborates bare ones very slowly)"""
    x = int(x); return str(x) if x >= 0 else f"({x} : Int)"
def L(v): return "[" + ", ".join(lit(x) for x in v) + "]"

txt = open(sys.argv[1]).read().split("=====")
ms = {"1": (0, 0, 0, 0, 0, 0, 0, 0, 6, -6, 4, 0, 0, 0, 0, 0), "2": (0, 0, 0, 0, 0, 4, 0, -4, 4, -4, 2, 2, 2, 2, 2, 2)}
out = ["/-!", "# The triples of fixed-vertex vectors in `A₂ ⊕ E₇`: representatives and paths (data)", "",
       "Written by `tools/srg88/census_parent/a2e7_table.py`; checked in `SRG88O5O11/CensusNormalA2.lean`.",
       "`leavesK`: the triples of `SRG88K.triplesOf` for the vector `m` number `K`; `repsK`: the representatives;",
       "`tableK`: for every triple the moves, the order and the number of the representative.", "-/", "",
       "namespace SRG88K", ""]
for key, part in zip(("1", "2"), txt):
    m = ms[key]
    leaves = [tuple(tuple(v) for v in t) for t in ast.literal_eval(re.search(r"\[\[\[.*\]\]\]", part, flags=re.S).group(0))]
    iota = [()] if key == "1" else [(0, 0, 0, 0, 0, 2, 0, -2) + z8, ()]
    assert apply(iota, m) == m
    idx = {t: i for i, t in enumerate(leaves)}; good = [i for i, t in enumerate(leaves) if not tied(t)]
    # edges: leaf -> leaf by (moves, order)
    edges = collections.defaultdict(list)
    for i in good:
        t = leaves[i]
        for eps in (0, 1):
            mv0 = iota if eps else []
            q = tuple(apply(mv0, v) for v in t)
            for p in itertools.permutations(range(3)):
                qp = tuple(q[k] for k in p); n, path = normalise(m, qp)
                edges[i].append((idx[n], list(mv0) + path, p))
    # classes and paths to the smallest member (breadth first, from every leaf)
    rep_of = {}; entry = {}
    for i in good:
        best = {i: ([], (0, 1, 2))}; queue = [i]
        while queue:
            x = queue.pop(0)
            for j, mv, p in edges[x]:
                if j not in best:
                    mv0, p0 = best[x]; best[j] = (mv0 + mv, tuple(p0[k] for k in p)); queue.append(j)
        r = min(best); rep_of[i] = r; entry[i] = best[r]
    reps = sorted(set(rep_of.values()))
    for i in good:                       # check
        mv, p = entry[i]; t2 = [apply(mv, v) for v in leaves[i]]
        assert apply(mv, m) == m and tuple(t2[k] for k in p) == leaves[rep_of[i]]
    print("m", key, ": triples", len(leaves), "tied", len(leaves) - len(good), "representatives", len(reps),
          "longest path", max(len(entry[i][0]) for i in good), file=sys.stderr)
    out.append("set_option maxHeartbeats 0 in")
    out.append(f"/-- The triples for the vector `m` number {key}. -/")
    out.append(f"def leaves{key} : List (List (List Int)) := [")
    out.append(",\n".join("  [" + ", ".join(L(v) for v in t) + "]" for t in leaves) + "]")
    out.append("")
    out.append("set_option maxHeartbeats 0 in")
    out.append(f"/-- The representatives for the vector `m` number {key}. -/")
    out.append(f"def reps{key} : List (List (List Int)) := [")
    out.append(",\n".join("  [" + ", ".join(L(v) for v in leaves[r]) + "]" for r in reps) + "]")
    out.append("")
    out.append("set_option maxHeartbeats 0 in")
    out.append(f"/-- The paths for the vector `m` number {key}. -/")
    out.append(f"def table{key} : List (List (List Int) × List Nat × Nat) := [")
    rows = []
    for i in range(len(leaves)):
        if i in entry:
            mv, p = entry[i]; rows.append("  ([" + ", ".join(L(x) for x in mv) + "], " + L(p) + ", " + str(reps.index(rep_of[i])) + ")")
        else: rows.append("  ([], [0, 1, 2], 0)")
    out.append(",\n".join(rows) + "]")
    out.append("")
out.append("end SRG88K")
open(sys.argv[2], "w").write("\n".join(out) + "\n")
