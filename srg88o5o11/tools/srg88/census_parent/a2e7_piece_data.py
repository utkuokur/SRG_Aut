#!/usr/bin/env python3
"""Hyperbolic pairs for the 15 representatives of A_2 + E_7 and the test vectors of that lattice, as a Lean data
file.  Nothing here is trusted: Lean checks `SRG88K.hypOK` and `SRG88K.testOK`.

Test vectors: the 3 + 63 positive roots of A_2 and E_7 and 14 sums of a root of A_2 and a root of E_7, so that
the squares b b^T span the 45 quadratic forms of the 9-dimensional space (rank checked here).

  a2e7_piece_data.py OUT.lean
"""
import sys, os, itertools
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hyp_data import hyperbolic
from a2e7_cands import grab, M, ROOT, lit, L

def dot(a, b): return sum(x * y for x, y in zip(a, b))
def e8_roots():
    out = []
    for p in range(8):
        for q in range(p + 1, 8):
            for s in (2, -2):
                r = [0] * 8; r[p] = 2; r[q] = s; out.append(tuple(r)); out.append(tuple(-x for x in r))
    for signs in itertools.product((1, -1), repeat=8):
        if sum(1 for s in signs if s == -1) % 2 == 0: out.append(signs)
    return out
w2 = (24, -24, 14, 10, 8, 6, 4, 2); z8 = (0,) * 8
posE7 = [r for r in e8_roots() if r[0] + r[1] == 0 and dot(w2, r) > 0]; assert len(posE7) == 63
A2 = [(0, 0, 0, 0, 0, 2, -2, 0), (0, 0, 0, 0, 0, 0, 2, -2), (0, 0, 0, 0, 0, 2, 0, -2)]
tests = [r + z8 for r in A2] + [z8 + r for r in posE7]
# a basis of the rational space: A_2 coordinates (p, q), E_7 coordinates (y_1, ..., y_7)   (y_0 = -y_1)
def coords(b): return [b[5], b[6]] + list(b[9:])
def rank(vs): return np.linalg.matrix_rank(np.array([[c[i] * c[j] for i in range(9) for j in range(i, 9)] for c in map(coords, vs)], dtype=float))
for ra in A2[:2]:
    for re in posE7:
        if rank(tests + [ra + re]) > rank(tests): tests.append(ra + re)
print("test vectors", len(tests), "rank", rank(tests), file=sys.stderr); assert rank(tests) == 45
src = open(os.path.join(ROOT, "lean", "SRG88K", "Data", "TriplesA2E7.lean")).read()
out = ["/-!", "# Hyperbolic pairs and test vectors for `A₂ ⊕ E₇` (data)", "",
       "Written by `tools/srg88/census_parent/a2e7_piece_data.py`.  `hypAK`: for each representative of `repsK` the",
       "lists `e1, e2, f1, f2`; `testsA2E7`: the test vectors of the frame identity.", "-/", "", "namespace SRG88K", ""]
for K in (1, 2):
    reps = grab(src, f"reps{K}"); rows = []
    for rep in reps:
        p, e1, e2, f1, f2 = hyperbolic(True, M[K], rep)
        rows.append("  [" + ", ".join(L(v) for v in (e1, e2, f1, f2)) + "]")
    out.append(f"/-- The hyperbolic pairs `[e1, e2, f1, f2]` for the representatives of the vector `m` number {K}. -/")
    out.append(f"def hypA{K} : List (List (List Int)) := [\n" + ",\n".join(rows) + "]")
    out.append("")
out.append("/-- The test vectors of the lattice `A₂ ⊕ E₇`. -/")
out.append("def testsA2E7 : List (List Int) := [\n" + ",\n".join("  " + L(t) for t in tests) + "]")
out += ["", "end SRG88K"]
open(sys.argv[1], "w").write("\n".join(out) + "\n")
