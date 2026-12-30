#!/usr/bin/env python3
"""Test vectors for the frame identity in the lattice <6> + E_8, as a Lean data file.

16 doubled coordinates of E_8 x E_8.  The list: the 120 positive roots of the second factor, (v_6, 0), and
(v_6, r) for the eight simple roots r — 129 lattice vectors orthogonal to the seven standard roots whose
squares b b^T span all quadratic forms of the 9-dimensional space (checked here by a rank computation; this is
only needed for the strength of the instance, not for its soundness).  Lean checks `SRG88K.testOK` for each.

  tests_data.py OUT.lean
"""
import sys, itertools
import numpy as np

roots = []
for i in range(8):
    for j in range(i + 1, 8):
        for si, sj in ((2, 2), (2, -2)):
            r = [0] * 8; r[i] = si; r[j] = sj; roots.append(r)       # first nonzero entry positive
for signs in itertools.product((1, -1), repeat=8):
    if signs[0] == 1 and sum(1 for s in signs if s == -1) % 2 == 0: roots.append(list(signs))
assert len(roots) == 120 and all(sum(x * x for x in r) == 8 for r in roots)
v6 = [0, 0, 0, 0, 0, 2, 2, -4]; z = [0] * 8
simple = [[2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [0, 0, 0, 2, -2, 0, 0, 0],
          [0, 0, 0, 0, 2, -2, 0, 0], [0, 0, 0, 0, 0, 2, -2, 0], [0, 0, 0, 0, 0, 2, 2, 0], [-1, -1, -1, -1, -1, 1, 1, 1]]
simple[7] = [1, 1, 1, 1, 1, 1, 1, 1]          # any eighth root completing a basis of Q^8
tests = [z + r for r in roots] + [v6 + z] + [v6 + r for r in simple]
# rank of the quadratic forms on the 9-dimensional space with coordinates (k, y)
def coords(b): return [b[5] // 2] + [x / 2 for x in b[8:]]
Q = np.array([[c[i] * c[j] for i in range(9) for j in range(i, 9)] for c in map(coords, tests)], dtype=float)
rank = np.linalg.matrix_rank(Q); print("tests", len(tests), "rank of the quadratic forms", rank, "of 45", file=sys.stderr)
assert rank == 45
def L(v): return "[" + ", ".join(str(int(x)) for x in v) + "]"
out = ["/-!", "# Test vectors for the frame identity in `⟨6⟩ ⊕ E₈` (data)", "",
       "Written by `tools/srg88/census_parent/tests_data.py`: the 120 positive roots of the second factor,",
       "`(v₆, 0)` and `(v₆, r)` for eight roots `r`.  Checked by `SRG88K.testOK` in",
       "`SRG88O5O11/CensusPieceI.lean`.", "-/", "", "namespace SRG88K", "",
       "/-- Test vectors for the lattice `⟨6⟩ ⊕ E₈`. -/", "def testsE8 : List (List Int) := ["]
out.append(",\n".join("  " + L(t) for t in tests) + "]")
out += ["", "end SRG88K"]
open(sys.argv[1], "w").write("\n".join(out) + "\n")
