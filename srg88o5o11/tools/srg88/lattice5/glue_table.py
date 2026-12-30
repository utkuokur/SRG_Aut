#!/usr/bin/env python3
"""Witness table for SRG88O5O11/GlueCode.lean.

The 3x3 matrices A over F_5 with A A^T = -1 (rows A_i . A_j = -delta_ij) are 240.  For each, find a
block-preserving signed permutation with  A i k = e1 i * e2 k * M (p1 i) (p2 k),  M = AX (the [6,3,4] code,
192 matrices) or AE = 2 I (48 matrices).  Writes the Lean list `wtab` (key of A, witness) between the
markers `-- BEGIN wtab` and `-- END wtab` of the Lean file.
  python3 glue_table.py lean/SRG88O5O11/GlueCode.lean"""
import itertools, sys
def d3(u, v): return sum(a * b for a, b in zip(u, v)) % 5
V = list(itertools.product(range(5), repeat=3))
As = [(a0, a1, a2) for a0 in V if d3(a0, a0) == 4 for a1 in V if d3(a1, a1) == 4 and d3(a0, a1) == 0
      for a2 in V if d3(a2, a2) == 4 and d3(a0, a2) == 0 and d3(a1, a2) == 0]
assert len(As) == 240
MX = {'A': ((2, 3, 1), (2, 1, 3), (1, 2, 2)), 'E': ((2, 0, 0), (0, 2, 0), (0, 0, 2))}
perms = list(itertools.permutations(range(3))); signs = list(itertools.product([1, 4], repeat=3))
def key(A): return sum(A[i][j] * 5 ** (3 * i + j) for i in range(3) for j in range(3))
tab = []
for A in As:
    found = next(((X, p1, p2, e1, e2) for X in 'AE' for p1 in perms for p2 in perms for e1 in signs
                  for e2 in signs if all(A[i][k] == (e1[i] * e2[k] * MX[X][p1[i]][p2[k]]) % 5
                                         for i in range(3) for k in range(3))), None)
    assert found, A
    tab.append((key(A), found))
tab.sort()
assert len({k for k, _ in tab}) == 240
L = lambda t: "[" + ", ".join(map(str, t)) + "]"
lines = [f"  ({k}, ⟨{'true' if X == 'A' else 'false'}, {L(p1)}, {L(p2)}, {L(e1)}, {L(e2)}⟩)"
         for k, (X, p1, p2, e1, e2) in tab]
block = "-- BEGIN wtab\ndef wtab : List (ℕ × Wit) := [\n" + ",\n".join(lines) + "]\n-- END wtab"
path = sys.argv[1]; s = open(path).read()
i, j = s.index("-- BEGIN wtab"), s.index("-- END wtab") + len("-- END wtab")
open(path, "w").write(s[:i] + block + s[j:])
print("wrote", len(tab), "entries;", sum(1 for _, f in tab if f[0] == 'A'), "of type A")
