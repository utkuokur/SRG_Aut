#!/usr/bin/env python3
"""The frame of LeechTypeA: integer q_i with q_i M = 8 e_i (M = leechGeneratorMatrixInt, rows), and the check
q_i = q_0 mod 2 (so (q_i +- q_j)/2 is integral: f_i +- f_j in the lattice).  Prints Lean list literals."""
import json, os
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
M = json.load(open(os.path.join(HERE, "..", "std", "leech_M.json")))
n = 24
# solve q M = 8 e_i over Q by Gauss-Jordan on M^T
A = [[Fraction(M[k][m]) for k in range(n)] for m in range(n)]       # A q^T = 8 e_i  (A = M^T)
def solve(rhs):
    aug = [row[:] + [Fraction(r)] for row, r in zip(A, rhs)]
    for c in range(n):
        p = next(r for r in range(c, n) if aug[r][c] != 0); aug[c], aug[p] = aug[p], aug[c]
        pv = aug[c][c]; aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]; aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    return [aug[r][n] for r in range(n)]
Q = []
for i in range(n):
    q = solve([8 if m == i else 0 for m in range(n)])
    assert all(x.denominator == 1 for x in q); Q.append([int(x) for x in q])
for i in range(n):
    assert all(sum(Q[i][k] * M[k][m] for k in range(n)) == (8 if m == i else 0) for m in range(n))
    assert all((Q[i][k] - Q[0][k]) % 2 == 0 for k in range(n))
print("max |q|", max(abs(x) for q in Q for x in q))
print("[" + ",\n  ".join("[" + ", ".join(map(str, q)) + "]" for q in Q) + "]")
