#!/usr/bin/env python3
"""The invariant at the prime above 5: for every orbit matrix the symmetric form 3 - Q on the moving orbits modulo 5
has rank 6; the square class of its discriminant (any non-zero principal 6 x 6 minor) decides the genus of the
lattice that contains the orbit vectors: square -> unimodular (the genus of the standard lattice).

  disc5.py OM.json
"""
import sys, json, random
from collections import Counter
def elim(B):                                                # rank and determinant modulo 5
    B = [r[:] for r in B]; n = len(B); det = 1; rank = 0; row = 0
    for c in range(n):
        p = next((r for r in range(row, n) if B[r][c] % 5), None)
        if p is None: det = 0; continue
        if p != row: B[row], B[p] = B[p], B[row]; det = -det
        det = det * B[row][c] % 5; inv = pow(B[row][c], 3, 5)
        for r in range(row + 1, n):
            f = B[r][c] * inv % 5
            if f: B[r] = [(x - f * y) % 5 for x, y in zip(B[r], B[row])]
        row += 1; rank += 1
    return rank, det % 5
d = json.load(open(sys.argv[1])); f = d["f"]; out = Counter(); random.seed(5)
for idx, Q in enumerate(d["matrices"]):
    m = len(Q) - f; R = [[(3 * (a == b) - Q[f + a][f + b]) % 5 for b in range(m)] for a in range(m)]
    rank = elim(R)[0]; classes = set(); found = 0; tried = 0
    while found < 40 and tried < 100000:
        S = sorted(random.sample(range(m), rank)); tried += 1
        det = elim([[R[a][b] for b in S] for a in S])[1]
        if det: found += 1; classes.add("square" if det in (1, 4) else "non-square")
    assert found == 40 and len(classes) == 1, (idx, found, classes)
    out[(rank, classes.pop())] += 1
print({f"rank {r}, discriminant {c}": n for (r, c), n in out.items()})
