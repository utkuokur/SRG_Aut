#!/usr/bin/env python3
"""Positive control for the lattice search: srg(81, 30, 9, 12) with an automorphism of order 5.

The graph has the same eigenvalues 3 and -6 as srg(88, 27, 6, 9).  Vertices: vectors of F_3^6 with coordinate sum 0
modulo the all-ones vector; adjacent if the difference is e_i - e_j.  The automorphism is the 5-cycle of the first
five coordinates: one fixed vertex, 16 moving orbits, and the eigenvalue -6 has multiplicity 6 for every non-trivial
character.  So the 16 orbit vectors form a frame in a Hermitian space of dimension 6 over Q(zeta_5), exactly as in
the open case of order 5.  Writes the orbit matrix in the format of the census (fixed vertex first) with the blocks
(OUT.json), and the blocks as text for control_lattice.jl (OUT.blocks.txt: the number of moving orbits, then "s t d ...").

  control81.py OUT.json
"""
import sys, json, itertools, numpy as np
vecs = [x for x in itertools.product(range(3), repeat=5) if sum(x) % 3 == 0]          # coset representatives, x_6 = 0
idx = {x: i for i, x in enumerate(vecs)}
def canon(y): return tuple((c - y[5]) % 3 for c in y[:5])
conn = set()
for i in range(6):
    for j in range(6):
        if i != j:
            y = [0] * 6; y[i] = 1; y[j] = 2; conn.add(canon(y))
assert len(conn) == 30
n = len(vecs); A = np.zeros((n, n), dtype=np.int64)
for x in vecs:
    for y in vecs:
        if tuple((a - b) % 3 for a, b in zip(x, y)) in conn: A[idx[x], idx[y]] = 1
J = np.ones((n, n), dtype=np.int64); I = np.eye(n, dtype=np.int64)
assert (A == A.T).all() and (A @ A == 18 * I - 3 * A + 12 * J).all(), "not srg(81, 30, 9, 12)"
def g(x): return (x[4],) + x[:4]
for x in vecs:
    for y in vecs: assert A[idx[x], idx[y]] == A[idx[g(x)], idx[g(y)]]
seen = set(); reps = []
for x in vecs:
    if x in seen or g(x) == x: continue
    reps.append(x); o = x
    for _ in range(5): seen.add(o); o = g(o)
fixed = [x for x in vecs if g(x) == x]
def gp(x, d):
    for _ in range(d): x = g(x)
    return x
m = len(reps)
D = [[[d for d in range(5) if A[idx[reps[s]], idx[gp(reps[t], d)]]] for t in range(m)] for s in range(m)]
f = len(fixed)
Q = [[0] * (f + m) for _ in range(f + m)]
for a in range(f):
    for b in range(f): Q[a][b] = int(A[idx[fixed[a]], idx[fixed[b]]])
    for t in range(m):
        Q[a][f + t] = 5 * int(A[idx[fixed[a]], idx[reps[t]]]); Q[f + t][a] = int(A[idx[fixed[a]], idx[reps[t]]])
for s in range(m):
    for t in range(m): Q[f + s][f + t] = len(D[s][t])
z = np.exp(2j * np.pi / 5)
M = np.array([[3 * (s == t) - sum(z ** d for d in D[s][t]) for t in range(m)] for s in range(m)])
assert np.abs(M @ M - 9 * M).max() < 1e-9 and np.linalg.matrix_rank(M, tol=1e-6) == 6
# the discriminant modulo the prime above 5: the form 3 - Q on the moving orbits modulo 5 has rank 6; the square class
# of its non-zero principal 6 x 6 minors
R = [[(3 * (s == t) - len(D[s][t])) % 5 for t in range(m)] for s in range(m)]
def det5(B):
    B = [r[:] for r in B]; k = len(B); det = 1
    for c in range(k):
        p = next((r for r in range(c, k) if B[r][c] % 5), None)
        if p is None: return 0
        if p != c: B[c], B[p] = B[p], B[c]; det = -det
        det = det * B[c][c] % 5; inv = pow(B[c][c], 3, 5)
        for r in range(c + 1, k):
            fct = B[r][c] * inv % 5
            for cc in range(c, k): B[r][cc] = (B[r][cc] - fct * B[c][cc]) % 5
    return det % 5
import random
random.seed(1); classes = set(); tried = 0
while len(classes) < 2 and tried < 4000:
    S = sorted(random.sample(range(m), 6)); tried += 1
    dd = det5([[R[a][b] for b in S] for a in S])
    if dd: classes.add("square" if dd in (1, 4) else "non-square")
big = max(k for k in range(1, 9) if any(det5([[R[a][b] for b in S] for a in S]) for S in itertools.combinations(range(m), k)))
print(dict(vertices=n, fixed=f, moving_orbits=m, diagonal=sorted(len(D[t][t]) for t in range(m)),
           rank_mod5=big, discriminant_mod5=sorted(classes)))
json.dump(dict(p=5, f=f, matrices=[Q], blocks=D), open(sys.argv[1], "w"))
with open(sys.argv[1].removesuffix(".json") + ".blocks.txt", "w") as fh:
    fh.write(f"{m}\n")
    for s in range(m):
        for t in range(m): fh.write(" ".join(map(str, [s, t] + D[s][t])) + "\n")
