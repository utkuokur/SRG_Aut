#!/usr/bin/env python3
"""Data for the structural Leech step: in psi-coordinates of the canonical model.
(1) E-case: roots rho = omega_0 + (block-0/3 lattice part) of norm 2 with every residue of x_0 + 2 x_3 mod 5.
(2) A-case: rho with psi_{a,j} = alpha_a/5 + n_{a,j} (alpha = (1,1,2,1,3,3)), B(rho, omega_i) in Z, B(rho,rho) = 4.
B(g, g') = (1/5) sum_a psi_a^T adj psi'_a;  omega_i: psi = z_{i,a} e_0 in block a."""
import itertools
from fractions import Fraction as F
adj = [[4, 3, 2, 1], [3, 6, 4, 2], [2, 4, 6, 3], [1, 2, 3, 4]]
C = [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
def nb(p, q): return F(sum(p[i] * adj[i][j] * q[j] for i in range(4) for j in range(4)), 5)
def cvec(c): return [sum(c[i] * C[i][j] for i in range(4)) for j in range(4)]   # psi of sum c_j zeta^j r
# (1) E: blocks 0 and 3, omega_0 psi = (1,0,0,0 | 2,0,0,0)
e0 = [1, 0, 0, 0]; e0b = [2, 0, 0, 0]
found = {}
R = range(-2, 3)
for c0 in itertools.product(R, repeat=4):
    p0 = [a + b for a, b in zip(e0, cvec(c0))]; n0 = nb(p0, p0)
    if n0 > 2: continue
    for c3 in itertools.product(R, repeat=4):
        p3 = [a + b for a, b in zip(e0b, cvec(c3))]
        if n0 + nb(p3, p3) == 2:
            t = (sum(c0) + 2 * sum(c3)) % 5
            if t not in found: found[t] = (c0, c3)
print("E glue roots by residue:", {t: found[t] for t in sorted(found)})
# (2) A: alpha_rep
alpha = [1, 1, 2, 1, 3, 3]
Z = [[1, 0, 0, 2, 3, 1], [0, 1, 0, 2, 1, 3], [0, 0, 1, 1, 2, 2]]
blocks = []
for a in range(6):
    opts = []
    for n in itertools.product(range(-2, 3), repeat=4):
        p = [F(alpha[a], 5) + x for x in n]
        nn = nb(p, p)
        if nn <= 4:
            adj0 = sum(adj[0][j] * p[j] for j in range(4))          # (adj psi)_0
            opts.append((nn, adj0, n))
    blocks.append(opts)
print("options per block", [len(o) for o in blocks], "min norms", [min(o[0] for o in b) for b in blocks])
best = None
def search(a, tot, adjs, chosen):
    global best
    if best: return
    if a == 6:
        if tot == 4 and all((sum(Z[i][b] * adjs[b] for b in range(6)) / 5).denominator == 1 for i in range(3)):
            best = list(chosen)
        return
    for nn, adj0, n in blocks[a]:
        if tot + nn <= 4:
            chosen.append(n); adjs.append(adj0)
            search(a + 1, tot + nn, adjs, chosen)
            chosen.pop(); adjs.pop()
search(0, F(0), [], [])
print("rho_rep n:", best)
if best:
    psi = [F(alpha[a], 5) + best[a][j] for a in range(6) for j in range(4)]
    print("psi*5:", [int(5 * x) for x in psi])
