#!/usr/bin/env python3
"""Check the constraints of census_lattice.py on the true configuration of orbit matrix INDEX.  Sage.
  check_true.py INDEX [OM.json]"""
import sys, json
import numpy as np
from sage.all import ZZ, QQ, matrix, vector
import os
d = json.load(open(sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lattice5/data/om_p5_f3.json"))); f = d["f"]; idx = int(sys.argv[1]); Q0 = d["matrices"][idx]
M = len(Q0); n = [1] * f + [5] * (M - f)
G = matrix(ZZ, M, M, lambda i, j: n[i] * (3 * (i == j) - Q0[i][j]) + n[i] * n[j])
K = G.right_kernel().basis_matrix(); S, U, V = K.smith_form()
B = matrix(ZZ, V.inverse().rows()[K.nrows():]); Gr = B * G * B.transpose(); T = Gr.LLL_gram(); Gred = T.transpose() * Gr * T
dual = (G * B.transpose() * T)                       # row i: dual coordinates of the orbit sum U_i in the reduced basis
Gi = Gred.inverse(); E = 120; Gd = E * Gi
nrm = lambda v: v * Gi * v
s = sum(dual.rows()); w = s / 64
print("norm of w:", nrm(w), " dual coords integral:", all(x in ZZ for x in w), " 8w in Phi:", all(x in ZZ for x in 8 * w * Gi))
a = [dual.row(i) for i in range(f)]; y = [dual.row(i) / 5 for i in range(f, M)]
print("a: norms", [nrm(v) for v in a], "in Phi:", [all(x in ZZ for x in v * Gi) for v in a], "<w,a>:", [w * Gi * v for v in a])
print("y: norms", sorted(set(nrm(v) for v in y)), "dual coords integral:", all(x in ZZ for v in y for x in v), "5y in Phi:", all(x in ZZ for v in y for x in 5 * v * Gi), "<w,y>:", set(w * Gi * v for v in y))
ips = sorted(set(120 * (y[i] * Gi * y[j]) for i in range(len(y)) for j in range(len(y)) if i != j)); print("120<y,y'>:", ips)
print("<a,y>:", sorted(set(a[i] * Gi * y[j] for i in range(f) for j in range(len(y)))), " adjacent orbits per fixed vertex:", [sum(1 for v in y if a[i] * Gi * v == 0) for i in range(f)])
print("sum condition:", sum(a) + 5 * sum(y) == 64 * w)
P = [[5 * (y[i] * Gi * y[j]) for j in range(len(y))] for i in range(len(y))]
for i in range(len(y)):
    cyc = nrm(y[i]) == QQ(6) / 5; cn = sum(1 for k in range(f) if a[k] * Gi * y[i] == 1)
    lin = sum(P[i][j] for j in range(len(y)) if j != i); quad = sum(P[i][j] ** 2 for j in range(len(y)) if j != i)
    if i < 3 or lin != (54 if cyc else 56) - cn or quad != (190 if cyc else 208) - 5 * cn:
        print("  orbit", i, "cycle" if cyc else "coclique", "non-adjacent fixed:", cn, "sum (5-Q):", lin, "expected", (54 if cyc else 56) - cn, " sum squares:", quad, "expected", (190 if cyc else 208) - 5 * cn)
cw = w * Gi; R = 9 * Gi + 40 * matrix(QQ, 9, 9, lambda i, j: cw[i] * cw[j]) - sum(matrix(QQ, 9, 9, lambda i, j: (v * Gi)[i] * (v * Gi)[j]) for v in a) - 5 * sum(matrix(QQ, 9, 9, lambda i, j: (v * Gi)[i] * (v * Gi)[j]) for v in y)
print("frame residual zero:", R == 0)
