#!/usr/bin/env python3
"""Coordinates of a model N for the Lean link structure theorem -> Lagrangian -> class.

Checks exactly, and writes for Lean, the integer data of one model in the Z-basis b_i of niemeier_models.py
(row convention, x = sum c_i b_i):
  Bpsi   rows: scale * psi(b_i)                 (psi as in BlockGlue; scale 1 for N_A, N_E, 5 for N_L)
  G, H   Gram matrix B(b_i, b_j) and its inverse (both integral, H G = 1)
         and ADJ Bpsi^T H Bpsi = 5 scale^2 I, so that g = sum_i (sum_j H_ij B(g, b_j)) b_i for every g
  Z      zeta: psi(zeta b_i) = sum_j Z_ij psi(b_j)
  letters  generators of Aut(N, zeta) and their inverses (the order of lagr_cert.py): g G g^T = G, g Z = Z g
  PT     F(x) = c(x) PT mod 5 (P Ti of lagr_cert.py): kernel (1 - zeta)N, letters act by the matrices of the
         certificate (g PT = PT act mod 5), lifts Ls with Ls PT = I mod 5
  Y      5 (1 - zeta)^-1 = Y (integral, Y (I - Z) = 5 I); Y G = PT J PT^T mod 5 (sign recorded)

  model_coords.py MODEL.json LAG.json CERT.json OUT.json
"""
import sys, json
import numpy as np
from fractions import Fraction
M = json.load(open(sys.argv[1])); LG = json.load(open(sys.argv[2])); C = json.load(open(sys.argv[3]))
n = 24; p = 5
G = np.array(M["G"], dtype=object); Z = np.array(M["Z"], dtype=object); I = np.eye(n, dtype=np.int64).astype(object)
Bpsi = np.array(M["basis_psi"], dtype=object).T; s = M["psi_scale"]            # rows = scale * psi(b_i)
adj = np.array([[4, 3, 2, 1], [3, 6, 4, 2], [2, 4, 6, 3], [1, 2, 3, 4]], dtype=object)
ADJ = np.kron(np.eye(6, dtype=np.int64), adj).astype(object)
def inv(A):                                                                       # exact inverse over Q
    A = [[Fraction(int(x)) for x in r] for r in A]; k = len(A); Mx = [A[i] + [Fraction(int(i == j)) for j in range(k)] for i in range(k)]
    for c in range(k):
        q = next(i for i in range(c, k) if Mx[i][c] != 0); Mx[c], Mx[q] = Mx[q], Mx[c]
        iv = 1 / Mx[c][c]; Mx[c] = [x * iv for x in Mx[c]]
        for i in range(k):
            if i != c and Mx[i][c] != 0: f = Mx[i][c]; Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[c])]
    return np.array([r[k:] for r in Mx], dtype=object)
def integral(A):
    assert all(x.denominator == 1 for x in A.flatten()); return np.array([[int(x) for x in r] for r in A], dtype=object)
# Gram from psi: 5 B = psi ADJ psi'^T
assert ((Bpsi @ ADJ @ Bpsi.T) == 5 * s * s * G).all()
H = integral(inv(G)); assert (H @ G == I).all() and (G @ H == I).all()
assert (ADJ @ Bpsi.T @ H @ Bpsi == 5 * s * s * I).all()
# zeta on psi (row convention): (zeta psi)_{a,0} = -sum_j psi_{a,j}, (zeta psi)_{a,j} = psi_{a,j-1}
ZPr = np.zeros((n, n), dtype=np.int64).astype(object)
for a in range(6):
    for j in range(4): ZPr[4 * a + j, 4 * a] = -1
    for j in range(1, 4): ZPr[4 * a + j - 1, 4 * a + j] = 1
assert (Bpsi @ ZPr == Z @ Bpsi).all()
gens = [np.array(g, dtype=object) for g in M["gens"]]
ginv = [integral(inv(g)) for g in gens]; letters = gens + ginv
for g in letters: assert (g @ G @ g.T == G).all() and (g @ Z == Z @ g).all()
# F
T = np.array(C["T"], dtype=object); act = [np.array(a, dtype=object) for a in C["act"]]
P = np.array(LG["P"], dtype=object)
# inverse of T mod 5
def inv5(A):
    A = [[int(x) % p for x in r] for r in A]; k = len(A); Mx = [A[i] + [int(i == j) for j in range(k)] for i in range(k)]
    for c in range(k):
        q = next(i for i in range(c, k) if Mx[i][c] % p); Mx[c], Mx[q] = Mx[q], Mx[c]
        iv = pow(Mx[c][c], p - 2, p); Mx[c] = [x * iv % p for x in Mx[c]]
        for i in range(k):
            if i != c and Mx[i][c] % p: f = Mx[i][c]; Mx[i] = [(x - f * y) % p for x, y in zip(Mx[i], Mx[c])]
    return np.array([r[k:] for r in Mx], dtype=object)
Ti = inv5(T); PT = (P @ Ti) % p
assert len(letters) == len(act)
for g, a in zip(letters, act): assert ((g @ PT - PT @ a) % p == 0).all()
assert (((I - Z) @ PT) % p == 0).all()                                            # (1 - zeta)N in the kernel
Ls = (T @ np.array(LG["lifts"], dtype=object)) % p                                 # lifts of the new unit vectors
Ls = np.array([[int(x) for x in r] for r in Ls], dtype=object)
assert ((Ls @ PT - np.eye(6, dtype=np.int64)) % p == 0).all()
Y = integral(5 * inv(I - Z)); assert (Y @ (I - Z) == 5 * I).all() and ((I - Z) @ Y == 5 * I).all()
J = np.zeros((6, 6), dtype=np.int64).astype(object); J[0:3, 3:6] = np.eye(3, dtype=np.int64); J[3:6, 0:3] = -np.eye(3, dtype=np.int64)
lhs = (Y @ G) % p; rhs = (PT @ J @ PT.T) % p
sign = 1 if ((lhs - rhs) % p == 0).all() else (-1 if ((lhs + rhs) % p == 0).all() else 0)
assert sign != 0, "beta does not match J"
L = lambda A: [[int(x) for x in r] for r in A]
json.dump(dict(model=M["model"], scale=s, Bpsi=L(Bpsi), G=L(G), H=L(H), Z=L(Z), letters=[L(g) for g in letters],
               PT=L(PT), Ls=L(Ls), Y=L(Y), sign=sign), open(sys.argv[4], "w"))
print(M["model"], "ok: letters", len(letters), "sign", sign, "max |H|", max(abs(int(x)) for x in H.flatten()),
      "max |Y|", max(abs(int(x)) for x in Y.flatten()))
