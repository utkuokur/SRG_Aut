#!/usr/bin/env python3
"""Certificates that the transported lattice is a class lattice.

For each of the 17 representatives (iso17.json, written by isometries17.py: model, orbit o, class, basis H of
Lambda_rep in N-coordinates, U):
  Mt  (24 x 3, integers 0..4)  = PT J6 R^T mod 5, R the representative's rows (LagrData order, new coordinates)
  Y5 = 5 H^-1 (integral), X (3 x 24) and W with  Y5 = Mt X + 5 W     => c Mt = 0 mod 5 implies c = lambda H
  Uinv U = 1, K = U H,  K G K^T = G_class,  Z_class K = K Z          => class coordinates d = lambda Uinv, c = d K
Writes runs/iso17/repcert.json (a list in iso17 order).

  rep_coords.py
"""
import json
import numpy as np
from fractions import Fraction
p = 5
I17 = json.load(open("runs/iso17/iso17.json"))
def inv(A):
    A = [[Fraction(int(x)) for x in r] for r in A]; k = len(A); Mx = [A[i] + [Fraction(int(i == j)) for j in range(k)] for i in range(k)]
    for c in range(k):
        q = next(i for i in range(c, k) if Mx[i][c] != 0); Mx[c], Mx[q] = Mx[q], Mx[c]
        iv = 1 / Mx[c][c]; Mx[c] = [x * iv for x in Mx[c]]
        for i in range(k):
            if i != c and Mx[i][c] != 0: f = Mx[i][c]; Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[c])]
    return [r[k:] for r in Mx]
def integral(A):
    assert all(x.denominator == 1 for r in A for x in r); return np.array([[int(x) for x in r] for r in A], dtype=object)
def solve5(A, b):                       # x with A x = b mod 5 (A: 24 x 3), one solution
    import itertools
    for x in itertools.product(range(p), repeat=A.shape[1]):
        if ((A @ np.array(x, dtype=object) - b) % p == 0).all(): return list(x)
    raise ValueError("no solution")
J6 = np.zeros((6, 6), dtype=object); J6[0:3, 3:6] = np.eye(3, dtype=np.int64); J6[3:6, 0:3] = -np.eye(3, dtype=np.int64)
out = []
for e in I17:
    m, o, k = e["model"], e["orbit"], e["cls"]
    D = json.load(open(f"runs/lagr_cert/coords_{m}.json")); CC = json.load(open(f"runs/lagr_cert/{m}.json"))
    Cl = json.load(open(f"runs/oscar5/cls/class_{k}.json"))
    PT = np.array(D["PT"], dtype=object); G = np.array(D["G"], dtype=object); Z = np.array(D["Z"], dtype=object)
    R = np.array(CC["reps"][o], dtype=object) % p                       # 3 x 6
    Mt = (PT @ J6 @ R.T) % p                                             # 24 x 3
    H = np.array(e["basis"], dtype=object); U = np.array(e["U"], dtype=object); Ui = np.array(e["Uinv"], dtype=object)
    assert ((H @ Mt) % p == 0).all()
    Y5 = integral([[5 * x for x in r] for r in inv(H)]); assert (Y5 @ H == 5 * np.eye(24, dtype=np.int64)).all()
    X = np.array([solve5(Mt, Y5[:, j] % p) for j in range(24)], dtype=object).T   # 3 x 24
    Wd = Y5 - Mt @ X; assert (Wd % p == 0).all(); W = Wd // p
    assert (Ui @ U == np.eye(24, dtype=np.int64)).all()
    K = U @ H; Gc = np.array(Cl["G"], dtype=object); Zc = np.array(Cl["Z"], dtype=object)
    assert (K @ G @ K.T == Gc).all(), "Gram"
    assert (Zc @ K == K @ Z).all(), "zeta"
    L = lambda A: [[int(x) for x in r] for r in A]
    out.append(dict(model=m, orbit=o, cls=k, Mt=L(Mt), H=L(H), Y5=L(Y5), X=L(X), W=L(W), U=L(U), Uinv=L(Ui), K=L(K)))
    print(m, o, "-> class", k, "ok")
json.dump(out, open("runs/iso17/repcert.json", "w"))
