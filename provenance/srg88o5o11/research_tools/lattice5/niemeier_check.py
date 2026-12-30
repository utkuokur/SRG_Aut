#!/usr/bin/env python3
"""The 7 unimodular Hermitian Z[zeta_5]-lattices of rank 6 through the even unimodular lattices of rank 24.

For a unimodular Hermitian lattice L the trace lattice (form b) is even of determinant 5^6, its dual is
(1 - zeta)^-1 L, and the discriminant group L#/L = F_5^6 carries a quadratic form with 312 maximal totally singular
subspaces U.  Each gives an even unimodular lattice N = L + U of rank 24, stable under zeta: a Niemeier lattice with
a fixed-point-free automorphism of order 5.  Conversely N contains 19656 such L (Lagrangians of a symplectic space
F_5^6).  Counting pairs L < N in two ways:

    sum over classes L of  #{N of type T over L} / |Aut L|   =   19656 * sum over classes (N, sigma) of type T of 1 / |C(sigma)|

This script lists, for every class, the number of roots of each of the 312 lattices N (0: Leech lattice, 120: root
system A_4^6, 720: E_8^3) and prints the right-hand sums.  Needs PARI (cypari2), e.g. the Python of SageMath.

  niemeier_check.py DATA_DIR
"""
import sys, json, itertools
from fractions import Fraction
import numpy as np
from cypari2 import Pari
pari = Pari(); pari.allocatemem(2 * 10**9)
def rref5(M):
    M = [list(map(int, r)) for r in M]; piv = []; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] % 5), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = pow(M[r][c], 3, 5); M[r] = [x * inv % 5 for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % 5: f = M[i][c]; M[i] = [(x - f * y) % 5 for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    return M[:r], piv
def inv5(M):                                                 # inverse of a square matrix modulo 5
    n = len(M); A = [list(map(int, r)) + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] % 5); A[c], A[p] = A[p], A[c]
        inv = pow(A[c][c], 3, 5); A[c] = [x * inv % 5 for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] % 5: f = A[i][c]; A[i] = [(x - f * y) % 5 for x, y in zip(A[i], A[c])]
    return [r[n:] for r in A]
tally = {}; aut = {}
for k in range(1, 8):
    C = json.load(open(f"{sys.argv[1]}/class_{k}.json")); aut[k] = C["aut_order"]
    G = pari.matrix(24, 24, [x for r in C["G"] for x in r]); Gd = 5 * G**(-1)
    Gdn = np.array([[int(Gd[i, j]) for j in range(24)] for i in range(24)], dtype=np.int64)       # Gram of the dual, times 5
    assert all(Gd[i, j].type() == "t_INT" for i in range(24) for j in range(24)) and all(Gdn[i, i] % 2 == 0 for i in range(24))
    # discriminant group: classes of dual vectors v (coordinates in the dual basis) = v Gd mod 5; a basis e_p, p in rows
    R, piv = rref5(Gdn % 5); assert len(R) == 6
    rows = []                                                 # six dual basis vectors with independent classes
    for i in range(24):
        if len(rref5([Gdn[j] % 5 for j in rows + [i]])[0]) == len(rows) + 1: rows.append(i)
        if len(rows) == 6: break
    Cm = np.array([Gdn[i] % 5 for i in rows])[:, piv] % 5     # 6 x 6, invertible mod 5
    Ci = np.array(inv5(Cm.tolist()))
    def coords(v):                                            # class of the dual vector v in the basis `rows`
        c = (np.array(v, dtype=np.int64) @ Gdn) % 5
        return tuple(int(x) for x in (c[piv] @ Ci) % 5)
    Qd = [int(Gdn[i, i] // 2) % 5 for i in rows]; Bd = [[int(Gdn[i, j]) % 5 for j in rows] for i in rows]
    def q5(a): return (sum(a[i] * a[i] * Qd[i] for i in range(6)) + sum(a[i] * a[j] * Bd[i][j] for i in range(6) for j in range(i + 1, 6))) % 5
    def b5(a, c): return sum(a[i] * c[j] * Bd[i][j] for i in range(6) for j in range(6)) % 5
    # vectors of norm 2 of the dual lattice (norm 10 for Gd), by class
    res = pari(Gd).qfminim(10, None, 0); V = res[2]; nv = int(pari.matsize(V)[1]); n2 = {}
    for j in range(nv):
        v = [int(V[i, j]) for i in range(24)]; nn = int(np.array(v) @ Gdn @ np.array(v))
        if nn != 10: continue
        a = coords(v); assert q5(a) == 0
        for s in (1, -1):
            key = tuple((s * x) % 5 for x in a); n2[key] = n2.get(key, 0) + 1
    # maximal totally singular subspaces
    vecs = [a for a in itertools.product(range(5), repeat=6) if any(a) and q5(a) == 0]
    pts = [a for a in vecs if next(x for x in a if x) == 1]; assert len(pts) == 806
    span = lambda gens: frozenset(tuple(sum(c * g[i] for c, g in zip(cs, gens)) % 5 for i in range(6)) for cs in itertools.product(range(5), repeat=len(gens)))
    lag = set(); keys = set()
    for i, p in enumerate(pts):                               # every totally singular line lies in exactly two of them
        op = [q for q in pts[i + 1:] if b5(p, q) == 0]
        for q in op:
            mine = set()
            for r in op:
                if b5(q, r) != 0: continue
                key = tuple(map(tuple, rref5([p, q, r])[0]))
                if len(key) < 3: continue
                if key not in keys: keys.add(key); lag.add(span(list(key)))
                mine.add(key)
                if len(mine) == 2: break
    assert len(lag) == 312 and all(q5(a) == 0 for U in lag for a in U)
    t = {}
    for U in lag:
        roots = sum(n2.get(a, 0) for a in U); t[roots] = t.get(roots, 0) + 1
    tally[k] = t
    print(f"class {k}: |Aut| = {aut[k]}, vectors of norm 2 in the dual: {sum(n2.values())}, roots of the 312 unimodular overlattices: {dict(sorted(t.items()))}", flush=True)
names = {0: "no roots (Leech lattice)", 120: "120 roots (A_4^6)", 720: "720 roots (E_8^3)"}
total = Fraction(0)
for T in sorted({r for t in tally.values() for r in t}):
    s = sum(Fraction(tally[k].get(T, 0), aut[k]) for k in tally) / 19656; total += s
    print(f"{names.get(T, str(T) + ' roots')}: sum of 1/|C(sigma)| = {s}" + (f" = 1/{s.denominator}" if s.numerator == 1 else ""))
print("sum over the types:", total, " mass of the genus * 312 / 19656:", Fraction(19631, 720000000) * 312 / 19656, total == Fraction(19631, 720000000) * 312 / 19656)
