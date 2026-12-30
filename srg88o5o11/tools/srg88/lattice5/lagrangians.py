#!/usr/bin/env python3
"""The unimodular Hermitian lattices inside a model N (niemeier_models.py), up to the automorphisms of (N, zeta).

N / (1 - zeta) N = F_5^6 carries the alternating form beta(x, y) = 5 B((1 - zeta)^-1 x, y) mod 5; the unimodular
Hermitian lattices Lambda with (1 - zeta) N < Lambda < N are the preimages of its 19,656 Lagrangians.  Prints the
orbits of Aut(N, zeta) on them (sizes, a representative) and writes REPS.json: for each orbit, a Z-basis of Lambda
(rows, coordinates of N) and the orbit size.

  lagrangians.py MODEL.json REPS.json        (numpy)
"""
import sys, json, itertools
import numpy as np
C = json.load(open(sys.argv[1])); G = np.array(C["G"], dtype=np.int64); Z = np.array(C["Z"], dtype=np.int64)
gens = [np.array(g, dtype=np.int64) for g in C["gens"]]; n = 24; I = np.eye(n, dtype=np.int64)
def rref(M, p=5):
    M = [list(map(int, r)) for r in M]; piv = []; r = 0
    for c in range(len(M[0]) if M else 0):
        q = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]; inv = pow(M[r][c], p - 2, p); M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p: f = M[i][c]; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    return [tuple(x) for x in M[:r]], piv
def nullspace(M, p=5):                                       # column vectors v with M v = 0 mod p
    R, piv = rref(M, p); free = [c for c in range(len(M[0])) if c not in piv]; out = []
    for f in free:
        v = [0] * len(M[0]); v[f] = 1
        for i, c in enumerate(piv): v[c] = (-R[i][f]) % p
        out.append(v)
    return np.array(out, dtype=np.int64).T
D = I - Z                                                    # x -> x (1 - zeta)
P = nullspace(D.tolist()); assert P.shape == (n, 6)          # pi(x) = x P mod 5, kernel (1 - zeta) N
# lifts e_i with pi(e_i) = unit vectors
R, piv = rref(P.T.tolist()); lifts = []
for i in range(6):
    # solve x P = e_i mod 5 with x supported on the pivot coordinates of P^T
    Ps = P[piv, :] % 5; Ainv = np.round(np.linalg.inv(Ps.astype(float)) * round(np.linalg.det(Ps.astype(float)))).astype(np.int64)
    det = int(round(np.linalg.det(Ps.astype(float)))) % 5; di = pow(det, 3, 5)
    e = np.zeros(6, dtype=np.int64); e[i] = 1; xs = (e @ Ainv * di) % 5
    x = np.zeros(n, dtype=np.int64); x[piv] = xs; assert ((x @ P) % 5 == e).all(); lifts.append(x)
E = np.array(lifts)
Dinv5 = np.round(np.linalg.inv(D.astype(float)) * 5).astype(np.int64)      # 5 (1 - zeta)^-1, integral on N?
assert (Dinv5 @ D == 5 * I).all()
B5 = E @ Dinv5 @ G @ E.T                                     # 5 B((1 - zeta)^-1 e_i, e_j)
beta = B5 % 5; assert ((beta + beta.T) % 5 == 0).all() and all(beta[i, i] % 5 == 0 for i in range(6))
assert round(np.linalg.det(beta.astype(float))) % 5 != 0
act = [((E @ g) @ P) % 5 for g in gens]                      # rows: images of the basis, row convention
for g, a in zip(gens, act):                                  # the action preserves beta
    assert ((a @ beta @ a.T - beta) % 5 == 0).all()
import random
rng = random.Random(1)
def key(W): return tuple(rref(np.array(W) % 5)[0])
def random_lagrangian():
    W = []
    while len(W) < 3:
        v = np.array([rng.randrange(5) for _ in range(6)])
        if not v.any() or any(int(v @ beta @ w) % 5 for w in W): continue
        if len(rref(W + [v.tolist()])[0]) == len(W) + 1: W.append(v.tolist())
    return key(W)
seen = {}; reps = []; sizes = []; total = 0
while total < 19656:
    L0 = random_lagrangian()
    if L0 in seen: continue
    o = len(reps); seen[L0] = o; st = [L0]; sz = 0
    while st:
        L = st.pop(); sz += 1
        for a in act:
            K = key(np.array(L) @ a)
            if K not in seen: seen[K] = o; st.append(K)
    reps.append(L0); sizes.append(sz); total += sz
print(dict(model=C.get("model"), aut_order=C["aut_order"], lagrangians=total, orbits=len(reps), sizes=sizes,
           divides=all(C["aut_order"] % s == 0 for s in sizes)), flush=True)
assert total == 19656
lag = reps; reps = list(range(len(lag)))
out = []
for i, s in zip(reps, sizes):
    W = np.array(lag[i], dtype=np.int64)                     # 3 x 6 over F_5
    gensL = np.concatenate([D, W @ E, 5 * I])               # (1 - zeta) N, lifts of W, 5 N
    out.append(dict(orbit_size=s, lagrangian=W.tolist(), generators=gensL.tolist()))
json.dump(dict(model=C.get("model"), beta=beta.tolist(), P=P.tolist(), lifts=E.tolist(), reps=out), open(sys.argv[2], "w"))
