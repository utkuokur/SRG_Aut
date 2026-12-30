#!/usr/bin/env python3
"""Certificate data for the Lagrangian classification in a model N.

N/(1 - zeta)N = F_5^6 with beta (lagrangians.py).  A symplectic basis T (rows e_1..e_3, f_1..f_3 in the coordinates of
lagrangians.py) makes beta standard: T beta T^T = J.  Charts: for a subset K of {0, 1, 2} put b_i = e_i (i in K) or f_i
(i not in K), b'_i the other one, s_i = beta(b_i, b'_i) = +-1; for S with S_ji = s_i s_j S_ij the rows
r_i = b_i + sum_j S_ij b'_j span a Lagrangian W(K, S); every Lagrangian is one of these (8 * 5^6 = 125,000 chart
points, 19,656 Lagrangians).  A chart point is canonical if W(K, S) is not transverse to b'-span of an earlier chart.
For each canonical point: a word in the generators (and their inverses) moving W(K, S) to its orbit representative.

  lagr_cert.py MODEL.json LAG.json OUT.json
"""
import sys, json, itertools, collections
import numpy as np
p = 5
M = json.load(open(sys.argv[1])); LG = json.load(open(sys.argv[2]))
G = np.array(M["G"], dtype=np.int64); n = 24
gens = [np.array(g, dtype=np.int64) for g in M["gens"]]
ginv = [np.round(np.linalg.inv(g.astype(float))).astype(np.int64) for g in gens]
assert all((g @ h == np.eye(n, dtype=np.int64)).all() for g, h in zip(gens, ginv))
letters = gens + ginv
beta = np.array(LG["beta"], dtype=np.int64) % p; P = np.array(LG["P"], dtype=np.int64); E = np.array(LG["lifts"], dtype=np.int64)
act = [(E @ g @ P) % p for g in letters]
def inv5(A):
    A = [list(map(int, r)) for r in A]; k = len(A); Mx = [A[i] + [int(i == j) for j in range(k)] for i in range(k)]
    for c in range(k):
        q = next(i for i in range(c, k) if Mx[i][c] % p); Mx[c], Mx[q] = Mx[q], Mx[c]
        iv = pow(Mx[c][c], p - 2, p); Mx[c] = [x * iv % p for x in Mx[c]]
        for i in range(k):
            if i != c and Mx[i][c] % p: f = Mx[i][c]; Mx[i] = [(x - f * y) % p for x, y in zip(Mx[i], Mx[c])]
    return np.array([r[k:] for r in Mx], dtype=np.int64)
def B(x, y): return int(x @ beta @ y) % p
# symplectic basis
es, fs = [], []
rest = [np.eye(6, dtype=np.int64)[i] for i in range(6)]
def perp_part(v):
    for e, f in zip(es, fs):                                 # v - beta(v, f) e + beta(v, e) f  is orthogonal to e, f
        v = (v - B(v, f) * e + B(v, e) * f) % p
    return v
cands = [np.array(v, dtype=np.int64) for v in itertools.product(range(p), repeat=6) if any(v)]
while len(es) < 3:
    e = next(perp_part(v) for v in cands if perp_part(v).any())
    f = next(w for w in (perp_part(v) for v in cands) if B(e, w) == 1)
    es.append(e); fs.append(f)
T = np.array(es + fs, dtype=np.int64) % p
Jstd = np.zeros((6, 6), dtype=np.int64); Jstd[0:3, 3:6] = np.eye(3, dtype=np.int64); Jstd[3:6, 0:3] = -np.eye(3, dtype=np.int64)
assert ((T @ beta @ T.T - Jstd) % p == 0).all()
Ti = inv5(T); assert ((T @ Ti) % p == np.eye(6)).all()
actN = [(T @ a @ Ti) % p for a in act]                      # new coordinates: c -> c actN
for a in actN: assert ((a @ Jstd @ a.T - Jstd) % p == 0).all()
def rref(Mt):
    Mt = [list(map(int, r)) for r in Mt]; r = 0
    for c in range(len(Mt[0]) if Mt else 0):
        q = next((i for i in range(r, len(Mt)) if Mt[i][c] % p), None)
        if q is None: continue
        Mt[r], Mt[q] = Mt[q], Mt[r]; iv = pow(Mt[r][c], p - 2, p); Mt[r] = [x * iv % p for x in Mt[r]]
        for i in range(len(Mt)):
            if i != r and Mt[i][c] % p: f = Mt[i][c]; Mt[i] = [(x - f * y) % p for x, y in zip(Mt[i], Mt[r])]
        r += 1
    return tuple(tuple(x) for x in Mt[:r])
I6 = np.eye(6, dtype=np.int64)
def chart(K, Sv):                                            # Sv: S_00, S_11, S_22, S_01, S_02, S_12
    s = [1 if i in K else -1 for i in range(3)]
    b = [I6[i] if i in K else I6[3 + i] for i in range(3)]; bp = [I6[3 + i] if i in K else I6[i] for i in range(3)]
    S = np.zeros((3, 3), dtype=np.int64)
    S[0, 0], S[1, 1], S[2, 2], S[0, 1], S[0, 2], S[1, 2] = Sv
    for i, j in ((0, 1), (0, 2), (1, 2)): S[j, i] = s[i] * s[j] * S[i, j]
    return np.array([(b[i] + sum(S[i, j] * bp[j] for j in range(3))) % p for i in range(3)], dtype=np.int64)
Ks = [frozenset(k for k in range(3) if m >> k & 1) for m in range(8)][::-1]   # K = {0,1,2} first
def transverse(W, K):                                        # W + span(b') = F^6  <=>  W projects onto span(b)
    idx = [i if i in K else 3 + i for i in range(3)]
    return len(rref(W[:, idx])) == 3
# orbit words from the representatives (new coordinates)
reps = [rref((np.array(r["lagrangian"], dtype=np.int64) @ Ti) % p) for r in LG["reps"]]
word = {}; orbit = {}
for o, R in enumerate(reps):
    word[R] = (); orbit[R] = o; q = collections.deque([R])
    while q:
        W = q.popleft()
        for k, a in enumerate(actN):
            X = rref((np.array(W) @ a) % p)
            if X not in word:
                word[X] = ((k + len(gens)) % len(letters),) + word[W]; orbit[X] = o; q.append(X)
assert len(word) == 19656, len(word)
# check the words: W . w_1 . w_2 ... = representative
for W, w in list(word.items())[:2000]:
    X = np.array(W)
    for k in w: X = (X @ actN[k]) % p
    assert rref(X) == reps[orbit[W]]
canon = []; npts = 0
for ci, K in enumerate(Ks):
    for Sv in itertools.product(range(p), repeat=6):
        W = chart(K, Sv); npts += 1
        assert all((W[i] @ Jstd @ W[j]) % p == 0 for i in range(3) for j in range(3))
        if any(transverse(W, Ks[cj]) for cj in range(ci)): continue
        canon.append((ci, Sv, word[rref(W)], orbit[rref(W)]))
L = [len(c[2]) for c in canon]
print(dict(model=M.get("model"), letters=len(letters), points=npts, canonical=len(canon),
           distinct=len({rref(chart(Ks[c[0]], c[1])) for c in canon}), word_max=max(L), word_mean=round(sum(L) / len(L), 2),
           per_chart=collections.Counter(c[0] for c in canon)))
json.dump(dict(model=M.get("model"), T=T.tolist(), act=[a.tolist() for a in actN], ngens=len(gens),
               reps=[list(map(list, R)) for R in reps], canon=[[c[0], list(c[1]), list(c[2]), c[3]] for c in canon]),
          open(sys.argv[3], "w"))
