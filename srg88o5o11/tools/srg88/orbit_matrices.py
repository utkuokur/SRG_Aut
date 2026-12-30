#!/usr/bin/env python3
"""Orbit matrices of a putative srg(88,27,6,9) under an automorphism of prime order p with f fixed vertices.

Orbits O_0 .. O_{M-1} (fixed first, sizes n_i in {1, p}); Q[i][j] = number of neighbours in O_j of a vertex of
O_i.  Necessary conditions (Behbahani-Lam; sum the srg equation A^2 = (k-mu) I + (lam-mu) A + mu J over orbits),
with weights w_t = p / n_t:

    sum_j Q[i][j] = k                 n_i Q[i][j] = n_j Q[j][i]
    sum_t w_t Q[i][t] Q[j][t] = w_j ((k - mu) [i = j] + (lam - mu) Q[i][j]) + mu p
    Q[i][i] = 0 for a fixed orbit, even for a moving one (a circulant graph on Z_p, p odd, has even degree)
    Q[i][j] in {0, 1} (j fixed) or {0, p} (i fixed, j moving) or 0..p (both moving)

Row-by-row backtracking over the upper cells (r, c), c >= r, with the partial inner products against the
completed rows as bounds.  Symmetry: two columns c-1, c > r with equal entries in the rows above r are
of the same size are interchangeable, so Q[r][c-1] >= Q[r][c] is imposed (a permutation of the orbits not yet used as rows that
fixes all earlier rows).  The solutions are then counted up to simultaneous permutation of equal-sized orbits
with a canonical form (nauty).  Gate: Behbahani's thesis, Table 16, reports 5 orbit matrices for
(p, f) = (11, 0) and 138 for (5, 3), and none for the other strata.

  orbit_matrices.py P F [--out FILE.json] [--max-labelled N]
"""
import sys, json, argparse
import pynauty

V, K, LAM, MU = 88, 27, 6, 9

def canonical(Q, f):
    """certificate of Q up to permutations of the fixed orbits and of the moving orbits"""
    M = len(Q)
    # vertex colours: (fixed?, diagonal); pair colours: (Q[i][j], Q[j][i]); one extra vertex per pair, joined to i and j
    vcol = {}
    for i in range(M): vcol.setdefault(("v", i < f, Q[i][i]), []).append(i)
    adj = {i: [] for i in range(M)}; n = M
    for i in range(M):
        for j in range(i + 1, M):
            c = (Q[i][j], Q[j][i])
            if c == (0, 0): continue
            adj[n] = [i, j]; vcol.setdefault(("e", c), []).append(n); n += 1
    keys = sorted(vcol)
    g = pynauty.Graph(n, directed=False, adjacency_dict=adj, vertex_coloring=[set(vcol[k]) for k in keys])
    return (tuple((k, len(vcol[k])) for k in keys), pynauty.certificate(g))

class Search:
    def __init__(self, p, f, max_labelled=0):
        self.p, self.f = p, f
        self.m = (V - f) // p; self.M = M = f + self.m
        self.ns = [1] * f + [p] * self.m; self.w = [p // n for n in self.ns]
        self.Q = [[0] * M for _ in range(M)]
        self.rs = [0] * M                           # row sums so far
        self.hist = [()] * M                        # entries of column c in the completed rows
        self.classes = {}; self.labelled = 0; self.nodes = 0; self.max_labelled = max_labelled

    def allowed(self, r, c):
        ns, p = self.ns, self.p
        if r == c: return (0,) if ns[r] == 1 else tuple(range(p - 1, -1, -2))
        if ns[c] == 1: return (1, 0)                              # both fixed
        if ns[r] == 1: return (p, 0)                              # fixed row, moving column
        return tuple(range(p, -1, -1))

    def target(self, i, j):
        return self.w[j] * ((K - MU) * (i == j) + (LAM - MU) * self.Q[i][j]) + MU * self.p

    def run(self):
        self.row(0); return self

    def row(self, r):
        M, Q, w, p = self.M, self.Q, self.w, self.p
        if r == M:
            self.labelled += 1
            self.classes.setdefault(canonical(Q, self.f), [row[:] for row in Q]); return
        P = [sum(w[t] * Q[i][t] * Q[r][t] for t in range(r)) for i in range(r)]       # partial inner products
        ssq = sum(w[t] * Q[r][t] ** 2 for t in range(r))
        suf = [[0] * (M + 2) for _ in range(r)]                                         # p * sum_{t >= c} Q[i][t]
        for i in range(r):
            for c in range(M - 1, -1, -1): suf[i][c] = suf[i][c + 1] + p * Q[i][c]
        cap = [0] * (M + 2)                                                              # max row-sum still available
        for c in range(M - 1, -1, -1): cap[c] = cap[c + 1] + self.ns[c]
        tgt = [self.target(i, r) for i in range(r)]
        self.cell(r, r, P, ssq, suf, cap, tgt)

    def cell(self, r, c, P, ssq, suf, cap, tgt):
        M, Q, w, ns = self.M, self.Q, self.w, self.ns
        if self.max_labelled and self.labelled >= self.max_labelled: return
        if c == M:
            if self.rs[r] != K or ssq != self.target(r, r) or any(P[i] != tgt[i] for i in range(r)): return
            old = self.hist[:]
            for t in range(r + 1, M): self.hist[t] = self.hist[t] + (Q[r][t],)
            self.row(r + 1)
            self.hist = old; return
        self.nodes += 1
        for v in self.allowed(r, c):
            if c > r + 1 and ns[c] == ns[c - 1] and self.hist[c] == self.hist[c - 1] and v > Q[r][c - 1]: continue
            vc = v * ns[r] // ns[c] if c != r else 0                     # the mirrored entry Q[c][r]
            if self.rs[r] + v > K or self.rs[r] + v + cap[c + 1] < K: continue
            if c != r and self.rs[c] + vc > K: continue
            s2 = ssq + w[c] * v * v
            d = v if c == r else Q[r][r]
            if s2 > w[r] * ((K - MU) + (LAM - MU) * d) + MU * self.p: continue
            ok = True; P2 = P[:]
            for i in range(r):
                P2[i] = P[i] + w[c] * Q[i][c] * v
                if P2[i] > tgt[i] or P2[i] + suf[i][c + 1] < tgt[i]: ok = False; break
            if not ok: continue
            Q[r][c] = v; self.rs[r] += v
            if c != r: Q[c][r] = vc; self.rs[c] += vc
            self.cell(r, c + 1, P2, s2, suf, cap, tgt)
            Q[r][c] = 0; self.rs[r] -= v
            if c != r: Q[c][r] = 0; self.rs[c] -= vc

def check(Q, p, f):
    """independent check of the defining equations"""
    M = len(Q); ns = [1] * f + [p] * (M - f)
    for i in range(M):
        if sum(Q[i]) != K: return False
        for j in range(M):
            if ns[i] * Q[i][j] != ns[j] * Q[j][i]: return False
            if sum(Q[i][t] * Q[t][j] for t in range(M)) != (K - MU) * (i == j) + (LAM - MU) * Q[i][j] + MU * ns[j]: return False
    return True

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("p", type=int); ap.add_argument("f", type=int)
    ap.add_argument("--out", default=None); ap.add_argument("--max-labelled", type=int, default=0)
    ap.add_argument("--srg", default=None, help="v,k,lambda,mu of another graph (gates)")
    a = ap.parse_args()
    if a.srg: V, K, LAM, MU = map(int, a.srg.split(","))
    s = Search(a.p, a.f, a.max_labelled).run()
    mats = list(s.classes.values())
    print(json.dumps(dict(p=a.p, f=a.f, orbits=s.M, labelled_solutions=s.labelled, classes=len(mats), nodes=s.nodes,
                          all_pass_check=all(check(Qm, a.p, a.f) for Qm in mats), complete=not (a.max_labelled and s.labelled >= a.max_labelled))))
    for Qm in mats[:6]:
        print("\n".join(" ".join(f"{x:2d}" for x in row) for row in Qm)); print()
    if a.out: json.dump(dict(p=a.p, f=a.f, matrices=mats), open(a.out, "w"))
