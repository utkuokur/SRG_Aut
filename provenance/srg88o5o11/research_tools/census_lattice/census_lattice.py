#!/usr/bin/env python3
"""Census by lattice (prototype, discovery level): the orbit matrices of an automorphism of order 5 with three fixed
vertices as vector configurations in a rank-9 even lattice Phi.

For the form 3I - A + J the orbit sums U_i have Gram matrix n_i (3 delta_ij - Q_ij) + n_i n_j.  With s = sum U_i and
w = s / 64 (a dual vector of norm 11/8):  a_f = U_f lies in Phi, norm 4, <a_f, a_f'> = 0, <w, a_f> = 1;  y_t = U_t / 5
lies in the dual, norm 8/5 (coclique orbit) or 6/5 (5-cycle orbit), <w, y_t> = 1, <a_f, y_t> = 1 - [f ~ t],
<y_s, y_t> = (5 - Q_st) / 5;  sum a_f + 5 sum y_t = 64 w;  frame: sum a a^T + 5 sum y y^T = 9 + 40 w w^T.
Searches all such configurations (3 + 11 + 6 vectors) and prints the orbit matrices, one per line.

  census_lattice.py GRAM.txt OUT.txt        (Python with cypari2, e.g. Sage's)
"""
import sys, itertools, time
import numpy as np
from cypari2 import Pari
pari = Pari(); pari.allocatemem(10**9)
Gl = [list(map(int, l.split())) for l in open(sys.argv[1])]; n = len(Gl); Gn = np.array(Gl, dtype=np.int64)
G = pari.matrix(n, n, [x for r in Gl for x in r]); E = 120; Gd = E * G**(-1)
Gdn = np.array([[int(Gd[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)        # 120 * inverse Gram
def short(M, B):
    V = pari(M).qfminim(B, None, 0)[2]; out = []
    for j in range(int(pari.matsize(V)[1])):
        v = np.array([int(V[i, j]) for i in range(n)], dtype=np.int64); out += [v, -v]
    return out
duals = short(Gd, 192); nd = lambda v: int(v @ Gdn @ v)
inphi = lambda v, m: all((m * int(x)) % E == 0 for x in (v @ Gdn))
ws = [v for v in duals if nd(v) == 165 and inphi(v, 8)]
As_all = [c for c in short(G, 4) if int(c @ Gn @ c) == 4]
t0 = time.time(); found = []; nodes = 0
for w in ws[:1]:                                              # w and -w give the same configurations up to sign
    A = [c for c in As_all if int(w @ c) == 1]
    Y8 = [v for v in duals if nd(v) == 192 and inphi(v, 5) and int(w @ Gdn @ v) == E]
    Y6 = [v for v in duals if nd(v) == 144 and inphi(v, 5) and int(w @ Gdn @ v) == E]
    print(dict(w=list(map(int, w)), A=len(A), Y8=len(Y8), Y6=len(Y6)), flush=True)
    target = 64 * w                                           # in dual coordinates
    for tri in itertools.combinations(range(len(A)), 3):
        a = [A[i] for i in tri]
        if any(int(a[i] @ Gn @ a[j]) != 0 for i in range(3) for j in range(i + 1, 3)): continue
        ok = lambda v: all(int(c @ v) in (0, 1) for c in a)
        y8 = [v for v in Y8 if ok(v)]; y6 = [v for v in Y6 if ok(v)]; Y = y6 + y8; m6 = len(y6); N = len(Y)
        if m6 < 6 or len(y8) < 11: continue
        YM = np.array(Y); IP = YM @ Gdn @ YM.T                # 120 <y, y'>
        comp = np.isin(IP, [0, 24, 48, 72, 96, 120]); np.fill_diagonal(comp, False)
        adj = np.array([[1 - int(c @ v) for v in Y] for c in a])           # 3 x N: 1 if the orbit is adjacent to the fixed vertex
        rest = target - sum(c @ Gn for c in a)                # must equal 5 * sum of the 17 dual vectors
        Ginv = Gdn / float(E); CY = (YM @ Gdn) / float(E)     # basis coordinates of the dual vectors
        cw = (w @ Gdn) / float(E)
        R0 = 9 * Ginv + 40 * np.outer(cw, cw) - sum(np.outer(c, c) for c in a).astype(float)
        def bessel(R, mask):                                  # candidates y with R - 5 y y^T still positive semidefinite
            ev, U = np.linalg.eigh(R)
            if ev[0] < -1e-7: return None
            pos = ev > 1e-7; Up = U[:, pos]; proj = CY @ Up
            inrange = np.abs(CY - proj @ Up.T).max(axis=1) < 1e-6
            q = 5 * ((proj ** 2) / ev[pos]).sum(axis=1)
            return mask & inrange & (q <= 1 + 1e-6)
        cnon = 3 - adj.sum(axis=0)                            # non-adjacent fixed vertices of each candidate
        P = IP // 24                                          # 5 - Q
        lin = np.where(np.arange(N) < m6, 58 - cnon, 56 - cnon)            # sum over the other 16 orbits of (5 - Q): 56 + Q_uu - c
        quad = np.where(np.arange(N) < m6, 218 - 5 * cnon, 208 - 5 * cnon)  # sum of (5 - Q)^2, from the frame identity at y_u
        def dfs(start, chosen, mask, s, na, k6, k8, R):
            global nodes; nodes += 1
            if nodes % 200000 == 0: print(dict(progress_nodes=nodes, depth=len(chosen), found=len(found), seconds=round(time.time() - t0)), flush=True)
            if k6 == 6 and k8 == 11:
                if (5 * s == rest).all() and (na == 5).all(): found.append((a, [Y[i] for i in chosen]))
                return
            mask = bessel(R, mask)
            if mask is None: return
            if int(mask[:m6].sum()) < 6 - k6 or int(mask[m6:].sum()) < 11 - k8: return
            for i in np.nonzero(mask)[0]:
                if i < start: continue
                if i < m6:
                    if k6 == 6: continue
                else:
                    if k8 == 11: break
                    if k6 < 6: break                          # cycles first: all six before any coclique
                na2 = na + adj[:, i]
                if (na2 > 5).any(): continue
                ch = chosen + [i]; sub = P[np.ix_(ch, ch)].copy(); np.fill_diagonal(sub, 0)
                if (sub.sum(axis=1) > lin[ch]).any() or ((sub * sub).sum(axis=1) > quad[ch]).any(): continue
                left = 17 - len(ch)
                if left and ((lin[ch] - sub.sum(axis=1)) > 5 * left).any(): continue
                dfs(i + 1, ch, mask & comp[i], s + Y[i], na2, k6 + (i < m6), k8 + (i >= m6), R - 5 * np.outer(CY[i], CY[i]))
        dfs(0, [], np.ones(N, dtype=bool), np.zeros(n, dtype=np.int64), np.zeros(3, dtype=np.int64), 0, 0, R0)
        print(dict(fixed=tri, y6=m6, y8=len(y8), configurations=len(found), nodes=nodes, seconds=round(time.time() - t0, 1)), flush=True)
with open(sys.argv[2], "w") as fh:
    for a, ys in found:
        M = 20; Q = [[0] * M for _ in range(M)]
        for i in range(3):
            for j in range(3): Q[i][j] = int(i != j)
            for t, v in enumerate(ys):
                e = 1 - int(a[i] @ v); Q[i][3 + t] = 5 * e; Q[3 + t][i] = e
        for s_, u in enumerate(ys):
            for t, v in enumerate(ys): Q[3 + s_][3 + t] = 5 + 3 * (s_ == t) - int(u @ Gdn @ v) // 24
        fh.write(" ".join(str(x) for r in Q for x in r) + "\n")
print(dict(configurations=len(found), nodes=nodes, seconds=round(time.time() - t0, 1)))
