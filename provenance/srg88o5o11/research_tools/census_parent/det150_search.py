#!/usr/bin/env python3
"""Determinant 150: the census search in the complements C = (A4 + A2)^perp (det150_dump.py).

For every vector m (up to Aut C), triple of fixed-vertex vectors (up to the stabiliser of m) and vector v of norm
10 (all of them): M = C ∩ v^perp, and the search of census_parent_cpsat.py in M, with the frame identity
    sum a a^T + (1/5) sum u u^T = 9 (G^-1 - v v^T / 10) + (5/2) m m^T        (coordinates of C)
as filter (each (1/5) u u^T below the residual) and as constraints.  Project venv (numpy, ortools).

  det150_search.py CAND.json OUT.txt
"""
import sys, json, time
import numpy as np
from ortools.sat.python import cp_model
C = json.load(open(sys.argv[1])); G = np.array(C["G"], dtype=np.int64); D = int(C["D"]); Gi = np.array(C["Gi"], dtype=np.int64); n = len(G)
import os
VN = int(os.environ.get("VNORM", 10)); CONTROL = os.environ.get("CONTROL") is not None   # CONTROL: stop at the first solution
Ginv = Gi / D; out = []; t0 = time.time(); stats = dict(cases=0, psd_fail=0, few=0, solved=0, conflicts=0)
for ci, case in enumerate(C["cases"]):
    m = np.array(case["m"], dtype=np.int64); U = np.array(case["U30"] + case["U40"], dtype=np.int64); n30 = len(case["U30"])
    is30 = np.arange(len(U)) < n30; UG = U @ G; Uf = U.astype(float); V = np.array(case["V"], dtype=np.int64)
    for ti, tri in enumerate(case["triple_reps"]):
        a = np.array(tri, dtype=np.int64); ipa = UG @ a.T; keepa = np.isin(ipa, (0, 5)).all(axis=1)
        for vi, v in enumerate(V):
            if (a @ G @ v != 0).any(): continue
            stats["cases"] += 1
            R0 = 9 * (Ginv - np.outer(v, v) / VN) + 2.5 * np.outer(m, m) - (a.T @ a)
            ev, W = np.linalg.eigh(R0)
            if ev[0] < -1e-7: stats["psd_fail"] += 1; continue
            keep = keepa & ((UG @ v) == 0)
            pos = ev > 1e-7; P = W[:, pos]; proj = Uf @ P
            keep &= (np.abs(Uf - proj @ P.T).max(axis=1) < 1e-6) & (((proj ** 2) / ev[pos]).sum(axis=1) / 5 <= 1 + 1e-6)
            ids = np.nonzero(keep)[0]; Y = U[ids]; y30 = is30[ids]; N = len(Y)
            if int(y30.sum()) < 6 or int((~y30).sum()) < 11: stats["few"] += 1; continue
            adj = (ipa[ids] == 0); IP = Y @ G @ Y.T
            assert (90 * D) % VN == 0
            target = 90 * Gi - (90 * D // VN) * np.outer(v, v) + 25 * D * np.outer(m, m) - 10 * D * (a.T @ a)
            M = cp_model.CpModel(); z = [M.NewBoolVar(f"z{i}") for i in range(N)]
            M.Add(sum(z[i] for i in range(N) if y30[i]) == 6); M.Add(sum(z[i] for i in range(N) if not y30[i]) == 11)
            for j in range(n):
                for k in range(j, n): M.Add(sum(int(2 * D * Y[i][j] * Y[i][k]) * z[i] for i in range(N)) == int(target[j][k]))
            rest = 16 * m - a.sum(axis=0)
            for j in range(n): M.Add(sum(int(Y[i][j]) * z[i] for i in range(N)) == int(rest[j]))
            for f in range(3): M.Add(sum(z[i] for i in range(N) if adj[i][f]) == 5)
            bad = ~np.isin(IP, (0, 5, 10, 15, 20, 25)); np.fill_diagonal(bad, False)
            for i, j in zip(*np.nonzero(np.triu(bad, 1))): M.AddBoolOr([z[int(i)].Not(), z[int(j)].Not()])
            sols = []
            class CB(cp_model.CpSolverSolutionCallback):
                def on_solution_callback(self): sols.append([i for i in range(N) if self.Value(z[i])])
            s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = not CONTROL; s.parameters.num_workers = 1
            if CONTROL: s.parameters.max_time_in_seconds = 120
            st = s.Solve(M, CB()); stats["solved"] += 1; stats["conflicts"] += s.NumConflicts()
            print(dict(case=ci, triple=ti, v=vi, cand30=int(y30.sum()), cand40=int((~y30).sum()), solutions=len(sols),
                       status=s.StatusName(st), conflicts=s.NumConflicts(), seconds=round(s.WallTime(), 1)), flush=True)
            for ch in sols: out.append(dict(case=ci, triple=ti, v=vi, m=m.tolist(), a=a.tolist(), U=Y[ch].tolist()))
            if CONTROL and sols: json.dump(out, open(sys.argv[2], "w")); print("control: found", flush=True); sys.exit(0)
    print(dict(after_case=ci, **stats, seconds=round(time.time() - t0, 1)), flush=True)
json.dump(out, open(sys.argv[2], "w"))
print(dict(configurations=len(out), **stats, seconds=round(time.time() - t0, 1)))
