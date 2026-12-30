#!/usr/bin/env python3
"""Census inside a maximal even overlattice M of the census lattice: the search.

For every vector m and every triple of fixed-vertex vectors a_1, a_2, a_3 from dump_parent.py: all sets of 6 vectors
of norm 30 and 11 of norm 40 with <u, a_f> in {0, 5}, pairwise inner products in {0, 5, ..., 25}, five u with
<u, a_f> = 0 for every f, sum a + sum u = 16 m, and the frame identity
    sum a a^T + (1/5) sum u u^T = 9 G^-1 + (5/2) m m^T        (coordinates).
Prints the orbit matrices, one per line.  Project venv (ortools, numpy).
PARENT_COUNT=1: only the numbers of candidates.  PARENT_PART=r/k: only the (m, triple) cases number r modulo k.

  census_parent_cpsat.py CAND.json OUT.txt
"""
import sys, os, json, time
import numpy as np
from ortools.sat.python import cp_model
C = json.load(open(sys.argv[1])); G = np.array(C["G"], dtype=np.int64); D = int(C["D"]); Gi = np.array(C["Gi"], dtype=np.int64); n = len(G)
COUNT = os.environ.get("PARENT_COUNT") is not None; PART = tuple(map(int, os.environ.get("PARENT_PART", "0/1").split("/"))); seq = -1; Ginv = Gi / D; out = []; t0 = time.time(); tot_conf = 0
for ci, case in enumerate(C["cases"]):
    m = np.array(case["m"], dtype=np.int64); U = np.array(case["U30"] + case["U40"], dtype=np.int64); n30 = len(case["U30"])
    is30 = np.arange(len(U)) < n30; UG = U @ G; Uf = U.astype(float)
    for ti, tri in enumerate(case["triple_reps"]):
        seq += 1
        if seq % PART[1] != PART[0]: continue
        a = np.array(tri, dtype=np.int64); ipa = UG @ a.T
        keep = np.isin(ipa, (0, 5)).all(axis=1)
        R0 = 9 * Ginv + 2.5 * np.outer(m, m) - (a.T @ a)
        ev, W = np.linalg.eigh(R0)
        if ev[0] < -1e-7:
            print(dict(case=ci, triple=ti, infeasible="frame residual not positive semidefinite"), flush=True); continue
        pos = ev > 1e-7; P = W[:, pos]; proj = Uf @ P
        keep &= (np.abs(Uf - proj @ P.T).max(axis=1) < 1e-6) & (((proj ** 2) / ev[pos]).sum(axis=1) / 5 <= 1 + 1e-6)
        ids = np.nonzero(keep)[0]; Y = U[ids]; y30 = is30[ids]; N = len(Y)
        if COUNT or int(y30.sum()) < 6 or int((~y30).sum()) < 11:
            print(dict(case=ci, triple=ti, orbit=case["triple_orbit_sizes"][ti], cand30=int(y30.sum()), cand40=int((~y30).sum())), flush=True); continue
        adj = (ipa[ids] == 0); IP = Y @ G @ Y.T
        target = 90 * Gi + 25 * D * np.outer(m, m) - 10 * D * (a.T @ a)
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
            def on_solution_callback(self):
                sols.append([i for i in range(N) if self.Value(z[i])])
                if len(sols) % 2000 == 0: print(dict(case=ci, triple=ti, solutions_so_far=len(sols), seconds=round(self.WallTime())), flush=True)
        s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1
        st = s.Solve(M, CB()); tot_conf += s.NumConflicts()
        print(dict(case=ci, triple=ti, orbit=case["triple_orbit_sizes"][ti], cand30=int(y30.sum()), cand40=int((~y30).sum()), conflict_pairs=int(bad.sum()) // 2,
                   solutions=len(sols), status=s.StatusName(st), conflicts=s.NumConflicts(), seconds=round(s.WallTime(), 1)), flush=True)
        for ch in sols:
            ys = Y[ch]; Q = [[0] * 20 for _ in range(20)]
            for i in range(3):
                for j in range(3): Q[i][j] = int(i != j)
                for t in range(17):
                    e = int(a[i] @ G @ ys[t] == 0); Q[i][3 + t] = 5 * e; Q[3 + t][i] = e
            for s_ in range(17):
                for t in range(17): Q[3 + s_][3 + t] = 5 + 3 * (s_ == t) - int(ys[s_] @ G @ ys[t]) // 5
            out.append(Q)
if not COUNT:
    with open(sys.argv[2], "w") as fh:
        for Q in out: fh.write(" ".join(str(x) for r in Q for x in r) + "\n")
print(dict(configurations=len(out), conflicts=tot_conf, seconds=round(time.time() - t0, 1)))
