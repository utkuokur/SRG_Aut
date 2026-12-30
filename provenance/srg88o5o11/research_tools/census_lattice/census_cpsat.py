#!/usr/bin/env python3
"""Census by lattice with a constraint solver (CP-SAT): all sets of 3 fixed-vertex vectors, 6 cycle-orbit vectors and
11 coclique-orbit vectors with the pairwise conditions and the frame identity (see census_lattice.py).  Prints the
orbit matrices, one per line.  Project venv (ortools, numpy).
  census_cpsat.py CAND.json OUT.txt"""
import sys, json, itertools, time
import numpy as np
from ortools.sat.python import cp_model
C = json.load(open(sys.argv[1])); G = np.array(C["G"], dtype=object); Gd = np.array(C["Gd"], dtype=object); E = 120
t0 = time.time(); out = []; stats = []
for case in C["cases"]:
    w = np.array(case["w"], dtype=object); A = [np.array(c, dtype=object) for c in case["A"]]
    Y6 = [np.array(v, dtype=object) for v in case["Y6"]]; Y8 = [np.array(v, dtype=object) for v in case["Y8"]]
    if len(A) < 3 or len(Y6) < 6 or len(Y8) < 11: continue
    cw = w @ Gd                                                  # 120 * basis coordinates of w
    for tri in itertools.combinations(range(len(A)), 3):
        a = [A[i] for i in tri]
        if any(int(a[i] @ G @ a[j]) != 0 for i in range(3) for j in range(i + 1, 3)): continue
        ok = lambda v: all(int(c @ v) in (0, 1) for c in a)
        y6 = [v for v in Y6 if ok(v)]; y8 = [v for v in Y8 if ok(v)]; Y = y6 + y8; m6 = len(y6); N = len(Y)
        CY = [v @ Gd for v in Y]                                 # 120 * basis coordinates
        target = 9 * E * Gd + 40 * np.outer(cw, cw) - sum(np.outer(E * c, E * c) for c in a)      # 120^2 * (9 G^-1 + 40 w w^T - sum a a^T)
        m = cp_model.CpModel(); z = [m.NewBoolVar(f"z{i}") for i in range(N)]
        m.Add(sum(z[:m6]) == 6); m.Add(sum(z[m6:]) == 11)
        for j in range(9):
            for k in range(j, 9):
                m.Add(sum(int(5 * CY[i][j] * CY[i][k]) * z[i] for i in range(N)) == int(target[j][k]))
        for f in range(3): m.Add(sum(z[i] for i in range(N) if int(a[f] @ Y[i]) == 0) == 5)
        rest = 64 * w - sum(c @ G for c in a)
        for j in range(9): m.Add(sum(int(5 * Y[i][j]) * z[i] for i in range(N)) == int(rest[j]))
        IP = [[int(Y[i] @ Gd @ Y[j]) for j in range(N)] for i in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                if IP[i][j] not in (0, 24, 48, 72, 96, 120): m.AddBoolOr([z[i].Not(), z[j].Not()])
        sols = []
        class CB(cp_model.CpSolverSolutionCallback):
            def on_solution_callback(self): sols.append([i for i in range(N) if self.Value(z[i])])
        s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1
        st = s.Solve(m, CB())
        stats.append(dict(fixed=tri, y6=m6, y8=len(y8), solutions=len(sols), status=s.StatusName(st), conflicts=s.NumConflicts(), branches=s.NumBranches(), seconds=round(s.WallTime(), 1)))
        print(stats[-1], flush=True)
        for ch in sols:
            ys = [Y[i] for i in ch]; M = 20; Q = [[0] * M for _ in range(M)]
            for i in range(3):
                for j in range(3): Q[i][j] = int(i != j)
                for t, v in enumerate(ys):
                    e = 1 - int(a[i] @ v); Q[i][3 + t] = 5 * e; Q[3 + t][i] = e
            for s_, u in enumerate(ys):
                for t, v in enumerate(ys): Q[3 + s_][3 + t] = 5 + 3 * (s_ == t) - int(u @ Gd @ v) // 24
            out.append(Q)
with open(sys.argv[2], "w") as fh:
    for Q in out: fh.write(" ".join(str(x) for r in Q for x in r) + "\n")
print(dict(configurations=len(out), conflicts=sum(x["conflicts"] for x in stats), seconds=round(time.time() - t0, 1)))
