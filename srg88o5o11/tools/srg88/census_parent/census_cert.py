#!/usr/bin/env python3
"""Census inside a parent lattice as CakePB-checked refutations, split by isotropic subspaces modulo 5
(measurement of the certificate size, not yet the Lean-emitted instances).

For one case (vector m, triple a) of census_parent_cpsat.py:
  * candidates u: norm 30 or 40, <m, u> = 20, <a_f, u> in {0, 5};
  * modulo 5 the chosen 17 vectors span a 3-dimensional totally isotropic subspace (frame identity modulo 5),
    so the case splits into the 3-dimensional isotropic spans W of candidate residues;
  * for every W: all solutions with CP-SAT, then an OPB file with
      - the counts (6 of norm 30, 11 of norm 40), the sum, five adjacent orbits per fixed vertex,
      - the frame identity evaluated on short test vectors b (roots first), small coefficients <u, b>^2,
      - one clause per pair with an inner product outside {0, 5, ..., 25},
      - one clause per solution that excludes it,
    refuted by RoundingSat (proof log), elaborated by VeriPB, checked by CakePB.
One JSON line per subspace is appended to OUTDIR/receipts.jsonl; proofs are deleted after the check.
A rerun skips the subspaces that already have a receipt.

  census_cert.py CAND.json SHORT.json OUTDIR PAIR        (SHORT.json: short vectors from short_vectors.py)
"""
import sys, os, json, time, subprocess, hashlib, collections
import numpy as np
from ortools.sat.python import cp_model

def _find_repo():
    # the repository folder: the first parent that has a folder Common (none on a cluster, where the
    # programs are named by the environment variables)
    d = os.path.dirname(os.path.abspath(__file__))
    while d != os.path.dirname(d) and not os.path.isdir(os.path.join(d, "Common")): d = os.path.dirname(d)
    return d
_REPO = _find_repo(); _EXT = os.path.join(_REPO, "Common", "ext")
EXT = os.environ.get("EXT", _EXT)
RS = os.environ.get("RS", EXT + "/roundingsat/build/roundingsat"); VP = os.environ.get("VP", EXT + "/veripb-bin/bin/veripb")
CAKE = os.environ.get("CAKE", EXT + "/cakepb/cake_pb"); HEAP = os.environ.get("CAKE_HEAP", "4096")
C = json.load(open(sys.argv[1])); short = json.load(open(sys.argv[2])); out = sys.argv[3]; pair = int(sys.argv[4])
os.makedirs(out, exist_ok=True)
G = np.array(C["G"], dtype=np.int64); D = int(C["D"]); Gi = np.array(C["Gi"], dtype=np.int64); n = len(G)
seq = -1; found = None
for ci, case in enumerate(C["cases"]):
    for ti, tri in enumerate(case["triple_reps"]):
        seq += 1
        if seq == pair: found = (ci, case, ti, tri)
ci, case, ti, tri = found
m = np.array(case["m"], dtype=np.int64); U = np.array(case["U30"] + case["U40"], dtype=np.int64); n30 = len(case["U30"])
is30 = np.arange(len(U)) < n30; a = np.array(tri, dtype=np.int64); ipa = (U @ G) @ a.T
ids = np.nonzero(np.isin(ipa, (0, 5)).all(axis=1))[0]; Y = U[ids]; y30 = is30[ids]; N = len(Y)
adj = (ipa[ids] == 0); IP = Y @ G @ Y.T
target = 90 * Gi + 25 * D * np.outer(m, m) - 10 * D * (a.T @ a); rest = 16 * m - a.sum(axis=0)
bad = ~np.isin(IP, (0, 5, 10, 15, 20, 25)); np.fill_diagonal(bad, False)

def rref(rows, p=5):
    A = [list(int(x) % p for x in r) for r in rows]; r = 0
    for c in range(len(A[0])):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv = pow(A[r][c], -1, p); A[r] = [(x * inv) % p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        r += 1
        if r == len(A): break
    return tuple(tuple(x) for x in A[:r])

# test vectors for the frame identity: roots, then short vectors and sums until the quadratic forms b b^T span
def qvec(b): return np.array([float(b[i] * b[j]) for i in range(n) for j in range(i, n)])
basis = []
def increases(b):
    q = qvec(b); nq = np.linalg.norm(q)
    for e in basis: q = q - (q @ e) * e
    if np.linalg.norm(q) > 1e-7 * max(nq, 1.0):
        basis.append(q / np.linalg.norm(q)); return True
    return False
roots = [np.array(r, dtype=np.int64) for r in short["2"]]
tests = list(roots)
for b in roots: increases(b)
full = n * (n + 1) // 2; added = []
for r in short["6"]:
    if len(basis) == full: break
    b = np.array(r, dtype=np.int64)
    if int(b @ G @ b) > 2 and increases(b): tests.append(b); added.append(b)
for x in added:
    for r in roots:
        for b in (x + r, x - r):
            if len(basis) < full and increases(b): tests.append(b)
assert len(basis) == full, ("test vectors do not span", len(basis), full)

Ym = Y % 5; Gm = G % 5
res = sorted({tuple(int(x) for x in v) for v in Ym}); R = np.array(res, dtype=np.int64); nr = len(R)
orth = ((R @ Gm @ R.T) % 5 == 0); lag = set()
for i in range(nr):
    for j in range(i + 1, nr):
        if not orth[i, j] or len(rref([R[i], R[j]])) < 2: continue
        for k in range(j + 1, nr):
            if orth[i, k] and orth[j, k]:
                k3 = rref([R[i], R[j], R[k]])
                if len(k3) == 3: lag.add(k3)
print(dict(case=ci, triple=ti, candidates=N, residues=nr, subspaces=len(lag), tests=len(tests)), flush=True)

def run(cmd, log, tmo):
    t = time.time()
    with open(log, "w") as fh:
        try: rc = subprocess.run(cmd, stdout=fh, stderr=subprocess.STDOUT, timeout=tmo).returncode
        except subprocess.TimeoutExpired: rc = -9
    return rc, round(time.time() - t, 1)

# resume: subspaces of this case that already have a receipt are skipped
done = set(); rp = os.path.join(out, "receipts.jsonl")
if os.path.exists(rp):
    for line in open(rp):
        d = json.loads(line)
        if d["case"] == ci and d["triple"] == ti: done.add(d["subspace"])

for si, key in enumerate(sorted(lag)):
    if si in done: continue
    mem = [i for i in range(N) if len(rref(list(key) + [Ym[i]])) == 3]
    c30 = sum(1 for i in mem if y30[i]); c40 = len(mem) - c30
    rec = dict(case=ci, triple=ti, subspace=si, cand30=c30, cand40=c40)
    if c30 < 6 or c40 < 11:
        rec["status"] = "too few candidates"
    else:
        pairs = [(i, j) for x, i in enumerate(mem) for j in mem[x + 1:] if bad[i, j]]
        M = cp_model.CpModel(); z = {i: M.NewBoolVar(f"z{i}") for i in mem}
        M.Add(sum(z[i] for i in mem if y30[i]) == 6); M.Add(sum(z[i] for i in mem if not y30[i]) == 11)
        for j in range(n):
            for k in range(j, n): M.Add(sum(int(2 * D * Y[i][j] * Y[i][k]) * z[i] for i in mem) == int(target[j][k]))
        for j in range(n): M.Add(sum(int(Y[i][j]) * z[i] for i in mem) == int(rest[j]))
        for i, j in pairs: M.AddBoolOr([z[i].Not(), z[j].Not()])
        sols = []
        class CB(cp_model.CpSolverSolutionCallback):
            def on_solution_callback(self): sols.append([i for i in mem if self.Value(z[i])])
        s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1; s.Solve(M, CB())
        rec.update(solutions=len(sols), cpsat_conflicts=s.NumConflicts())
        var = {i: x + 1 for x, i in enumerate(mem)}
        def lin(coefs, rel, rhs):
            return " ".join(f"{'+' if c >= 0 else '-'}{abs(int(c))} x{var[i]}" for i, c in coefs if c != 0) + f" {rel} {int(rhs)} ;\n"
        cons = [lin([(i, 1) for i in mem if y30[i]], "=", 6), lin([(i, 1) for i in mem if not y30[i]], "=", 11)]
        trivial = None
        def eq(coefs, rhs, what):
            # an equality that no 0/1 assignment can satisfy (bounds of the left side) is recorded, not written
            global trivial
            lo = sum(c for _, c in coefs if c < 0); hi = sum(c for _, c in coefs if c > 0)
            if rhs < lo or rhs > hi: trivial = trivial or what
            elif any(c != 0 for _, c in coefs): cons.append(lin(coefs, "=", rhs))
        for bi, b in enumerate(tests):
            bG = G @ b; mb = int(m @ bG); ab = [int(x @ bG) for x in a]; bb = int(b @ bG)
            rhs = 90 * bb + 25 * mb * mb - 10 * sum(x * x for x in ab); assert rhs % 2 == 0
            eq([(i, int(Y[i] @ bG) ** 2) for i in mem], rhs // 2, f"frame identity on test vector {bi}")
        for j in range(n): eq([(i, int(Y[i][j])) for i in mem], int(rest[j]), f"sum, coordinate {j}")
        for f in range(3): eq([(i, 1) for i in mem if adj[i][f]], 5, f"five orbits adjacent to fixed vertex {f}")
        if trivial is not None:
            rec.update(status="one constraint is infeasible by its bounds", constraint=trivial)
            assert len(sols) == 0
            with open(os.path.join(out, "receipts.jsonl"), "a") as fh: fh.write(json.dumps(rec) + "\n")
            print(rec, flush=True); continue
        for i, j in pairs: cons.append(f"+1 ~x{var[i]} +1 ~x{var[j]} >= 1 ;\n")
        for S_ in sols: cons.append(" ".join(f"+1 ~x{var[i]}" for i in S_) + " >= 1 ;\n")
        base = os.path.join(out, f"c{ci}_t{ti}_s{si}"); opb = base + ".opb"
        with open(opb, "w") as fh:
            fh.write(f"* #variable= {len(mem)} #constraint= {len(cons)} #equal= {sum(' = ' in c for c in cons)} intsize= 64\n"); fh.writelines(cons)
        json.dump(dict(mem=[int(i) for i in mem], sols=sols), open(base + ".sols.json", "w"))
        rc, sec = run([RS, opb, f"--proof-log={base}.proof"], base + ".rs.log", 3600)
        txt = open(base + ".rs.log").read()
        rec.update(rs_seconds=sec, rs_unsat="s UNSATISFIABLE" in txt)
        for line in txt.splitlines():
            if line.startswith("c conflicts"): rec["rs_conflicts"] = int(line.split()[-1])
        proof = base + ".proof"
        if rec["rs_unsat"] and os.path.exists(proof):
            rec["proof_bytes"] = os.path.getsize(proof)
            rc, sec = run([VP, "--elaborate", base + ".elab.pbp", opb, proof], base + ".veripb.log", 3600)
            rec.update(veripb_seconds=sec, veripb="VERIFIED UNSATISFIABLE" in open(base + ".veripb.log").read())
            if rec["veripb"]:
                rec["elab_bytes"] = os.path.getsize(base + ".elab.pbp")
                rec["elab_sha256"] = hashlib.file_digest(open(base + ".elab.pbp", "rb"), "sha256").hexdigest()
                rc, sec = run([CAKE, f"--CML_HEAP_SIZE={HEAP}", "--CML_STACK_SIZE=2048", opb, base + ".elab.pbp"], base + ".cake.log", 3600)
                rec.update(cake_seconds=sec, cakepb="s VERIFIED UNSATISFIABLE" in open(base + ".cake.log").read().splitlines())
        for ext in (".proof", ".elab.pbp"):
            if os.path.exists(base + ext): os.remove(base + ext)
        rec["status"] = "verified" if rec.get("cakepb") else "NOT VERIFIED"
    with open(os.path.join(out, "receipts.jsonl"), "a") as fh: fh.write(json.dumps(rec) + "\n")
    print(rec, flush=True)
