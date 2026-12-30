#!/usr/bin/env python3
"""Certified refutation of the instances printed by Lean (`lean/EmitCensusPieces.lean`).

For DIR/NAME.opb (constraints of one piece, printed by Lean, no excluding clauses):
  * if one constraint cannot be satisfied by its bounds, record that (Lean can check it itself);
  * otherwise list all solutions with CP-SAT (DIR/NAME.sols.json, positions of the 17 selected candidates),
    write DIR/NAME.full.opb = the constraints plus one clause per solution that excludes it (in the format of
    `SRG88K.exclude`, printed as by the shared printer `GraphCert.PB.constraintText`), refute it with RoundingSat (proof log), elaborate with VeriPB and check with
    CakePB.  The proofs are deleted after the check; sizes and hashes go to DIR/receipts.jsonl.
A rerun skips the names that already have a receipt.

  cert_lean.py DIR NAME [NAME ...]         (project venv; about 6 GB per run, see run_cert.sh)
"""
import sys, os, json, time, subprocess, hashlib
from ortools.sat.python import cp_model

def _find_repo():
    # the repository folder: the first parent that has a folder Common (none on a cluster, where the
    # programs are named by the environment variables)
    d = os.path.dirname(os.path.abspath(__file__))
    while d != os.path.dirname(d) and not os.path.isdir(os.path.join(d, "Common")): d = os.path.dirname(d)
    return d
_REPO = _find_repo(); _EXT = os.path.join(_REPO, "Common", "ext")
EXT = os.environ.get("EXT", _EXT)
RS = EXT + "/roundingsat/build/roundingsat"; VP = EXT + "/veripb-bin/bin/veripb"; CAKE = EXT + "/cakepb/cake_pb"
HEAP = os.environ.get("CAKE_HEAP", "3000"); STACK = os.environ.get("CAKE_STACK", "1000")

def parse(path):
    lines = open(path).read().split("\n"); cons = []
    for ln in lines[1:]:
        tok = ln.split()
        if not tok: continue
        assert tok[-1] == ";"; rel = tok[-3]; rhs = int(tok[-2]); terms = tok[:-3]
        cons.append(([(int(terms[i]), int(terms[i + 1][1:]) - 1) for i in range(0, len(terms), 2)], rel, rhs))
    n = int(lines[0].split()[2]); return n, cons, lines[0]

def sha(path): return hashlib.file_digest(open(path, "rb"), "sha256").hexdigest()

def run(cmd, log, tmo=7200):
    t = time.time()
    with open(log, "w") as fh:
        try: rc = subprocess.run(cmd, stdout=fh, stderr=subprocess.STDOUT, timeout=tmo).returncode
        except subprocess.TimeoutExpired: rc = -9
    return rc, round(time.time() - t, 1)

d = sys.argv[1]; rp = os.path.join(d, "receipts.jsonl")
done = {json.loads(l)["name"] for l in open(rp)} if os.path.exists(rp) else set()
for name in sys.argv[2:]:
    if name in done: continue
    base = os.path.join(d, name); n, cons, header = parse(base + ".opb")
    rec = dict(name=name, variables=n, constraints=len(cons), opb_sha256=sha(base + ".opb"))
    triv = None
    for k, (terms, rel, rhs) in enumerate(cons):
        lo = sum(c for c, _ in terms if c < 0); hi = sum(c for c, _ in terms if c > 0)
        if rhs > hi or (rel == "=" and rhs < lo): triv = k; break
    if triv is not None:
        rec.update(status="one constraint is infeasible by its bounds", constraint=triv)
    else:
        M = cp_model.CpModel(); z = [M.NewBoolVar(f"z{i}") for i in range(n)]
        for terms, rel, rhs in cons:
            e = sum(c * z[v] for c, v in terms)
            M.Add(e == rhs) if rel == "=" else M.Add(e >= rhs)
        sols = []
        class CB(cp_model.CpSolverSolutionCallback):
            def on_solution_callback(self): sols.append([i for i in range(n) if self.Value(z[i])])
        s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1; s.Solve(M, CB())
        sols.sort(); json.dump(sols, open(base + ".sols.json", "w"))
        rec.update(solutions=len(sols), cpsat_conflicts=s.NumConflicts())
        body = open(base + ".opb").read().split("\n", 1)[1]
        excl = "".join(" ".join(f"-1 x{j + 1}" for j in S) + f" >= {1 - len(S)} ;\n" for S in sols)
        neq = int(header.split()[6])
        with open(base + ".full.opb", "w") as fh:
            fh.write(f"* #variable= {n} #constraint= {len(cons) + len(sols)} #equal= {neq} intsize= 64\n" + body + excl)
        rec["full_sha256"] = sha(base + ".full.opb")
        rc, sec = run([RS, base + ".full.opb", f"--proof-log={base}.proof"], base + ".rs.log")
        txt = open(base + ".rs.log").read(); rec.update(rs_seconds=sec, rs_unsat="s UNSATISFIABLE" in txt)
        for line in txt.splitlines():
            if line.startswith("c conflicts"): rec["rs_conflicts"] = int(line.split()[-1])
        if rec["rs_unsat"] and os.path.exists(base + ".proof"):
            rec["proof_bytes"] = os.path.getsize(base + ".proof")
            rc, sec = run([VP, "--elaborate", base + ".elab.pbp", base + ".full.opb", base + ".proof"], base + ".veripb.log")
            rec.update(veripb_seconds=sec, veripb="VERIFIED UNSATISFIABLE" in open(base + ".veripb.log").read())
            if rec["veripb"]:
                rec["elab_bytes"] = os.path.getsize(base + ".elab.pbp"); rec["elab_sha256"] = sha(base + ".elab.pbp")
                rc, sec = run([CAKE, f"--CML_HEAP_SIZE={HEAP}", f"--CML_STACK_SIZE={STACK}", base + ".full.opb", base + ".elab.pbp"],
                              base + ".cake.log")
                rec.update(cake_seconds=sec, cakepb="s VERIFIED UNSATISFIABLE" in open(base + ".cake.log").read().splitlines())
        for ext in (".proof", ".elab.pbp"):
            if os.path.exists(base + ext): os.remove(base + ext)
        rec["status"] = "verified" if rec.get("cakepb") else "NOT VERIFIED"
    with open(rp, "a") as fh: fh.write(json.dumps(rec) + "\n")
    print(rec, flush=True)
