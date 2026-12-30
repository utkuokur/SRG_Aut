#!/usr/bin/env python3
"""Check every archived proof that a receipts file names again (pseudo-Boolean formulas: VeriPB, then CakePB).

  pb_replay_receipts.py PROOFS RECEIPTS FORMULAS OUT [--jobs N] [--only 'NAME;NAME;...']

PROOFS holds the proofs of an unpacked archive (already compared with its manifest by the caller), RECEIPTS the
receipts of the authors' run, one JSON line per proof, and FORMULAS the formulas NAME.opb as Lean printed them (never
taken from the archive).  Every receipt with the verdict CAKEPB_VERIFIED gives the name of its formula ("name") and of
its proof ("archive_file", a file of PROOFS).  For each of them, in the order of the file, pb_replay.py runs VeriPB and
CakePB, and compares the SHA-256 of the formula and of the archived proof with the receipt.  A step that fails is tried
again, with its evidence kept (failed_check.py).

One JSON line per proof is appended to OUT/results.jsonl; proofs that are verified there already are skipped, so a run
can be stopped and started again.  The last line printed is a summary; the exit code is 0 only if every proof named by
the receipts (with --only: every NAME) is verified.
Environment: as pb_replay.py (VP, CAKEPB, CAKE_HEAP_MIB, CAKE_STACK_MIB, TMPDIR).
"""
import sys, os, json, subprocess, argparse
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from failed_check import append_to

def lines(path):
    """the JSON lines of a file; a line that was cut off when a run was stopped does not count"""
    for l in open(path) if os.path.exists(path) else ():
        try: yield json.loads(l)
        except ValueError: pass

def one(job):
    rec, opb, proof = job; res = {"name": rec["name"]}
    for p, status in ((opb, "NO_FORMULA"), (proof, "NO_PROOF_FILE")):
        if not os.path.isfile(p): return dict(res, status=status)
    r = subprocess.run([sys.executable, os.path.join(HERE, "pb_replay.py"), opb, proof, "--name", rec["name"],
                        "--expect-opb-sha256", rec["opb_sha256"], "--expect-raw-sha256", rec["proof_raw_sha256"]],
                       capture_output=True, text=True)
    try: return dict(res, **json.loads(r.stdout.strip().splitlines()[-1]))
    except (ValueError, IndexError): return dict(res, status="ERROR", detail=(r.stdout + r.stderr)[-300:])

def main():
    ap = argparse.ArgumentParser()
    for x in ("proofs", "receipts", "formulas", "out"): ap.add_argument(x)
    ap.add_argument("--jobs", type=int, default=1); ap.add_argument("--only", default=None)
    a = ap.parse_args()
    todo = {d["name"]: d for d in lines(a.receipts) if d.get("cakepb") == "CAKEPB_VERIFIED"}
    if a.only is not None:
        names = a.only.split(";"); missing = [n for n in names if n not in todo]
        if missing: sys.exit("no receipt for " + " ".join(missing[:5]))
        todo = {n: todo[n] for n in names}
    os.makedirs(a.out, exist_ok=True); results = os.path.join(a.out, "results.jsonl")
    done = {d["name"] for d in lines(results) if d.get("status") == "verified"}
    jobs = [(d, os.path.join(a.formulas, n + ".opb"), os.path.join(a.proofs, d["archive_file"])) for n, d in todo.items() if n not in done]
    with ThreadPoolExecutor(max_workers=a.jobs) as ex, append_to(results) as out:
        for res in ex.map(one, jobs):
            out.write(json.dumps(res) + "\n"); out.flush()
            if res.get("status") == "verified": done.add(res["name"])
    ok = sum(n in done for n in todo)
    print(json.dumps({"receipts": os.path.basename(a.receipts), "checked": len(todo), "verified": ok}))
    sys.exit(0 if ok == len(todo) > 0 else 1)

if __name__ == "__main__":
    main()
