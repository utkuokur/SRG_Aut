#!/usr/bin/env python3
"""One pseudo-Boolean formula: RoundingSat, VeriPB (elaboration), CakePB, with the solver's proof kept.

  pb_solve.py FORMULA.opb OUTDIR NAME [--no-proof]

Writes OUTDIR/NAME.pbp.zst (the RoundingSat proof, zstd-19; not with --no-proof) and OUTDIR/NAME.receipt.json: the name
of the formula, opb_sha256, status, veripb, cakepb, proof_sha256 (the elaborated proof, the input of CakePB),
proof_raw_sha256, archive_file, archive_sha256, the times.  Option B of the referee commands uses it: a new proof for
each formula.
A step that fails is tried again, with its evidence kept (failed_check.py; the record then has "failed_tries").
Environment (all optional in the repository, where the programs are in Common/ext): RS, VP, CAKE (replay script),
CAKEPB, ZSTD, CAKE_HEAP_MIB, CAKE_STACK_MIB (the memory CakePB starts with; it gets more when it runs out, see
cakepb_check.py), TMPDIR (work files).
"""
import sys, os, json, time, subprocess, argparse, tempfile, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from failed_check import sha, repeat, exit_code

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("opb"); ap.add_argument("outdir"); ap.add_argument("name")
    ap.add_argument("--no-proof", action="store_true")
    a = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__)); ext = os.path.join(here, "..", "ext")     # Common/ext in the repository
    RS = os.environ.get("RS", os.path.join(ext, "roundingsat/build/roundingsat"))
    VP = os.environ.get("VP", os.path.join(ext, "veripb-bin/bin/veripb"))
    CAKE = os.environ.get("CAKE", os.path.join(here, "cakepb_check.py"))
    ZSTD = os.environ.get("ZSTD", shutil.which("zstd") or "zstd")
    os.makedirs(a.outdir, exist_ok=True)
    formula = sha(a.opb)
    work = tempfile.mkdtemp(prefix="pb_one_", dir=os.environ.get("TMPDIR")); base = os.path.join(work, a.name)
    opb, elab = base + ".opb", base + ".elab.pbp"; files = [opb, base, elab]      # the formula, the solver's proof, the elaborated proof

    def attempt(t):
        for p in files:
            if os.path.exists(p): os.remove(p)
        shutil.rmtree(base + ".cake", ignore_errors=True); shutil.copy(a.opb, opb)
        rec = {"name": a.name, "opb_sha256": sha(opb)}
        if rec["opb_sha256"] != formula: return rec, ("copying the formula", None, "the copy differs from the formula"), files
        t = time.time()
        r = subprocess.run([RS, opb, "--print-sol=1", f"--proof-log={base}"], capture_output=True, text=True)
        st = [l for l in r.stdout.splitlines() if l.startswith("s ")]
        rec.update(status=st[0][2:] if st else "NONE", rs_seconds=round(time.time() - t, 1))
        if rec["status"] == "SATISFIABLE": return rec, None, files                 # an answer, not a failure
        if rec["status"] != "UNSATISFIABLE": return rec, ("RoundingSat", r.returncode, r.stdout + r.stderr), files
        t = time.time()
        v = subprocess.run([VP, "--elaborate", elab, opb, base], capture_output=True, text=True)
        rec.update(veripb="VERIFIED" if "VERIFIED UNSATISFIABLE" in v.stdout + v.stderr and os.path.exists(elab) else "FAIL", veripb_seconds=round(time.time() - t, 1),
                   proof_bytes=os.path.getsize(elab) if os.path.exists(elab) else None)
        if rec["veripb"] != "VERIFIED": rec["cakepb"] = "FAIL"; return rec, ("VeriPB", v.returncode, v.stdout + v.stderr), files
        t = time.time()
        c = subprocess.run([sys.executable, CAKE, "--opb", opb, "--proof", elab, "--out", base + ".cake",
                            "--heap-mib", os.environ.get("CAKE_HEAP_MIB", "4000"), "--stack-mib", os.environ.get("CAKE_STACK_MIB", "1024")],
                           capture_output=True, text=True)
        rec.update(cakepb="CAKEPB_VERIFIED" if "CAKEPB_VERIFIED" in c.stdout else "FAIL", cakepb_seconds=round(time.time() - t, 1))
        if rec["cakepb"] != "CAKEPB_VERIFIED": return rec, ("CakePB", exit_code(c.stderr, c.returncode), c.stdout + c.stderr), files
        try:                                                    # more than one run: CakePB got more memory
            last = json.loads(c.stdout.strip().splitlines()[-1])
            if last.get("runs", 1) > 1: rec.update(cakepb_runs=last["runs"], cakepb_heap_mib=last["heap_mib"])
        except (ValueError, IndexError, KeyError, AttributeError): pass
        return rec, None, files

    rec = repeat(a.name, attempt)
    if rec.get("cakepb") == "CAKEPB_VERIFIED":
        dst = os.path.join(a.outdir, a.name + ".pbp.zst")
        rec.update(proof_sha256=sha(elab), proof_raw_sha256=sha(base), proof_raw_bytes=os.path.getsize(base))
    if rec.get("cakepb") == "CAKEPB_VERIFIED" and not a.no_proof:
        z = subprocess.run([ZSTD, "-q", "-f", "-19", f"-T{os.environ.get('ZSTD_THREADS', '1')}", "-o", dst, base], capture_output=True, text=True)
        if z.returncode == 0: rec.update(archive_file=os.path.basename(dst), archive_bytes=os.path.getsize(dst), archive_sha256=sha(dst))
        else: rec["archive_error"] = (z.stdout + z.stderr)[-400:]
    with open(os.path.join(a.outdir, a.name + ".receipt.json"), "w") as f: json.dump(rec, f, indent=1)
    print(json.dumps(rec)); shutil.rmtree(work, ignore_errors=True)

if __name__ == "__main__":
    main()
