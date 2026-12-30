#!/usr/bin/env python3
"""Check one archived proof of a pseudo-Boolean formula again: VeriPB (elaboration), then CakePB.

  pb_replay.py FORMULA.opb PROOF [--elaborated] [--name NAME] [--out FILE.jsonl]
               [--expect-opb-sha256 HEX] [--expect-raw-sha256 HEX] [--expect-elab-sha256 HEX]

PROOF is the solver's proof (as RoundingSat wrote it) or, with --elaborated, the proof after VeriPB's
elaboration, which is the file CakePB reads.  It may be compressed (.zst or .xz).  The formula is not
produced here: print it with Lean first, so that what is checked is the formula of the Lean theorem.

The verdict is CakePB's ("s VERIFIED UNSATISFIABLE"); VeriPB only rewrites the proof.  The --expect
options compare the SHA-256 of the formula, of the solver's proof and of the elaborated proof with a
receipt.  (The elaborated proof depends on the VeriPB version, so compare it only for proofs that were
archived in elaborated form.)

A step that fails is tried again, with its evidence kept (failed_check.py; the line then has "failed_tries").

Prints one JSON line, appends it to --out if given, and exits 0 only if CakePB verified and every
expected hash matched.
Environment (optional in the repository, where the programs are in Common/ext): VP, CAKEPB,
CAKE_HEAP_MIB (default 4000), CAKE_STACK_MIB (default 1024): the memory CakePB starts with (it gets more when it
runs out: cakepb_check.run_cakepb), TMPDIR (work files; a proof can take GBs).
"""
import sys, os, json, time, subprocess, argparse, tempfile, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cakepb_check import run_cakepb
from failed_check import sha, repeat, exit_code

def find_ext():
    d = os.path.dirname(os.path.abspath(__file__))
    while d != os.path.dirname(d) and not os.path.isdir(os.path.join(d, "Common")): d = os.path.dirname(d)
    return os.path.join(d, "Common", "ext")

def unpack(src, dst):
    """copy or decompress src to dst; returns the exit code and the messages"""
    if not src.endswith((".zst", ".xz")): shutil.copy(src, dst); return 0, ""
    with open(dst, "wb") as out:
        r = subprocess.run(["zstd", "-q", "-d", "-c", src] if src.endswith(".zst") else ["xz", "-dc", src], stdout=out, stderr=subprocess.PIPE)
    return r.returncode, r.stderr.decode(errors="replace")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("opb"); ap.add_argument("proof"); ap.add_argument("--elaborated", action="store_true")
    ap.add_argument("--name", default=None); ap.add_argument("--out", default=None)
    ap.add_argument("--expect-opb-sha256"); ap.add_argument("--expect-raw-sha256"); ap.add_argument("--expect-elab-sha256")
    a = ap.parse_args()
    ext = find_ext()
    VP = os.environ.get("VP", os.path.join(ext, "veripb-bin/bin/veripb"))
    CAKEPB = os.environ.get("CAKEPB", os.path.join(ext, "cakepb/cake_pb"))
    heap = os.environ.get("CAKE_HEAP_MIB", "4000"); stack = os.environ.get("CAKE_STACK_MIB", "1024")
    name = a.name or os.path.basename(a.opb).removesuffix(".opb")
    work = tempfile.mkdtemp(prefix="pb_replay_", dir=os.environ.get("TMPDIR"))
    raw = os.path.join(work, "proof"); elab = os.path.join(work, "proof.elab.pbp"); files = [elab] if a.elaborated else [raw, elab]

    def attempt(t):
        for p in files:
            if os.path.exists(p): os.remove(p)
        rec = {"name": name, "opb_sha256": sha(a.opb)}
        def failed(step, code, text, problem):
            rec["problems"] = [problem]; return rec, (step, code, text or problem), files
        if a.expect_opb_sha256 and rec["opb_sha256"] != a.expect_opb_sha256:
            return failed("the formula", None, "", "the formula is not the one of the receipt")
        code, text = unpack(a.proof, files[0])
        if code != 0: return failed("unpacking the proof", code, text, "the proof file could not be read")
        if not a.elaborated:
            rec["raw_sha256"] = sha(raw)
            if a.expect_raw_sha256 and rec["raw_sha256"] != a.expect_raw_sha256:
                return failed("unpacking the proof", code, text, "the proof is not the one of the receipt")
            t = time.time()
            v = subprocess.run([VP, "--elaborate", elab, a.opb, raw], capture_output=True, text=True); text = v.stdout + v.stderr
            rec.update(veripb="VERIFIED" if "VERIFIED UNSATISFIABLE" in text and os.path.exists(elab) else "FAIL", veripb_seconds=round(time.time() - t, 1))
            if rec["veripb"] != "VERIFIED": return failed("VeriPB", v.returncode, text, "VeriPB did not accept the proof")
        rec["elab_sha256"] = sha(elab)
        if a.expect_elab_sha256 and rec["elab_sha256"] != a.expect_elab_sha256:
            return failed("unpacking the proof", code, "", "the elaborated proof is not the one of the receipt")
        t = time.time()
        ok, text, used_heap, used_stack, runs = run_cakepb(a.opb, elab, heap, stack, cakepb=CAKEPB)
        rec.update(cakepb="CAKEPB_VERIFIED" if ok else "FAIL", cakepb_seconds=round(time.time() - t, 1))
        if runs > 1: rec.update(cakepb_runs=runs, cakepb_heap_mib=used_heap, cakepb_stack_mib=used_stack)
        return (rec, None, files) if ok else failed("CakePB", exit_code(text, None), text, "CakePB did not verify")

    try: rec = repeat(name, attempt)
    finally: shutil.rmtree(work, ignore_errors=True)
    rec.setdefault("name", name)
    rec["status"] = "verified" if rec.get("cakepb") == "CAKEPB_VERIFIED" and "problems" not in rec else "NOT_VERIFIED"
    line = json.dumps(rec)
    print(line)
    if a.out:
        with open(a.out, "a") as f: f.write(line + "\n")
    sys.exit(0 if rec["status"] == "verified" else 1)

if __name__ == "__main__":
    main()
