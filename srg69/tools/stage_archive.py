#!/usr/bin/env python3
"""Stage the proof archive of the project (one Zenodo record, in the layout of Common/tools/README.md) in a local
folder.  Nothing is uploaded: the folder is what an upload would send, and option A reads it in place of
Zenodo (tools/referee.sh download, with ARCHIVE_SOURCE=OUTDIR).

  stage_archive.py OUTDIR NAME LABEL=DIR [LABEL=DIR ...] [--part-gb 2] [--sample K]

Writes into OUTDIR (which must be empty or missing):
  NAME_LABEL_partNN.tar   plain tar parts of at most --part-gb GB (NAME_partNN.tar when there is one label); the
                          paths inside are LABEL/<path below DIR>; the members have fixed owner and time, and the files
                          go in the order of their paths, so the same files give the same bytes
  NAME_manifest.jsonl     one line per file of the tar parts: label, tar, part, path, bytes, sha256 (the format of
                          Common/tools/archive_stream_upload.py, which Common/tools/archive_parts.py reads)
  NAME_summary.json       totals per label
  NAME_README.txt         what the record holds and how it is checked
The last line printed is a one-line summary.  Only the Python standard library is used.
"""
import argparse, hashlib, json, os, sys, tarfile

README = """{title}

What this is
  Part of the machine-checked proof that there is no strongly regular graph with parameters (69, 20, 7, 5)
  (A. Kovaľ's theorem; project {name} of the repository SRG_Aut).  The main theorem
  KovalSRG69.not_isSRGWith_69_20_7_5 (lean/KovalSRG69/Main.lean) has two hypotheses, each saying that formulas
  which Lean prints are unsatisfiable:
      hpb    186 pseudo-Boolean formulas, the list pbFormulas             verified by CakePB
      hcnf   6 formulas in conjunctive normal form, the list cnfFormulas  verified by cake_lpr
  The formulas of hpb exclude the designs of octads (Brouwer and Calderbank), those of hcnf the six Gram classes of
  the surviving pools of Kovaľ's Section 8.
  This record holds the proofs behind the verdicts, and the generated Lean files of the catalogue of Borcherds'
  665 odd unimodular lattices of rank 25 (Kovaľ's Sections 7 and 8), which the Lean kernel checks.{sample}

Files
  {name}_lean_partNN.tar        lean/KovalSRG69/Catalogue/...lean.zst: the generated Lean files (zstd), {nlean} files,
                               which unpack into the Lean project; lean/receipts/generated.sha256: the SHA-256 of
                               each unpacked file
  {name}_octads_partNN.tar      octads/proofs/NAME.pbp.zst: the proof which RoundingSat wrote for the formula NAME
                               (zstd), {noct} proofs; octads/receipts/octads.receipts.jsonl: one receipt per proof
                               (SHA-256 of the formula, of the proof and of the proof elaborated by VeriPB, the
                               verdicts of VeriPB and of CakePB).  NAME is compS, compO_r (r < 5) or case_i (i < 180),
                               the formula NAME.opb which the compiled Lean program octadsopb prints
  {name}_pools_partNN.tar       pools/proofs/NAME.lrat.zst: the LRAT proof which CaDiCaL wrote for the formula NAME
                               (zstd), {npool} proofs; pools/receipts/pools.receipts.jsonl: one receipt per proof.
                               NAME is p004, p010, p063, p072, p187 or p434, the formula NAME.cnf which the compiled
                               Lean program poolscnf prints
  {name}_manifest.jsonl         one line per file of the tar parts: label, tar, path, bytes, sha256
  {name}_summary.json           totals per label
  The tar parts unpack into the folder {name}/artifact/{name} of the repository.

How to check
  The repository has one command for it, which fetches this record, compiles the Lean proof with these files, lets
  Lean print every formula and lets the verified checkers check every proof:
      ./referee.sh {name} download
  By hand: the SHA-256 of the files against the manifest; Lean prints the formulas (lake exe octadsopb DIR,
  lake exe poolscnf DIR); for hpb VeriPB --elaborate, then CakePB on the elaborated proof; for hcnf cake_lpr on the
  formula and the LRAT proof.  Details: REFEREE.md of the repository, section srg(69,20,7,5).
"""


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 24), b""):
            h.update(b)
    return h.hexdigest()


def fixed(ti):
    """the same member header for the same file: no owner, no time"""
    ti.uid = ti.gid = 0; ti.uname = ti.gname = ""; ti.mtime = 0
    ti.mode = 0o644 if ti.isfile() else 0o755
    return ti


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir"); ap.add_argument("name"); ap.add_argument("items", nargs="+")
    ap.add_argument("--part-gb", type=float, default=2); ap.add_argument("--sample", type=int, default=0)
    a = ap.parse_args()
    if os.path.isdir(a.outdir) and os.listdir(a.outdir):
        sys.exit(f"{a.outdir} is not empty")
    os.makedirs(a.outdir, exist_ok=True)
    one = len(a.items) == 1
    plimit = a.part_gb * 1e9
    manifest, totals = [], {}
    for it in a.items:
        label, d = it.split("=", 1); d = os.path.abspath(d)
        files = sorted(os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) for f in fs)
        part, psize, tf, tname = 0, 0, None, None
        for rel in files:
            p = os.path.join(d, rel); b = os.path.getsize(p)
            if tf is None or (psize and psize + b > plimit):
                if tf is not None: tf.close()
                part += 1; psize = 0
                tname = f"{a.name}_part{part:02d}.tar" if one else f"{a.name}_{label}_part{part:02d}.tar"
                tf = tarfile.open(os.path.join(a.outdir, tname), "w", format=tarfile.GNU_FORMAT)
            arc = os.path.join(label, rel)
            tf.add(p, arcname=arc, filter=fixed)
            manifest.append({"label": label, "tar": tname, "part": part, "path": arc, "bytes": b, "sha256": digest(p)})
            psize += b
        if tf is not None: tf.close()
        totals[label] = {"files": len(files), "bytes": sum(os.path.getsize(os.path.join(d, r)) for r in files), "parts": part}
    with open(os.path.join(a.outdir, f"{a.name}_manifest.jsonl"), "w") as f:
        for line in manifest: f.write(json.dumps(line) + "\n")
    with open(os.path.join(a.outdir, f"{a.name}_summary.json"), "w") as f:
        json.dump(totals, f, indent=1)
    count = lambda lab, pre: sum(1 for m in manifest if m["label"] == lab and m["path"].startswith(lab + "/" + pre))
    title = f"{a.name.upper()} proof archive: srg(69,20,7,5) does not exist (Kovaľ): the generated Lean files of the catalogue and the proofs of the formulas"
    sample = f"\n  TRIAL ARCHIVE: made from a trial run (--sample {a.sample}), only part of the files." if a.sample else ""
    with open(os.path.join(a.outdir, f"{a.name}_README.txt"), "w") as f:
        f.write(README.format(title=title, name=a.name, sample=sample, nlean=count("lean", "KovalSRG69/"),
                              noct=count("octads", "proofs/"), npool=count("pools", "proofs/")))
    total = sum(t["bytes"] for t in totals.values()); nparts = sum(t["parts"] for t in totals.values())
    print(json.dumps(totals))
    print(f"{len(manifest)} files, {nparts} tar parts, {total / 1e9:.2f} GB in {a.outdir}")


if __name__ == "__main__":
    main()
