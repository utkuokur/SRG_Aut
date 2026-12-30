#!/usr/bin/env python3
"""Read the manifest of an archive volume (the file NAME_manifest.jsonl which archive_stream_upload.py writes).

  archive_parts.py MANIFEST DEST missing [--first K] [--label L ...]
      the names of the tar parts which hold a file that is not in DEST yet (or has another size), one per line
  archive_parts.py MANIFEST DEST sums    [--first K] [--label L ...]
      the files in the format of `sha256sum -c` (paths relative to DEST)

A line of the manifest is {"label", "tar", "part", "path", "bytes", "sha256"}; the file of the line is in the tar
part "tar" (older manifests without it: NAME_<label>_part<NN>.tar) and is unpacked to DEST/<path>.
--label L   only the files of this label (may be repeated)
--regex RE  only the files whose path matches RE (may be repeated: a file matching one of them)
--first K   of the files whose name starts with a number (0.lrat.zst, 1.lrat.zst, ...) only those below K;
            files with other names are kept.  This is the selection of a trial run.
Only the Python standard library is used.
"""
import sys, os, re, json, argparse


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manifest"); ap.add_argument("dest"); ap.add_argument("what", choices=["missing", "sums"])
    ap.add_argument("--first", type=int); ap.add_argument("--label", action="append"); ap.add_argument("--regex", action="append")
    a = ap.parse_args()
    name = os.path.basename(a.manifest)
    if not name.endswith("_manifest.jsonl"):
        sys.exit(f"{a.manifest}: the name of a manifest ends in _manifest.jsonl")
    name = name[:-len("_manifest.jsonl")]
    parts = []
    for line in open(a.manifest):
        d = json.loads(line)
        if a.label and d["label"] not in a.label:
            continue
        if a.regex and not any(re.search(r, d["path"]) for r in a.regex):
            continue
        m = re.match(r"(\d+)\.", os.path.basename(d["path"]))
        if a.first is not None and m and int(m.group(1)) >= a.first:
            continue
        if a.what == "sums":
            print(f"{d['sha256']}  {d['path']}")
            continue
        p = os.path.join(a.dest, d["path"])
        if not (os.path.isfile(p) and os.path.getsize(p) == d["bytes"]):
            part = d.get("tar") or f"{name}_{d['label']}_part{d['part']:02d}.tar"    # older manifests have no "tar"
            if part not in parts:
                parts.append(part)
    if a.what == "missing":
        for p in parts:
            print(p)


if __name__ == "__main__":
    main()
