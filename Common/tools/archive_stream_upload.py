#!/usr/bin/env python3
"""Pack directories into the tar parts of one Zenodo volume and upload every part as soon as it is written.

  archive_stream_upload.py VOLDIR NAME ID [--part-gb 2] [--volume-gb 49] [--natural] [--extra FILE]... LABEL=DIR [LABEL=DIR ...]

The parts are NAME_LABEL_partNN.tar (NAME_partNN.tar when there is only one LABEL) with the paths LABEL/<path below
DIR>, the list of files NAME_manifest.jsonl (one line per file: label, tar, path, bytes, sha256) and the totals
NAME_summary.json (the layout of the proof archives: Common/tools/README.md).  Only one part is on the local disk at a
time: a part is packed,
uploaded into the Zenodo draft ID with zenodo_upload.py (which compares Zenodo's MD5 with ours), and deleted.  For a
volume that is larger than the free disk.  Nothing is published.

VOLDIR/state.jsonl gets one line per uploaded part (name, md5, bytes, the manifest lines of its files).  A part that
is in the state and in the draft with the same MD5 is not packed again, so the command can be repeated after an
interruption.  The sources must not change in between: their number and total size are compared with the first run
(VOLDIR/plan.json).  At the end the manifest and the summary are written and uploaded, together with the EXTRA
files (a readme, say).

--natural packs the files of a directory in the order of the numbers in their names (2.x before 10.x), so that
part 01 holds the first files of a numbered family; without it the order is that of the path strings.
"""
import sys, os, re, json, hashlib, tarfile, argparse, subprocess, time

HERE = os.path.dirname(os.path.abspath(__file__))
UPLOAD = os.environ.get("ZENODO_UPLOAD_PY", os.path.join(HERE, "zenodo_upload.py"))   # another uploader: for tests


def natkey(s):
    """the numbers inside a path count by their value"""
    return [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", s)]


def digest(path, algo):
    h = hashlib.new(algo)
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 24), b""):
            h.update(b)
    return h.hexdigest()


def remote_files(rid):
    """name -> md5 of the files which the draft holds"""
    out = subprocess.run([sys.executable, UPLOAD, "list", rid], capture_output=True, text=True, check=True).stdout
    return {d["file"]: d["md5"].replace("md5:", "") for d in map(json.loads, filter(None, out.splitlines()))}


def upload(rid, path):
    r = subprocess.run([sys.executable, UPLOAD, "put", rid, path], capture_output=True, text=True)
    last = (r.stdout.strip().splitlines() or [""])[-1]
    if r.returncode != 0:
        sys.exit(f"upload of {os.path.basename(path)} failed: {last} {r.stderr[-300:]}")
    return last


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("voldir"); ap.add_argument("name"); ap.add_argument("id"); ap.add_argument("items", nargs="+")
    ap.add_argument("--part-gb", type=float, default=2); ap.add_argument("--volume-gb", type=float, default=49)   # Zenodo: 50 GB per record
    ap.add_argument("--extra", action="append", default=[]); ap.add_argument("--natural", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.voldir, exist_ok=True)

    # the plan: which file goes into which part
    plimit = a.part_gb * 1e9
    parts = []                                    # (part file name, label, part number, [(path, rel, bytes)])
    totals = {}
    one = len({it.split("=", 1)[0] for it in a.items}) == 1
    for it in a.items:
        label, d = it.split("=", 1); d = os.path.abspath(d)
        files = sorted((os.path.join(r, f) for r, _, fs in os.walk(d) for f in fs), key=natkey if a.natural else None)
        part, psize, cur = 0, 0, None
        for p in files:
            b = os.path.getsize(p)
            if cur is None or (psize and psize + b > plimit):
                part += 1; psize = 0; cur = []
                parts.append((f"{a.name}_part{part:02d}.tar" if one else f"{a.name}_{label}_part{part:02d}.tar", label, part, cur))
            cur.append((p, os.path.join(label, os.path.relpath(p, d)), b)); psize += b
        totals[label] = {"files": len(files), "bytes": sum(os.path.getsize(p) for p in files), "parts": part}
    total = sum(t["bytes"] for t in totals.values())
    if total > a.volume_gb * 1e9:
        sys.exit(f"{total / 1e9:.1f} GB exceed the volume limit of {a.volume_gb} GB: split the labels over two volumes")
    planfile = os.path.join(a.voldir, "plan.json")
    if os.path.exists(planfile):
        if json.load(open(planfile)) != totals:
            sys.exit(f"the sources changed since the first run (see {planfile}); start again in an empty VOLDIR")
    else:
        json.dump(totals, open(planfile, "w"), indent=1)

    statefile = os.path.join(a.voldir, "state.jsonl")
    state = {}
    if os.path.exists(statefile):
        for line in open(statefile):
            d = json.loads(line); state[d["part"]] = d
    remote = remote_files(a.id)
    print(json.dumps({"volume": a.name, "parts": len(parts), "bytes": total, "draft": a.id,
                      "parts already uploaded": sum(1 for n, *_ in parts if n in state and remote.get(n) == state[n]["md5"])}), flush=True)

    for name, label, part, files in parts:
        if name in state and remote.get(name) == state[name]["md5"]:
            continue
        t0 = time.time(); path = os.path.join(a.voldir, name); lines = []
        with tarfile.open(path, "w") as tf:
            for p, rel, b in files:
                lines.append({"label": label, "tar": name, "part": part, "path": rel, "bytes": b, "sha256": digest(p, "sha256")})
                tf.add(p, arcname=rel)
        entry = {"part": name, "md5": digest(path, "md5"), "bytes": os.path.getsize(path), "files": lines}
        t1 = time.time(); upload(a.id, path); t2 = time.time()
        with open(statefile, "a") as f:
            f.write(json.dumps(entry) + "\n")
        state[name] = entry; os.remove(path)
        print(json.dumps({"part": name, "bytes": entry["bytes"], "md5": entry["md5"], "files": len(lines),
                          "pack s": round(t1 - t0), "upload s": round(t2 - t1),
                          "MB/s": round(entry["bytes"] / 1e6 / max(t2 - t1, 1), 1)}), flush=True)

    man = os.path.join(a.voldir, f"{a.name}_manifest.jsonl")
    with open(man, "w") as f:
        for name, *_ in parts:
            for line in state[name]["files"]:
                f.write(json.dumps(line) + "\n")
    summ = os.path.join(a.voldir, f"{a.name}_summary.json")
    json.dump(totals, open(summ, "w"), indent=1)
    for p in [man, summ] + a.extra:
        print(upload(a.id, p), flush=True)
    files_now = remote_files(a.id)
    missing = [n for n, *_ in parts if files_now.get(n) != state[n]["md5"]]
    if missing:
        sys.exit("not in the draft with the right MD5: " + ", ".join(missing))
    print(json.dumps({"volume": a.name, "done": True, "parts": len(parts), "bytes": total,
                      "files in the draft": len(files_now)}), flush=True)


if __name__ == "__main__":
    main()
