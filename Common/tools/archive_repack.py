#!/usr/bin/env python3
"""Remove files from an archive volume that is already in a Zenodo draft: only the tar parts that change are
packed again and replaced, and the manifest and the summary are written anew.

  archive_repack.py MANIFEST VOLDIR ID (--tars DIR | LABEL=DIR ...) [--drop REGEX]... [--rename OLD=NEW]...
                    [--remove-file NAME]... [--extra FILE]... [--plan]

MANIFEST   the volume's manifest NAME_manifest.jsonl as it is in the draft (lines label, part, path, bytes, sha256;
           the file of a line is in the part NAME_<label>_part<NN>.tar)
VOLDIR     work folder: the new parts (one at a time), state.jsonl, the new manifest and summary
ID         the Zenodo draft
--tars DIR       the sources are the old tar parts in DIR (the archived bytes themselves)
LABEL=DIR        or: the file LABEL/<rel> of the manifest is DIR/<rel>
--drop REGEX     the files whose path matches are left out (may be repeated)
--rename OLD=NEW the file OLD is stored as NEW
--remove-file N  a file N of the draft outside the tar parts that is deleted (may be repeated)
--extra FILE     a file (a readme, say) uploaded at the end, in place of the draft's file of the same name
--plan           only print what would change

Every file that is packed again is compared with its SHA-256 in the old manifest first; a part whose files are
all kept under their names is not touched.  Parts that become empty are deleted.  A part in VOLDIR/state.jsonl
that the draft holds with the same MD5 is not packed again, so the command can be repeated after an interruption.
Nothing is published.  Uses zenodo_upload.py (token in ~/.zenodo_token).
"""
import sys, os, re, json, hashlib, tarfile, argparse, subprocess, collections

HERE = os.path.dirname(os.path.abspath(__file__))
UPLOAD = os.environ.get("ZENODO_UPLOAD_PY", os.path.join(HERE, "zenodo_upload.py"))


def digest_stream(f, algo):
    h = hashlib.new(algo)
    for b in iter(lambda: f.read(1 << 24), b""):
        h.update(b)
    return h.hexdigest()


def digest(path, algo):
    with open(path, "rb") as f:
        return digest_stream(f, algo)


class Hashing:
    """a file read through it: the bytes read and their SHA-256"""
    def __init__(self, f):
        self.f, self.h, self.n = f, hashlib.sha256(), 0

    def read(self, k=-1):
        b = self.f.read(k); self.h.update(b); self.n += len(b); return b


def zen(*args):
    r = subprocess.run([sys.executable, UPLOAD, *args], capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"zenodo_upload.py {' '.join(args[:2])} failed: {r.stdout[-300:]} {r.stderr[-300:]}")
    return r.stdout


def remote_files(rid):
    return {d["file"]: d["md5"].replace("md5:", "") for d in map(json.loads, filter(None, zen("list", rid).splitlines()))}


def replace(rid, path, remote):
    """put PATH into the draft in place of the file of the same name"""
    name = os.path.basename(path)
    if remote.get(name) == digest(path, "md5"):
        return "already there"
    if name in remote:
        zen("rm", rid, name)
    last = (zen("put", rid, path).strip().splitlines() or [""])[-1]
    if '"match": true' not in last and "already on Zenodo" not in last:
        sys.exit(f"upload of {name}: {last}")
    return "replaced" if name in remote else "added"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manifest"); ap.add_argument("voldir"); ap.add_argument("id"); ap.add_argument("sources", nargs="*")
    ap.add_argument("--tars"); ap.add_argument("--drop", action="append", default=[]); ap.add_argument("--rename", action="append", default=[])
    ap.add_argument("--remove-file", action="append", default=[]); ap.add_argument("--extra", action="append", default=[])
    ap.add_argument("--plan", action="store_true")
    a = ap.parse_args()
    base = os.path.basename(a.manifest)
    assert base.endswith("_manifest.jsonl"), "the manifest is NAME_manifest.jsonl"
    name = base[:-len("_manifest.jsonl")]
    dirs = dict(s.split("=", 1) for s in a.sources)
    if not a.tars and not dirs:
        sys.exit("give the sources: --tars DIR or LABEL=DIR")
    ren = dict(r.split("=", 1) for r in a.rename)
    drops = [re.compile(d) for d in a.drop]
    old = [json.loads(l) for l in open(a.manifest) if l.strip()]
    pname = lambda d: f"{name}_{d['label']}_part{d['part']:02d}.tar"

    new, touched = [], set()
    dropped = collections.Counter(); dbytes = collections.Counter()
    for d in old:
        if any(r.search(d["path"]) for r in drops):
            touched.add(pname(d)); dropped[d["label"]] += 1; dbytes[d["label"]] += d["bytes"]; continue
        e = dict(d)
        if d["path"] in ren:
            e["path"] = ren[d["path"]]; touched.add(pname(d))
        e["_src"] = d["path"]
        new.append(e)
    unused = set(ren) - {d["path"] for d in old}
    if unused:
        sys.exit(f"--rename names files that are not in the manifest: {sorted(unused)}")
    parts = collections.OrderedDict()
    for d in old:
        parts.setdefault(pname(d), [])
    for e in new:
        parts[pname(e)].append(e)
    plan = {"volume": name, "files before": len(old), "files after": len(new),
            "dropped": {k: [dropped[k], dbytes[k]] for k in dropped}, "renamed": len(ren),
            "parts touched": {p: [len(parts[p]), sum(e["bytes"] for e in parts[p])] for p in parts if p in touched},
            "files removed outside the parts": a.remove_file}
    print(json.dumps(plan, indent=1), flush=True)
    if a.plan:
        return

    os.makedirs(a.voldir, exist_ok=True)
    statef = os.path.join(a.voldir, "state.jsonl")
    state = {}
    if os.path.exists(statef):
        for l in open(statef):
            s = json.loads(l); state[s["part"]] = s
    remote = remote_files(a.id)
    for p, files in parts.items():
        if p not in touched:
            continue
        if not files:
            if p in remote:
                zen("rm", a.id, p)
            print(json.dumps({"part": p, "status": "empty: deleted"}), flush=True); continue
        if p in state and remote.get(p) == state[p]["md5"]:
            print(json.dumps({"part": p, "status": "done earlier"}), flush=True); continue
        out = os.path.join(a.voldir, p)
        src_tar = tarfile.open(os.path.join(a.tars, p)) if a.tars else None
        with tarfile.open(out, "w") as tf:
            for e in files:
                if src_tar:
                    f = src_tar.extractfile(src_tar.getmember(e["_src"]))
                else:
                    lab, rel = e["_src"].split("/", 1)
                    f = open(os.path.join(dirs[lab], rel), "rb")
                with f:
                    h = Hashing(f)
                    ti = tarfile.TarInfo(e["path"]); ti.size = e["bytes"]; ti.mode = 0o644
                    tf.addfile(ti, h)
                    if h.n != e["bytes"] or f.read(1) or h.h.hexdigest() != e["sha256"]:
                        sys.exit(f"{e['_src']}: the source is not the archived file (size or SHA-256 differ)")
        if src_tar:
            src_tar.close()
        md5 = digest(out, "md5")
        how = replace(a.id, out, remote); remote[p] = md5
        with open(statef, "a") as f:
            f.write(json.dumps({"part": p, "md5": md5, "bytes": os.path.getsize(out), "files": len(files)}) + "\n")
        print(json.dumps({"part": p, "files": len(files), "bytes": os.path.getsize(out), "status": how}), flush=True)
        os.remove(out)

    man = os.path.join(a.voldir, f"{name}_manifest.jsonl")
    with open(man, "w") as f:
        for e in new:
            f.write(json.dumps({k: v for k, v in e.items() if k != "_src"}) + "\n")
    summ = {}
    for e in new:
        s = summ.setdefault(e["label"], {"files": 0, "bytes": 0, "parts": set()})
        s["files"] += 1; s["bytes"] += e["bytes"]; s["parts"].add(e["part"])
    summ = {k: {"files": v["files"], "bytes": v["bytes"], "parts": len(v["parts"])} for k, v in summ.items()}
    sf = os.path.join(a.voldir, f"{name}_summary.json")
    json.dump(summ, open(sf, "w"), indent=1)
    for p in [man, sf] + a.extra:
        print(json.dumps({"file": os.path.basename(p), "status": replace(a.id, p, remote)}), flush=True)
    for n in a.remove_file:
        if n in remote:
            zen("rm", a.id, n)
        print(json.dumps({"file": n, "status": "deleted from the draft"}), flush=True)
    now = remote_files(a.id)
    want = {p for p, fs in parts.items() if fs}
    missing = [p for p in want if p not in now] + [n for n in a.remove_file if n in now]
    if missing:
        sys.exit("the draft is not as planned: " + ", ".join(missing))
    print(json.dumps({"volume": name, "done": True, "files": len(new), "draft files": len(now)}), flush=True)


if __name__ == "__main__":
    main()
