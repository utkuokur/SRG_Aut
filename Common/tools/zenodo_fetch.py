#!/usr/bin/env python3
"""Download the files of one Zenodo record into a folder and compare them with Zenodo's checksums.

  zenodo_fetch.py ID OUTDIR [--only NAME ...]

Works for a published record without any account.  For a record that is not published yet (a draft of the
authors) the token in ~/.zenodo_token is used.  Files that are already in OUTDIR with the right MD5 are not
downloaded again, so the command can be repeated after an interruption.  A request that fails for a passing
reason (a server error such as 504, a broken connection, a file that arrives incomplete) is tried again, up to
ZENODO_TRIES times (default 6) with growing pauses.  OUTDIR/verified.json is written when every file is there
and intact.  Only the Python standard library is used.
"""
import sys, os, json, time, socket, hashlib, argparse, http.client, urllib.request, urllib.error

URL = os.environ.get("ZENODO_URL", "https://zenodo.org")
TRIES = int(os.environ.get("ZENODO_TRIES", "6"))

def md5(path):
    h = hashlib.md5()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 24), b""): h.update(b)
    return h.hexdigest()

def get(url, token=None):
    req = urllib.request.Request(url, headers={"Authorization": "Bearer " + token} if token else {})
    return urllib.request.urlopen(req, timeout=120)

def passing(e):
    """an error after which the same request may succeed: server errors, rate limits, broken or slow connections"""
    if isinstance(e, urllib.error.HTTPError): return e.code >= 500 or e.code == 429
    return isinstance(e, (urllib.error.URLError, http.client.HTTPException, ConnectionError, TimeoutError, socket.timeout))

def pause(what, t):
    print(f"{what}; trying again ({t + 1} of {TRIES})", file=sys.stderr, flush=True)
    time.sleep(30 * t)

def get_json(url, token):
    for t in range(1, TRIES + 1):
        try:
            with get(url, token) as r: return json.load(r)
        except Exception as e:
            if not passing(e) or t == TRIES: raise
            pause(f"{url}: {e}", t)

def download(url, token, dest, size, want):
    """dest with the right size and MD5, after at most TRIES attempts; False if it never arrives intact"""
    for t in range(1, TRIES + 1):
        try:
            with get(url, token) as r, open(dest + ".part", "wb") as o:
                for b in iter(lambda: r.read(1 << 24), b""): o.write(b)
            if os.path.getsize(dest + ".part") == size and md5(dest + ".part") == want:
                os.replace(dest + ".part", dest); return True
            problem = "arrived damaged"
        except Exception as e:
            if not passing(e): raise
            problem = str(e)
        if t < TRIES: pause(f"{os.path.basename(dest)}: {problem}", t)
    return False

def listing(rid, token):
    """[(name, url, md5, size)] from the public record, else from the authors' draft"""
    try:
        d = get_json(f"{URL}/api/records/{rid}", token)
        fs = d.get("files") or []
        if fs: return [(f["key"], f["links"]["self"], f["checksum"].split(":")[-1], f["size"]) for f in fs]
    except urllib.error.HTTPError:
        pass
    if not token: sys.exit(f"record {rid} is not public (yet) and there is no token in ~/.zenodo_token")
    try: fs = get_json(f"{URL}/api/records/{rid}/files", token).get("entries") or []
    except urllib.error.HTTPError: fs = []
    if fs: return [(f["key"], f"{URL}/api/records/{rid}/files/{f['key']}/content", f["checksum"].split(":")[-1], f["size"]) for f in fs]
    fs = get_json(f"{URL}/api/deposit/depositions/{rid}/files", token)
    return [(f["filename"], f["links"]["download"], f["checksum"], f["filesize"]) for f in fs]

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("id"); ap.add_argument("out"); ap.add_argument("--only", nargs="*")
    a = ap.parse_args()
    tf = os.path.expanduser("~/.zenodo_token"); token = open(tf).read().strip() if os.path.exists(tf) else None
    os.makedirs(a.out, exist_ok=True)
    files = listing(a.id, token)
    if a.only: files = [f for f in files if f[0] in a.only]
    bad = []
    for name, url, want, size in files:
        dest = os.path.join(a.out, name)
        if not (os.path.exists(dest) and os.path.getsize(dest) == size and md5(dest) == want):
            print(f"downloading {name} ({size / 1e6:.0f} MB)", flush=True)
            if not download(url, token, dest, size, want): bad.append(name)
    if bad: sys.exit(f"not intact after {TRIES} attempts: " + ", ".join(bad))
    if not a.only: json.dump({"record": a.id, "files": len(files), "bytes": sum(f[3] for f in files)}, open(os.path.join(a.out, "verified.json"), "w"))
    print(f"record {a.id}: {len(files)} files intact in {a.out}")

if __name__ == "__main__":
    main()
