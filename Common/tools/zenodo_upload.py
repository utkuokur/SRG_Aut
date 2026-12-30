#!/usr/bin/env python3
"""Upload files to a private Zenodo draft (nothing is published) and check Zenodo's MD5 against ours.

  zenodo_upload.py new  [--title TITLE]                    create an empty draft, print its id
  zenodo_upload.py put  ID FILE [FILE ...]                 upload files into draft ID (files already there with the same MD5 are skipped)
  zenodo_upload.py list ID                                 list the draft's files with checksums
  zenodo_upload.py newversion ID                           open a draft for a new version of the published record ID, print its id
  zenodo_upload.py rm ID NAME [NAME ...]                   remove files from draft ID (e.g. files carried over from the old version)

The token is read from ~/.zenodo_token (one line; keep it `chmod 600`), never from the command line.
ZENODO_URL selects the server (default https://zenodo.org; https://sandbox.zenodo.org for tests).
Limits of a record: 50 GB and 100 files (larger quota on request to Zenodo).
"""
import sys, os, json, hashlib, argparse, time
import requests
import urllib3.util.connection as _uc, socket as _socket
if os.environ.get("ZENODO_IPV6") != "1":      # IPv4 only: some networks assign IPv6 addresses but do not route them
    _uc.allowed_gai_family = lambda: _socket.AF_INET

URL = os.environ.get("ZENODO_URL", "https://zenodo.org").rstrip("/")

def token():
    p = os.path.expanduser("~/.zenodo_token")
    if oct(os.stat(p).st_mode & 0o077) != "0o0":
        sys.exit(f"{p} is readable by others: chmod 600 {p}")
    return open(p).read().strip()

def H():
    return {"Authorization": f"Bearer {token()}"}

def md5(p):
    h = hashlib.md5()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 24), b""): h.update(b)
    return h.hexdigest()

def draft(i):
    r = requests.get(f"{URL}/api/deposit/depositions/{i}", headers=H()); r.raise_for_status(); return r.json()

# the authors of every record (as in README.md): Joshua Cooper, Utku Okur
CREATORS = [{"name": "Cooper, Joshua", "affiliation": "University of South Carolina", "orcid": "0000-0001-5187-1322"},
            {"name": "Okur, Utku", "affiliation": "TU Bergakademie Freiberg", "orcid": "0000-0002-9196-1127"}]


def main():
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest="cmd", required=True)
    n = sub.add_parser("new"); n.add_argument("--title", default="SRG_Aut proof archive (draft)")
    p = sub.add_parser("put"); p.add_argument("id"); p.add_argument("files", nargs="+")
    l = sub.add_parser("list"); l.add_argument("id")
    v = sub.add_parser("newversion"); v.add_argument("id")
    m = sub.add_parser("rm"); m.add_argument("id"); m.add_argument("names", nargs="+")
    a = ap.parse_args()
    if a.cmd == "new":
        r = requests.post(f"{URL}/api/deposit/depositions", headers=H(), json={}); r.raise_for_status(); d = r.json()
        meta = {"metadata": {"title": a.title, "upload_type": "dataset", "description": a.title,
                             "creators": CREATORS, "access_right": "restricted",
                             "access_conditions": "Available to referees on request."}}
        requests.put(f"{URL}/api/deposit/depositions/{d['id']}", headers=H(), json=meta).raise_for_status()
        print(json.dumps({"id": d["id"], "bucket": d["links"]["bucket"], "state": "draft (unpublished)"}))
    elif a.cmd == "put":
        d = draft(a.id); bucket = d["links"]["bucket"]
        have = {f["filename"]: f["checksum"].replace("md5:", "") for f in d.get("files", [])}
        for f in a.files:
            name = os.path.basename(f); local = md5(f)
            if have.get(name) == local:
                print(json.dumps({"file": name, "bytes": os.path.getsize(f), "md5": local, "status": "already on Zenodo, skipped"}), flush=True); continue
            remote = None
            for attempt in range(1, 9):                      # the link to Zenodo breaks now and then: retry the file
                try:
                    with open(f, "rb") as fh:
                        r = requests.put(f"{bucket}/{name}", headers=H(), data=fh, timeout=(60, 1800))
                    r.raise_for_status(); remote = r.json().get("checksum", "").replace("md5:", ""); break
                except (requests.exceptions.RequestException, OSError, ValueError) as e:
                    print(json.dumps({"file": name, "attempt": attempt, "error": str(e)[-200:]}), flush=True)
                    time.sleep(min(60 * attempt, 600))
                    try:        # did it arrive although the answer was lost?  (this check may fail too: then just retry)
                        have_now = {x["filename"]: x["checksum"].replace("md5:", "") for x in draft(a.id).get("files", [])}
                        if have_now.get(name) == local: remote = local; break
                    except (requests.exceptions.RequestException, OSError, ValueError): pass
            if remote is None: sys.exit(f"gave up on {name} after 8 attempts")
            print(json.dumps({"file": name, "bytes": os.path.getsize(f), "md5": local, "zenodo_md5": remote,
                              "match": local == remote}), flush=True)
            if local != remote: sys.exit(f"checksum mismatch for {name}")
    elif a.cmd == "newversion":
        r = requests.post(f"{URL}/api/deposit/depositions/{a.id}/actions/newversion", headers=H()); r.raise_for_status()
        latest = r.json()["links"]["latest_draft"]
        d = requests.get(latest, headers=H()); d.raise_for_status(); d = d.json()
        print(json.dumps({"id": d["id"], "state": "draft of a new version (unpublished)",
                          "files carried over": [f["filename"] for f in d.get("files", [])]}))
    elif a.cmd == "rm":
        ids = {f["filename"]: f["id"] for f in draft(a.id).get("files", [])}
        for name in a.names:
            if name not in ids: print(json.dumps({"file": name, "status": "not in the draft"})); continue
            requests.delete(f"{URL}/api/deposit/depositions/{a.id}/files/{ids[name]}", headers=H()).raise_for_status()
            print(json.dumps({"file": name, "status": "removed from the draft"}))
    else:
        for f in draft(a.id).get("files", []):
            print(json.dumps({"file": f["filename"], "bytes": f["filesize"], "md5": f["checksum"]}))

if __name__ == "__main__":
    main()
