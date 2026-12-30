#!/usr/bin/env python3
"""The index record: one small Zenodo record that lists all proof archives of this repository.

  zenodo_index.py build OUTDIR [--index ID]   write OUTDIR/SRG_Aut_README.txt and OUTDIR/SRG_Aut_records.json from
                                              what Zenodo holds now (titles, DOIs, files, sizes, MD5)
  zenodo_index.py link ID                     link the index draft ID and the archives in both directions:
                                              "has part" on the index (exactly the archives of the list: a record
                                              that left the list loses its link), "is part of" on every archive
                                              which is still a draft (a published record is left alone and reported)
  zenodo_index.py meta ID [ID ...]            title and description of the drafts from the readme each of them holds
                                              (the one file NAME_README.txt): the title is its first paragraph, the
                                              description its section "What this is"; a published record is left alone

The proof archives are too large for one record (50 GB per record), so they are spread over the records listed in
RECORDS below; the paper and the readme cite the index only.
Nothing is published by this script.  The token is read from ~/.zenodo_token, as in zenodo_upload.py.  Upload the
two files with zenodo_upload.py put ID FILES.
"""
import sys, os, re, json, html, argparse
import requests
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zenodo_upload import URL, H, draft

REPO = "https://github.com/utkuokur/SRG_Aut"

# record number, project folder, graph, what the record holds: from zenodo_records.tsv (one list for all tools)
RECORDS = [(int(r), proj, graph, what) for r, proj, _name, graph, what in
           (l.rstrip("\n").split("\t") for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "zenodo_records.tsv"))
            if l.strip() and not l.startswith("#"))]

HEAD = """SRG_Aut: index of the proof archives for srg(69,20,7,5) and srg(88,27,6,9)

What this is
  The entry point to the proof archives of the project SRG_Aut: machine-checked proofs of three statements on
  strongly regular graphs.
      srg(69,20,7,5)    there is no such graph (Kovaľ's theorem)
      srg(88,27,6,9)    neither 5 nor 11 divides the order of the automorphism group
  The proofs are developments in the proof assistant Lean 4, in the repository
      %(repo)s
  Their final theorems have hypotheses of one kind only: "this formula, which Lean prints, is unsatisfiable".
  Solvers found proofs of unsatisfiability, and the formally verified checkers cake_lpr (for formulas in conjunctive
  normal form) and CakePB (for pseudo-Boolean formulas) accepted every one of them.  The prime 11 for
  srg(88,27,6,9) is proved inside Lean and has no archive.
  The solver proofs take %(total).0f GB.  A Zenodo record holds 50 GB, so they are spread over the %(n)d records
  listed below.  This record holds no proof.  It says where everything is.

The records
"""

TAIL = """
How to use them
  The repository has one command per project.  It fetches the records of the project, lets Lean print every
  formula, compares the checksums of formula and proof with the receipts of the authors' run, and lets the
  verified checker check every proof:
      ./referee.sh srg69 download
      ./referee.sh srg88o5o11 download
  With "regenerate" in the place of "download", every formula is solved again and no archive is needed.
  The guide REFEREE.md at the top of the repository describes both ways, their costs and the single steps.
  The readme or the manifest of a record lists its files.

Files of this record
  SRG_Aut_README.txt      this file
  SRG_Aut_records.json    the same list for programs: for every record its DOI, state and content, and the name,
                          size and MD5 of each of its files
"""


def info(rid):
    d = draft(rid); m = d.get("metadata", {})
    files = [{"name": f["filename"], "bytes": f["filesize"], "md5": f["checksum"].replace("md5:", "")}
             for f in sorted(d.get("files", []), key=lambda f: f["filename"])]
    return {"record": rid, "doi": (m.get("prereserve_doi") or {}).get("doi") or d.get("doi") or f"10.5281/zenodo.{rid}",
            "published": bool(d.get("submitted")), "title": m.get("title"),
            "bytes": sum(f["bytes"] for f in files), "files": files}


def build(out, index):
    os.makedirs(out, exist_ok=True)
    rows = []
    for rid, proj, graph, what in RECORDS:
        r = info(rid); r.update(project=proj, statement=graph, content=what); rows.append(r)
    total = sum(r["bytes"] for r in rows) / 1e9
    text = HEAD % {"repo": REPO, "total": total, "n": len(rows)}
    last = None
    for r in rows:
        if r["statement"] != last:
            last = r["statement"]; text += f"\n  {last}   (folder {r['project']} of the repository)\n"
        nf = len(r["files"])
        size = f"{r['bytes'] / 1e9:.1f} GB in {nf} file{'s' if nf != 1 else ''}" if nf else "not uploaded yet"
        text += f"    {r['doi']:<26} {size}\n"
        words, line = r["content"].split(), "        "
        for w in words:
            if len(line) + len(w) > 112:
                text += line.rstrip() + "\n"; line = "        "
            line += w + " "
        text += line.rstrip() + "\n"
    text += TAIL
    open(os.path.join(out, "SRG_Aut_README.txt"), "w").write(text)
    doc = {"index": (f"10.5281/zenodo.{index}" if index else None), "repository": REPO, "records": rows}
    json.dump(doc, open(os.path.join(out, "SRG_Aut_records.json"), "w"), indent=1)
    print(json.dumps({"records": len(rows), "GB": round(total, 1), "published": sum(r["published"] for r in rows),
                      "empty": [r["record"] for r in rows if not r["files"]]}))


def update(rid, change, may_change=()):
    """sends the metadata of the draft rid back to Zenodo with change(metadata) applied; the fields title,
    description, creators, access_right, upload_type, publication_date outside may_change must come back unchanged"""
    old = draft(rid)["metadata"]
    m = {k: v for k, v in old.items() if v is not None and k not in ("prereserve_doi", "doi")}
    if m.get("access_right") == "restricted" and not m.get("access_conditions"):
        m["access_conditions"] = "Available to referees on request."
    change(m)
    r = requests.put(f"{URL}/api/deposit/depositions/{rid}", headers=H(), json={"metadata": m})
    if r.status_code >= 400:
        sys.exit(f"record {rid}: Zenodo refused the change ({r.status_code}): {r.text[:300]}")
    new = draft(rid)["metadata"]
    changed = [k for k in ("title", "description", "creators", "access_right", "upload_type", "publication_date")
               if k not in may_change and old.get(k) != new.get(k)]
    if changed:
        sys.exit(f"record {rid}: these fields changed although they were sent back unchanged: {changed}")
    return new


def add_related(rid, rels, exact=None):
    """adds related identifiers to the draft rid; with exact=RELATION the identifiers of that relation become exactly
    those of rels (the others of that relation are removed); every other field of the metadata is sent back unchanged"""
    def change(m):
        have = list(m.get("related_identifiers") or [])
        if exact:
            keep = {r["identifier"] for r in rels if r["relation"] == exact}
            have = [x for x in have if x.get("relation") != exact or x.get("identifier") in keep]
        for r in rels:
            if not any(x.get("identifier") == r["identifier"] and x.get("relation") == r["relation"] for x in have):
                have.append(r)
        m["related_identifiers"] = have
    return len(update(rid, change).get("related_identifiers") or [])


def from_readme(text):
    """title and description (HTML) of a record from its readme: the title is the first paragraph; the description
    is the section "What this is": prose lines (indent 2) become paragraphs, the rows of a table (indent 6, columns
    separated by two spaces or more) a list, a row of one column (a link) ends the paragraph before it"""
    lines = text.split("\n")
    title = " ".join(l.strip() for l in lines[:lines.index("")])
    i = lines.index("What this is") + 1
    body = lines[i:lines.index("", i)]
    out, prose, items = [], [], []
    def flush_prose():
        if prose: out.append("<p>" + " ".join(prose) + "</p>"); prose.clear()
    def flush_items():
        if items: out.append("<ul>" + "".join(f"<li>{x}</li>" for x in items) + "</ul>"); items.clear()
    for l in body:
        cells = re.split(r"\s{2,}", l.strip())
        if l.startswith("      ") and len(cells) > 1:
            flush_prose()
            c = [html.escape(x) for x in cells]
            items.append(f"<code>{c[0]}</code> ({c[1]}): {c[2]}" if len(c) == 3 else f"{c[0]}: {' '.join(c[1:])}")
        else:
            flush_items()
            w = l.strip()
            if w.startswith("http"):            # a link on a line of its own ends its paragraph
                prose.append(f'<a href="{html.escape(w)}">{html.escape(w)}</a>'); flush_prose()
            else:
                prose.append(html.escape(w))
    flush_prose(); flush_items()
    return title, "".join(out)


def readme_of(rid):
    d = draft(rid)
    rd = [f for f in d.get("files", []) if f["filename"].endswith("_README.txt")]
    if len(rd) != 1:
        sys.exit(f"record {rid}: {len(rd)} files *_README.txt, not one")
    r = requests.get(rd[0]["links"]["download"], headers=H()); r.raise_for_status()
    return d, rd[0]["filename"], r.content.decode()


def meta(ids):
    for rid in ids:
        d, name, text = readme_of(rid)
        if d.get("submitted"):
            print(json.dumps({"record": rid, "skipped": "published: its public page is not changed by this script"}))
            continue
        title, desc = from_readme(text)
        desc += f"<p>The files of this record and how to check them: {html.escape(name)}.</p>"
        def change(m):
            m["title"] = title; m["description"] = desc
        new = update(rid, change, may_change=("title", "description"))
        plain = lambda s: re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", s or ""))).strip()
        same = new.get("title") == title and plain(new.get("description")) == plain(desc)
        print(json.dumps({"record": rid, "title": new.get("title"), "description_as_sent": same}), flush=True)
        if not same:
            sys.exit(f"record {rid}: Zenodo holds another title or description than the one sent")


def link(index):
    rows = [(rid, bool(draft(rid).get("submitted"))) for rid, *_ in RECORDS]
    parts = [{"identifier": f"10.5281/zenodo.{rid}", "relation": "hasPart", "resource_type": "dataset", "scheme": "doi"}
             for rid, _ in rows]
    n = add_related(index, parts, exact="hasPart")
    print(json.dumps({"index": index, "related identifiers": n}))
    back = [{"identifier": f"10.5281/zenodo.{index}", "relation": "isPartOf", "resource_type": "dataset", "scheme": "doi"}]
    for rid, published in rows:
        if published:
            print(json.dumps({"record": rid, "skipped": "published: its public page is not changed by this script"}))
        else:
            print(json.dumps({"record": rid, "related identifiers": add_related(rid, back)}), flush=True)


def main():
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build"); b.add_argument("out"); b.add_argument("--index")
    l = sub.add_parser("link"); l.add_argument("id")
    t = sub.add_parser("meta"); t.add_argument("ids", nargs="+", type=int)
    a = ap.parse_args()
    if a.cmd == "build": build(a.out, a.index)
    elif a.cmd == "link": link(a.id)
    else: meta(a.ids)


if __name__ == "__main__":
    main()
