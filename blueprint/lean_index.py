#!/usr/bin/env python3
"""Index of the Lean declarations of the repository: the shared libraries and the two projects.

    lean_index.py count                 number of declarations found in the repository
    lean_index.py show NAME...          the statement of each declaration, as written in its file
    lean_index.py check FILE.tex        every name in a \\lean{...} of FILE.tex must be in the index (or in Mathlib/Std)
    lean_index.py tex FILE.tex [--ref REF]   writes lean_links.tex (one \\leanlinktarget{NAME}{URL} per name used)
                                        and lean_links.json; REF is a branch, tag or commit of the repository on
                                        GitHub (default: main), or "local" for links into this copy (VS Code)
    lean_index.py outline FILE.lean     doc comments and statements of a Lean file (for reading)

The index is made by reading the sources (namespaces are followed line by line); Lean is not run.
"""
import os
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
# the repository (this folder is its subfolder blueprint/); BLUEPRINT_REPO=/path/to/another/checkout checks against that copy
REPO = Path(os.environ["BLUEPRINT_REPO"]) if os.environ.get("BLUEPRINT_REPO") else HERE.parent
GITHUB = "https://github.com/utkuokur/SRG_Aut"
MATHLIB_DOCS = "https://leanprover-community.github.io/mathlib4_docs/find/?pattern={}#doc"

# library root folder -> top-level module names that are read
LIBS = {
    "Common/lean": ["GraphCert", "IntegralLattices"],
    "srg69/lean": ["KovalSRG69"],
    "srg88o5o11/lean": ["SRG88O5O11", "SRG88Check", "SRG88Kernel", "SRG88K", "SRG88Data"],
}
# generated data: thousands of files that no statement of the blueprint points to
SKIP = re.compile(r"/Catalogue/Rows/|/Catalogue/Facts/|/Octads/Data/|/Octads/Check/|/LagrData/|/ModelData/|/Step5Data/")
EXTERNAL = ("SimpleGraph.", "Std.", "Equiv.", "Matrix.", "Nat.", "Int.", "Finset.", "MulAction.", "Polynomial.",
            "Module.", "LinearMap.", "Submodule.", "ZMod.")

KW = r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)"
MOD = r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*" + MOD + KW + r"\s+([^\s:({\[]+)")
NS = re.compile(r"^\s*namespace\s+(\S+)")
SEC = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$")
END = re.compile(r"^\s*end(?:\s+(\S+))?\s*$")


def declarations(path):
    """Yields (full name, line number, kind) for the declarations of a Lean file."""
    stack = []                                 # entries: ('ns', name) or ('sec', name)
    in_comment = 0
    for no, line in enumerate(path.read_text(errors="replace").split("\n"), 1):
        # block comments (doc comments included); nesting is rare, a counter is enough
        if in_comment:
            in_comment += line.count("/-") - line.count("-/")
            in_comment = max(in_comment, 0)
            continue
        stripped = line.strip()
        if stripped.startswith("/-"):
            in_comment = line.count("/-") - line.count("-/")
            in_comment = max(in_comment, 0)
            continue
        if stripped.startswith("--"):
            continue
        m = NS.match(line)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        m = SEC.match(line)
        if m:
            stack.append(("sec", m.group(1) or ""))
            continue
        m = END.match(line)
        if m and stack:
            stack.pop()
            continue
        m = DECL.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind == "instance" and name in (":", "priority"):
                continue
            if name.startswith("_root_."):
                yield name[len("_root_."):], no, kind
            else:
                ns = ".".join(n for k, n in stack if k == "ns")
                yield (ns + "." + name if ns else name), no, kind


def build_index():
    index = {}
    for lib, mods in LIBS.items():
        for mod in mods:
            base = REPO / lib / mod
            files = sorted(base.rglob("*.lean")) if base.is_dir() else []
            top = REPO / lib / (mod + ".lean")
            if top.exists():
                files.append(top)
            for f in files:
                rel = f.relative_to(REPO).as_posix()
                if SKIP.search("/" + rel):
                    continue
                for name, no, kind in declarations(f):
                    index.setdefault(name, {"file": rel, "line": no, "kind": kind})
    return index


def names_in_tex(tex):
    src = re.sub(r"(?<!\\)%.*", "", Path(tex).read_text())
    out = []
    for m in re.finditer(r"\\lean\{([^}]*)\}", src):
        for n in m.group(1).split(","):
            n = n.strip()
            if n and n not in out:
                out.append(n)
    return out


def url_of(name, index, ref):
    if name in index:
        e = index[name]
        if ref == "local":                       # opens the file at the line in VS Code
            return f"vscode://file/{REPO}/{e['file']}:{e['line']}"
        return f"{GITHUB}/blob/{ref}/{e['file']}#L{e['line']}"
    if name.startswith(EXTERNAL):
        return MATHLIB_DOCS.format(name)
    return None


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    ref = "main"
    if "--ref" in args:
        i = args.index("--ref")
        ref = args[i + 1]
        del args[i:i + 2]
    cmd = args[0]
    if cmd == "outline":
        outline(Path(args[1]))
        return
    index = build_index()
    if cmd == "count":
        print(f"{len(index)} declarations")
    elif cmd == "show":
        for name in args[1:]:
            show(name, index)
    elif cmd in ("check", "tex"):
        names = names_in_tex(args[1])
        missing = [n for n in names if url_of(n, index, ref) is None]
        if cmd == "tex":
            lines = ["% written by lean_index.py: do not edit"]
            for n in names:
                u = url_of(n, index, ref)
                if u:
                    lines.append("\\leanlinktarget{%s}{%s}" % (n, u.replace("#", "\\#").replace("%", "\\%")))
            (HERE / "lean_links.tex").write_text("\n".join(lines) + "\n")
            (HERE / "lean_links.json").write_text(json.dumps({n: url_of(n, index, ref) for n in names}, indent=0))
        print(f"{len(names)} Lean names in {args[1]}, {len(missing)} not found")
        for n in missing:
            print("   NOT FOUND:", n)
        sys.exit(1 if missing else 0)
    else:
        sys.exit(__doc__)


def show(name, index, limit=1600):
    """The doc comment and the statement of one declaration."""
    hits = [name] if name in index else [n for n in index if n.endswith("." + name)]
    if not hits:
        print(f"## {name}: NOT FOUND")
        return
    for n in hits[:3]:
        e = index[n]
        lines = (REPO / e["file"]).read_text(errors="replace").split("\n")
        i = e["line"] - 1
        start = i
        while start > 0 and not lines[start - 1].strip() == "" and (
                lines[start - 1].lstrip().startswith(("/--", "@[", "set_option")) or "-/" in lines[start - 1]
                or not re.match(r"^\s*(theorem|lemma|def|end|namespace|open)", lines[start - 1])):
            start -= 1
            if lines[start].lstrip().startswith("/--"):
                break
        text = "\n".join(lines[start:i + 40])
        cut = re.search(r":=|\bwhere\b|\n\s*\|", text[text.find(lines[i]):])
        end = text.find(lines[i]) + (cut.start() if cut else 600)
        print(f"## {n}   [{e['file']}:{e['line']}]")
        print(" ".join(text[:end].split())[:limit])


def outline(path, width=400):
    """Doc comments and statements, for reading a file quickly."""
    text = path.read_text(errors="replace")
    # module doc comments and declaration doc comments, with the statement that follows
    pos = 0
    out = []
    for m in re.finditer(r"/-[-!](.*?)-/", text, re.S):
        doc = " ".join(m.group(1).split())
        rest = text[m.end():m.end() + 1500]
        stmt = ""
        d = re.match(r"\s*((?:@\[[^\]]*\]\s*)*" + MOD + KW + r"\s+.*?)(?::=|\bwhere\b|\n\s*\|)", rest, re.S)
        if d and text[m.start():m.start() + 3] == "/--":
            stmt = " ".join(d.group(1).split())
        out.append((doc[:width], stmt[:width]))
    for doc, stmt in out:
        print("--", doc)
        if stmt:
            print("  ", stmt)


if __name__ == "__main__":
    main()
