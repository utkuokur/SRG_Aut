#!/usr/bin/env python3
"""Totals of run_genus.sh: classes of the genus by what the search found.
  summarize_genus.py OUTDIR"""
import sys, glob, ast, os
out = sys.argv[1]; rows = []
for f in sorted(glob.glob(out + "/gen_*.log"), key=lambda s: int(s.split("gen_")[1].split(".")[0])):
    k = int(f.split("gen_")[1].split(".")[0]); last = None
    for l in open(f):
        l = l.strip()
        if l.startswith("{'configurations'"): last = ast.literal_eval(l)
    sizes = open(f[:-4] + ".sizes").read().strip()
    w = ast.literal_eval(sizes)["w_candidates"] if sizes.startswith("{") else None
    rows.append((k, w, last, os.path.exists(f[:-4] + ".done")))
n = len(rows); done = sum(1 for r in rows if r[3])
print(dict(classes=n, finished=done, without_w=sum(1 for r in rows if r[1] == 0),
           with_configurations=[(k, r["configurations"]) for k, w, r, d in rows if r and r["configurations"]],
           conflicts=sum(r["conflicts"] for _, _, r, _ in rows if r), seconds=round(sum(r["seconds"] for _, _, r, _ in rows if r))))
