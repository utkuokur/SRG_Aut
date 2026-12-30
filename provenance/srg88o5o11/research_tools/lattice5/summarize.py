#!/usr/bin/env python3
"""Summary of the lattice search: z/c{class}_m{matrix}.jsonl"""
import sys, json, glob, re
from collections import defaultdict
S = defaultdict(lambda: dict(matrices=0, searches=0, nodes=0, max_nodes=0, complete_sets=0, unfinished=0, seconds=0.0))
for fn in glob.glob((sys.argv[1] if len(sys.argv) > 1 else "z") + "/c*_m*.jsonl"):
    k = int(re.search(r"c(\d+)_m", fn).group(1)); s = S[k]
    for l in open(fn):
        r = json.loads(l)
        if "done" in r: s["matrices"] += 1; s["seconds"] += r["seconds"]; s["complete_sets"] += r["complete_sets"]
        elif "v0" in r:
            s["searches"] += 1; s["nodes"] += r["nodes"]; s["max_nodes"] = max(s["max_nodes"], r["nodes"]); s["unfinished"] += not r["finished"]
tot = dict(matrices=0, searches=0, nodes=0, complete_sets=0, unfinished=0, seconds=0.0)
for k in sorted(S):
    S[k]["seconds"] = round(S[k]["seconds"]); print("lattice", k, S[k])
    for key in tot: tot[key] += S[k][key]
print("total", tot)
