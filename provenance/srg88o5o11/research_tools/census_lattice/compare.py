#!/usr/bin/env python3
"""Compare the orbit matrices found by the census by lattice with the 138 classes of the old census.
  compare.py LABELLED.txt ...      (project venv: needs pynauty)"""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import orbit_matrices as om
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lattice5/data/om_p5_f3.json"))); f = d["f"]
old = {om.canonical(Q, f): i for i, Q in enumerate(d["matrices"])}
new = {}; n = 0; bad = 0
for fn in sys.argv[1:]:
    cl = set()
    for line in open(fn):
        x = [int(t) for t in line.split()]; M = 20
        if len(x) != M * M: continue
        Q = [x[i * M:(i + 1) * M] for i in range(M)]; n += 1
        if not om.check(Q, 5, f): bad += 1; continue
        c = om.canonical(Q, f); new.setdefault(c, Q); cl.add(c)
    print(fn, "classes:", len(cl), " of them in the old census:", sum(1 for c in cl if c in old))
print(dict(labelled=n, failing_the_equations=bad, classes=len(new), in_old_census=sum(1 for c in new if c in old),
           old_classes_not_found=sorted(i for c, i in old.items() if c not in new)[:20], new_not_in_old=sum(1 for c in new if c not in old)))
