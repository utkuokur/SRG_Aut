#!/usr/bin/env python3
"""The listed solutions of the pieces as Lean data.

  sols_data.py DIR PREFIX COUNT NAME OUT.lean

reads DIR/PREFIX_k.sols.json for k = 0 .. COUNT-1 (written by cert_lean.py: per solution the positions of the 17
selected candidates in the piece, increasing) and writes `def NAME : List (List (List Nat))` in namespace SRG88K
(`NAME.getD k []` are the solutions of piece k).  The data are not trusted: Lean prints the instance with the
clauses that exclude them, and CakePB checks that it is unsatisfiable.
"""
import sys, json, os
d, prefix, count, name, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
o = ["/-!", f"# The listed solutions `{name}` (generated)", "",
     "Written by `tools/srg88/census_parent/sols_data.py`: per piece, the lists of the positions of the 17",
     "selected candidates.", "-/", "", "namespace SRG88K", "", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
total = 0
for k in range(count):
    sols = json.load(open(os.path.join(d, f"{prefix}_{k}.sols.json"))); total += len(sols)
    assert all(len(s) == 17 and s == sorted(set(s)) for s in sols)
    o.append(f"def {name}_{k} : List (List Nat) := [\n" + ",\n".join("  [" + ", ".join(map(str, s)) + "]" for s in sols) + "]")
    o.append("")
o.append(f"def {name} : List (List (List Nat)) := [" + ", ".join(f"{name}_{k}" for k in range(count)) + "]")
o += ["", "end SRG88K"]
open(out, "w").write("\n".join(o) + "\n"); print(name, count, "pieces,", total, "solutions")
