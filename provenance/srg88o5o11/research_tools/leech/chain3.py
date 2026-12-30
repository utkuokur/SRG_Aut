#!/usr/bin/env python3
"""Leech case: the pointwise stabiliser of the tuple (x0, x1, x2, x3) without using the order of
the automorphism group.  Starting from the group H generated in chain2.py, extend the tuple by minimal vectors b
until the vectors span the space; at each step the orbit of b under the current group must be the set of ALL minimal
vectors with the same inner products with the vectors chosen so far.  Then every automorphism fixing the tuple lies
in H (an automorphism fixing a spanning set is the identity), so |stabiliser| = product of the orbit lengths = |H|.
  chain3.py leech_gens.txt A|B     (PARI: Sage's Python)"""
import sys, random
import numpy as np
from fractions import Fraction
from cypari2 import Pari
pari = Pari(); pari.allocatemem(4 * 10**9)
exec(open(__file__.replace("chain3.py", "chain2.py")).read().split("x = [0]; chain = [gens]; lens = []")[0].split('"""', 2)[2])
x = [0]; chain = [gens]
for step in range(1, 4):
    grp, _ = stabiliser(x[-1], chain[-1]); chain.append(grp)
    cand = set(i for i in range(len(V)) if all(VG[i] @ V[x[j]] == ip(j, step) for j in range(step)))
    first = min(cand); par, q = bfs(first, grp); assert set(q) == cand; x.append(first)
Hgens, _ = stabiliser(x[3], chain[3])
H = {I.tobytes(): I}; queue = [I]
for h in queue:
    for g in Hgens:
        t = h @ g
        if t.tobytes() not in H: H[t.tobytes()] = t; queue.append(t)
H = list(H.values()); print("type", typ, "| group generated for the stabiliser of the tuple:", len(H), flush=True)
def rank(idxs):
    return int(pari.matrix(len(idxs), 24, [int(v) for i in idxs for v in V[i]]).matrank())
base = list(x); prod = 1
while len(H) > 1 or rank(base) < 24:
    done = False
    for b in range(len(V)):
        if rank(base + [b]) == rank(base) and len(H) == 1: continue
        orb = {idx[(V[b] @ h).tobytes()] for h in H}
        if len(orb) == 1 and rank(base + [b]) == rank(base): continue
        sig = VG[b] @ V[base].T
        cand = set(np.nonzero((VG @ V[base].T == sig).all(axis=1))[0].tolist())
        if orb == cand:
            prod *= len(orb); H = [h for h in H if (V[b] @ h == V[b]).all()]; base.append(b)
            print(f"   add vector {b}: orbit = all {len(orb)} candidates; rank {rank(base)}; group left {len(H)}", flush=True); done = True; break
    assert done, "no vector with a transitive candidate set"
print("spanning set reached with trivial group; product of the orbit lengths:", prod, flush=True)
