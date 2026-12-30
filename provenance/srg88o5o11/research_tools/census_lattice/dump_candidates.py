#!/usr/bin/env python3
"""Candidates of the census by lattice as integers (JSON), for census_cpsat.py: one case per vector w (up to sign).
Python with cypari2 (Sage's).
  dump_candidates.py GRAM.txt OUT.json"""
import sys, json
import numpy as np
from cypari2 import Pari
pari = Pari(); pari.allocatemem(10**9)
Gl = [list(map(int, l.split())) for l in open(sys.argv[1])]; n = len(Gl); Gn = np.array(Gl, dtype=np.int64)
G = pari.matrix(n, n, [x for r in Gl for x in r]); E = 120; Gd = E * G**(-1)
Gdn = np.array([[int(Gd[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)
def short(M, B):
    V = pari(M).qfminim(B, None, 0)[2]; out = []
    for j in range(int(pari.matsize(V)[1])):
        v = np.array([int(V[i, j]) for i in range(n)], dtype=np.int64); out += [v, -v]
    return out
duals = short(Gd, 192); nd = lambda v: int(v @ Gdn @ v)
inphi = lambda v, m: all((m * int(x)) % E == 0 for x in (v @ Gdn))
ws = [v for v in duals if nd(v) == 165 and inphi(v, 8)]
ws = [v for v in ws if tuple(v) > tuple(-v)]                 # w and -w give the same configurations up to sign
tl = lambda L: [list(map(int, v)) for v in L]
norm4 = [c for c in short(G, 4) if int(c @ Gn @ c) == 4]
cases = []
for w in ws:
    A = [c for c in norm4 if int(w @ c) == 1]
    Y8 = [v for v in duals if nd(v) == 192 and inphi(v, 5) and int(w @ Gdn @ v) == E]
    Y6 = [v for v in duals if nd(v) == 144 and inphi(v, 5) and int(w @ Gdn @ v) == E]
    cases.append(dict(w=list(map(int, w)), A=tl(A), Y8=tl(Y8), Y6=tl(Y6)))
json.dump(dict(G=Gl, Gd=Gdn.tolist(), cases=cases), open(sys.argv[2], "w"))
print(dict(w_candidates=len(ws), sizes=[(len(c["A"]), len(c["Y8"]), len(c["Y6"])) for c in cases]))
