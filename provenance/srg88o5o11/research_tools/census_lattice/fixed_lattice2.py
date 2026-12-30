#!/usr/bin/env python3
"""The rank-9 lattice of every orbit matrix: genus, isometry classes, and the 5-rescaled dual.  Sage.
  fixed_lattice2.py OM.json [OUT.json]
"""
import sys, json
from collections import Counter
from sage.all import ZZ, QQ, matrix, IntegralLattice, pari
d = json.load(open(sys.argv[1])); f = d["f"]
def lattice_of(Q0):
    M = len(Q0); n = [1] * f + [5] * (M - f)
    G = matrix(ZZ, M, M, lambda i, j: n[i] * (3 * (i == j) - Q0[i][j]) + n[i] * n[j])
    K = G.right_kernel().basis_matrix(); S, U, V = K.smith_form()
    B = matrix(ZZ, V.inverse().rows()[K.nrows():]); Gr = B * G * B.transpose()
    return Gr.LLL_gram().transpose() * Gr * Gr.LLL_gram(), B
classes = []; gen = Counter(); members = []
for idx, Q0 in enumerate(d["matrices"]):
    Gr, B = lattice_of(Q0); L = IntegralLattice(Gr)
    gen[str(L.genus())] += 1
    pg = pari(Gr); hit = None
    for c, (pc, _) in enumerate(classes):
        if pari.qfisom(pg, pc) != 0: hit = c; break
    if hit is None: classes.append((pg, Gr)); hit = len(classes) - 1
    members.append(hit)
print("genera:", dict(gen))
print("isometry classes of the rank-9 lattice among the 138 orbit matrices:", len(classes), Counter(members).most_common())
for c, (pg, Gr) in enumerate(classes):
    L = IntegralLattice(Gr); th = pari(pg).qfrep(12, 1)       # numbers of vectors of norm 2, 4, ..., 12 (half)
    aut = pari(pg).qfauto()[0]
    print("class", c, "minimum", L.minimum(), "vectors (norm 2..12, up to sign):", list(th), "|Aut| =", aut, flush=True)
json.dump(dict(grams=[[list(map(int, r)) for r in Gr.rows()] for _, Gr in classes], members=members), open(sys.argv[2] if len(sys.argv) > 2 else "fixed_classes.json", "w"))
