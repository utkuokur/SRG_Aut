#!/usr/bin/env python3
"""Order 5, three fixed vertices: the lattice behind the orbit matrix (trivial character).

The orbit sums of the vertex vectors for the form 3I - A + J have Gram matrix  n_i (3 delta_ij - Q_ij) + n_i n_j.
They span an even lattice of rank 9 (eigenvalue 64 on the all-ones direction, 9 on the eigenspace of -6).
Print its invariants for every orbit matrix.  Sage.
  fixed_lattice.py OM.json
"""
import sys, json
from collections import Counter
from sage.all import ZZ, QQ, matrix, IntegralLattice, diagonal_matrix
d = json.load(open(sys.argv[1])); f = d["f"]; out = Counter(); out2 = Counter()
for idx, Q0 in enumerate(d["matrices"]):
    M = len(Q0); n = [1] * f + [5] * (M - f)
    G = matrix(ZZ, M, M, lambda i, j: n[i] * (3 * (i == j) - Q0[i][j]) + n[i] * n[j])
    assert G == G.transpose()
    K = G.right_kernel().basis_matrix()                      # saturated kernel
    # a basis of Z^M / K
    S, U, V = K.smith_form()                                 # U K V = S
    comp = V.inverse().rows()[K.nrows():]                    # rows of V^-1 beyond the kernel part span a complement
    B = matrix(ZZ, comp)
    Gr = B * G * B.transpose()
    L = IntegralLattice(Gr); r = L.rank()
    inv = tuple(x for x in L.discriminant_group().invariants())
    out[(r, L.is_even(), L.determinant().factor().__repr__(), inv)] += 1
    if idx < 3:
        print(idx, "rank", r, "even", L.is_even(), "det", L.determinant().factor(), "discriminant group", inv, flush=True)
for k, v in sorted(out.items(), key=lambda kv: -kv[1]): print(v, k)
