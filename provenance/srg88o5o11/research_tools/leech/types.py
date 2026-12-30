#!/usr/bin/env python3
"""Types of the minimal vectors of the Leech lattice under the automorphism found by chain2.py:
(<x, sx>, <x, s^2 x>) = (-1, -1) type A, (0, -2) type B, (-2, 0) type C.   types.py leech_gens.txt sigma_A.npy"""
import sys, numpy as np
from collections import Counter
from cypari2 import Pari
pari = Pari(); pari.allocatemem(4 * 10**9)
blocks = open(sys.argv[1]).read().split("gen\n"); G = np.array([list(map(int, l.split())) for l in blocks[0].splitlines()[1:]], dtype=np.int64)
Vp = pari(pari.matrix(24, 24, [int(x) for x in G.flatten()])).qfminim(4, None, 0)[2]; k = int(pari.matsize(Vp)[1])
V = np.array([[int(Vp[i, j]) for i in range(24)] for j in range(k)], dtype=np.int64); V = np.concatenate([V, -V])
s = np.load(sys.argv[2])[0]; I = np.eye(24, dtype=np.int64)
assert (s @ G @ s.T == G).all() and (np.linalg.matrix_power(s, 5) == I).all() and (I + s + s @ s + s @ s @ s + s @ s @ s @ s == 0).all()
a = np.einsum("ij,ij->i", V @ G, V @ s); c = np.einsum("ij,ij->i", V @ G, V @ s @ s)
print(sys.argv[2], dict(sorted(Counter(zip(a.tolist(), c.tolist())).items())))
