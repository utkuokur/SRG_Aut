#!/usr/bin/env python3
"""Strata of a prime-order automorphism of a putative srg(88,27,6,9).

An automorphism sigma of prime order p has f fixed vertices, f = 88 (mod p), and a1 moving vertices x
adjacent to sigma(x) (a union of whole orbits, so p | a1).  With P the permutation matrix of sigma and
E_theta the eigenspace projections (theta = 3 with multiplicity 55, theta = -6 with multiplicity 32),

    chi_theta = tr(E_theta P) = (m/v) (f + (theta/k) a1 + ((-1-theta)/(v-k-1)) (v - f - a1))

is the character of sigma on that eigenspace: an integer, congruent to m mod p, and at least -m/(p-1)
(eigenvalue 1 has multiplicity a, each primitive p-th root multiplicity b, a + (p-1) b = m, chi = a - b).
Primes p > k = 27 are impossible: 88 = f (mod p) forces f >= 1, the 27 neighbours and 60 non-neighbours
of a fixed vertex are unions of orbits, so p > 27 fixes every neighbour, and a connected graph is fixed
pointwise.  (p = 29, ..., 83 with f >= 1; p = 2, 11 are the only primes dividing 88.)

  strata.py            table of the admissible (p, f, a1) for the primes 5..23
"""
from fractions import Fraction as Fr

V, K, LAM, MU = 88, 27, 6, 9
EIG = ((3, 55), (-6, 32))          # (theta, multiplicity)

def chi(theta, m, f, a1):
    return Fr(m, V) * (f + Fr(theta, K) * a1 + Fr(-1 - theta, V - K - 1) * (V - f - a1))

def admissible(p):
    """the (f, a1, chi_3, chi_-6) allowed by the character conditions"""
    out = []
    for f in range(V % p, V, p):
        for a1 in range(0, V - f + 1, p):
            cs = [chi(t, m, f, a1) for t, m in EIG]
            if all(c.denominator == 1 and (c - m) % p == 0 and -m <= (p - 1) * c and c <= m
                   for c, (t, m) in zip(cs, EIG)):
                out.append((f, a1, int(cs[0]), int(cs[1])))
    return out

if __name__ == "__main__":
    for p in (5, 7, 11, 13, 17, 19, 23):
        rows = admissible(p)
        fs = sorted({r[0] for r in rows})
        print(f"p = {p:2d}: f = 88 mod p = {V % p}; character-admissible f: {fs}")
        for f, a1, c3, c6 in rows:
            print(f"        f = {f:2d}, a1 = {a1:2d}, chi_3 = {c3:3d}, chi_-6 = {c6:3d}, moving orbits = {(V - f) // p}")
