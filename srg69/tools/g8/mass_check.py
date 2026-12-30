"""Exact check: the 665 rows of Borcherds' table of odd unimodular lattices of rank 25 have total mass
sum 1/|Aut U| = typeIConstant 25 = (2^12 + 1)/2 * prod_{j=1}^{12} |B_{2j}|/(4j)   (formula of the formalized
Smith-Minkowski-Siegel library), with |Aut U| = 2 |W(R)| g (g = the table's group order, R = root system).
usage: mass_check.py borcherds_norm4.txt"""
import sys, re
from fractions import Fraction as Fr
from math import factorial

def bernoulli(n):
    B = [Fr(1)]
    for m in range(1, n + 1):
        B.append(-sum(Fr(factorial(m + 1), factorial(k) * factorial(m + 1 - k)) * B[k] for k in range(m)) / (m + 1))
    return B

def weyl(t, k):
    if t == 'a': return factorial(k + 1)
    if t == 'd': return 2 ** (k - 1) * factorial(k)
    return {6: 51840, 7: 2903040, 8: 696729600}[k]

def weyl_order(s):
    if s in ('None', '*None'): return 1
    w = 1
    for t, k, e in re.findall(r'([ade])(\d+)(?:\^(\d+))?', s.lstrip('*')):
        w *= weyl(t, int(k)) ** (int(e) if e else 1)
    return w

rows = [l.split() for l in open(sys.argv[1]) if len(l.split()) == 32]
assert len(rows) == 665
B = bernoulli(24)
core = Fr(1)
for j in range(1, 13):
    core *= abs(B[2 * j]) / (4 * j)
typeI25 = Fr(2 ** 12 + 1, 2) * core
total = sum(Fr(1, 2 * weyl_order(r[4]) * int(r[5])) for r in rows)
print('typeIConstant 25 =', typeI25)
print('sum over rows    =', total)
print('equal:', total == typeI25)
