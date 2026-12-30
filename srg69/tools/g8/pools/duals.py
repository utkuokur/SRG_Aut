"""Dual vectors of small norm of the host of a pool (Kovaľ, Section 8: "for every dual vector y of the host of norm
at most 2: both moment identities"), as extra test vectors of the formula of the pool.

usage: SAGEPY -I tools/g8/pools/duals.py POOL.txt T NMAX OUT.json
  POOL.txt  a pool file (25 n, the Gram matrix G of the row, u = 2z, the pool vectors)
  T         the root t of the host, as comma-separated integers
  NMAX      the bound on |y|^2 (Kovaľ: 2)

The host is N = {x in Z^25 : <x, t> = 0, |x|^2 even} (det 8); a dual vector is y in t^perp with <y, x> in Z for
x in N.  In the coordinates of the row, y = b / E with b integral, and a = G b; then <y, p> = (a . p) / E for every
vector p.  One y per pair +-y, y != 0.  For each y: the values on the pool must be integers, and F1 = 23 <y, u>,
F2 = 8 |y|^2 + 7 <y, u>^2 must be integers (else the moment identities have no solution at all, which would exclude
the host by itself; reported).  Output: a list of [b, a, E, F1, F2, norm (as a string)].
"""
import sys, json
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)


def read_pool(path):
    w = [int(a) for a in open(path).read().split()]
    d, n = w[0], w[1]
    G = [w[2 + d * i: 2 + d * i + d] for i in range(d)]
    u = w[2 + d * d: 2 + d * d + d]
    V = [w[2 + d * d + d + d * i: 2 + d * d + d + d * i + d] for i in range(n)]
    return G, u, V


def mv(M, x):
    return [sum(a * b for a, b in zip(row, x)) for row in M]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def gp(M):
    return pari.matrix(len(M), len(M[0]), [x for row in M for x in row])


def main():
    path, ts, nmax, outp = sys.argv[1], sys.argv[2], Fraction(sys.argv[3]), sys.argv[4]
    G, u, V = read_pool(path)
    t = [int(a) for a in ts.split(',')]
    Gt = mv(G, t)
    # K = U cap t^perp: integer kernel of the row (G t)^T
    BK = pari.matkerint(gp([Gt]))  # 25 x 24, columns a basis of K
    BKl = [[int(BK[i, j]) for j in range(24)] for i in range(25)]
    GK = [[dot([BKl[r][i] for r in range(25)], mv(G, [BKl[r][j] for r in range(25)])) for j in range(24)]
          for i in range(24)]
    # N = even part of K: kernel of x -> sum_i GK_ii x_i mod 2
    par = [GK[i][i] % 2 for i in range(24)]
    if any(par):
        i0 = par.index(1)
        cols = []
        for j in range(24):
            e = [0] * 24
            if j == i0:
                e[j] = 2
            else:
                e[j] = 1
                if par[j]:
                    e[i0] = -1
            cols.append(e)
        BN = [[sum(BKl[r][k] * cols[j][k] for k in range(24)) for j in range(24)] for r in range(25)]
    else:
        BN = BKl
    GN = [[dot([BN[r][i] for r in range(25)], mv(G, [BN[r][j] for r in range(25)])) for j in range(24)]
          for i in range(24)]
    assert all(GN[i][i] % 2 == 0 for i in range(24))
    det = int(pari.matdet(gp(GN)))
    assert det == 8, det
    adj = pari.matadjoint(gp(GN))  # GN^-1 = adj / 8
    # all w with w^T GN^-1 w <= nmax, i.e. w^T adj w <= 8 nmax
    bound = int(8 * nmax)
    res = pari.qfminim(adj, bound, 0, 2) if False else pari.qfminim(adj, bound)
    W = res[2]
    nW = int(pari.matsize(W)[1])
    out, bad = [], 0
    for j in range(nW):
        w = [int(W[i, j]) for i in range(24)]
        c = [sum(int(adj[i, k]) * w[k] for k in range(24)) for i in range(24)]  # 8 GN^-1 w
        b = [sum(BN[r][i] * c[i] for i in range(24)) for r in range(25)]      # 8 y
        E = 8
        from math import gcd
        g = 0
        for x in b:
            g = gcd(g, x)
        g = gcd(g, E)
        b = [x // g for x in b]
        E //= g
        a = mv(G, b)
        assert dot(a, t) == 0
        vals = [dot(a, p) for p in V]
        assert all(x % E == 0 for x in vals), 'non-integral values'
        h = Fraction(dot(a, u), E)
        nrm = Fraction(dot(b, a), E * E)
        assert nrm <= nmax
        F1 = 23 * h
        F2 = 8 * nrm + 7 * h * h
        if F1.denominator != 1 or F2.denominator != 1:
            bad += 1
            continue
        out.append([b, a, E, int(F1), int(F2), str(nrm)])
    with open(outp, 'w') as f:
        json.dump(out, f)
    norms = {}
    for o in out:
        norms[o[5]] = norms.get(o[5], 0) + 1
    print('%s: %d dual vectors with |y|^2 <= %s (one per +-pair), norms %s, %d with non-integral moments' % (
        path, len(out), nmax, sorted(norms.items()), bad))


if __name__ == '__main__':
    main()
