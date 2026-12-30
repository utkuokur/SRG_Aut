"""Borcherds' 665 odd unimodular lattices of rank 25 as Gram matrices.

Each row of Borcherds' table (Kovaľ's file `borcherds_norm4.txt`) gives a vector u of norm -4 in II_{25,1}
(doubled coordinates: 26 integers of one parity).  The lattice u^perp is even of determinant 4; its unimodular
overlattice U (add the element of order 2 of the discriminant group) is odd.  `row_gram` returns an LLL-reduced Gram
matrix of U.  Needs cypari2 (the sage environment)."""
import re
from math import factorial
import numpy as np
from cypari2 import Pari

pari = Pari()
pari.allocatemem(2 * 10**9)


def weyl(t, k):
    if t == 'a':
        return factorial(k + 1)
    if t == 'd':
        return 2 ** (k - 1) * factorial(k)
    return {6: 51840, 7: 2903040, 8: 696729600}[k]


def weyl_order(s):
    w = 1
    for t, k, e in re.findall(r'([ade])(\d+)(?:\^(\d+))?', s.lstrip('*')):
        w *= weyl(t, int(k)) ** (int(e) if e else 1)
    return w


def read_rows(path):
    rows = []
    for l in open(path):
        f = l.split()
        if len(f) == 32:
            rows.append(dict(roots=f[4], group=int(f[5]), c=[int(x) for x in f[6:]]))
    assert len(rows) == 665
    for r in rows:
        r['aut'] = 2 * weyl_order(r['roots']) * r['group']
    return rows


def in_model(c):
    return len({x % 2 for x in c}) == 1 and ((sum(c[1:]) - c[0]) // 2) % 2 == 0


def ii251():
    """A basis (rows of B, doubled coordinates) and the Gram matrix G of II_{25,1}."""
    gens = []
    for i in range(26):
        for j in range(i + 1, 26):
            for s in (1, -1):
                v = [0] * 26
                v[i] = 2
                v[j] = 2 * s
                if in_model(v):
                    gens.append(v)
    gens.append([1] * 26)
    assert in_model(gens[-1])
    Q = pari.matdiagonal([-1] + [1] * 25)
    B = pari.mathnf(pari.matrix(len(gens), 26, [x for g in gens for x in g]).mattranspose()).mattranspose()
    G = B * Q * B.mattranspose() / 4
    assert pari.matdet(G) == -1
    return B, G


def to_np(M, n=25):
    return np.array([[int(M[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)


def row_gram(B, G, c):
    """LLL-reduced Gram matrix of the odd unimodular overlattice of u^perp in II_{25,1}."""
    y = pari.matsolve(B.mattranspose(), pari.vector(26, c).Col())
    assert pari.denominator(y) == 1
    K = pari.matkerint(y.mattranspose() * G)
    Ge = K.mattranspose() * G * K
    assert pari.matdet(Ge) == 4
    Gi = pari.matsolve(Ge, pari.matid(25))
    glue = None
    for j in range(25):
        g = Gi.mattranspose()[j].Col()
        for m in (1, 2, 3):
            x = g * m
            nrm = pari('(%s)~*(%s)*(%s)' % (x, Ge, x))
            if pari.denominator(nrm) == 1 and max(pari.denominator(t) for t in x) == 2:
                glue = x
                break
        if glue is not None:
            break
    H = pari.mathnf(pari.matconcat([pari.matid(25), glue]) * 2) / 2
    Gu = H.mattranspose() * Ge * H
    assert pari.matdet(Gu) == 1
    L = pari.qflllgram(Gu)
    Gu = L.mattranspose() * Gu * L
    return to_np(Gu)


def gp(Gn):
    return pari.matrix(len(Gn), len(Gn), [int(x) for x in Gn.flatten()])


def short_vectors(Gn, c):
    """All vectors of norm <= c (both signs), as an int64 array."""
    mv = pari.qfminim(gp(Gn), c)[2]
    vs = []
    for j in range(len(mv)):
        v = [int(t) for t in mv[j]]
        vs.append(v)
        vs.append([-t for t in v])
    return np.array(vs, dtype=np.int64).reshape(-1, len(Gn))


def norms(Gn, S):
    return np.einsum('ij,ij->i', S @ Gn, S)
