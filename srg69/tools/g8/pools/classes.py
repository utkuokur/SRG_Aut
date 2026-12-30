"""The Gram classes of the orbit representatives of the survivors (Kovaľ, Table "six"), and the Gram isomorphisms
between the representatives of one class.

usage: python3 -I tools/g8/pools/classes.py HOSTSDIR ORBITSDIR OUT.json
  HOSTSDIR   runs/data/hosts (pools/rowNNN_cC_zJ.txt, rowNNN.json)
  ORBITSDIR  runs/data/pools/orbits (rowNNN.json of orbits.py: the representative pool of each row)
Needs nauty's dreadnaut on PATH.

Every survivor of a row lies in the orbit of the row's representative under lattice automorphisms (orbits.py),
so the Gram classes of the 1,821 pools are those of the 7 representatives.  Pools of different sizes are not Gram
isomorphic; pools of equal size are compared by the canonical form (nauty) of the edge-coloured graph of their inner
products (colours 0..3 between distinct vectors, two layers, one per bit).  For each class the first pool (in the
order of ROWS) is its representative; for every other member the certificate of an isometry
(P the representative, P' the member): sigma maps the vectors of P' to those of P, tau = sigma^-1, and L = m A for
the rational isometry A of Q^25 with A p'_i = p_{sigma i}, A t' = t (t, t' the roots of the hosts); then L u' = m u
and L^T G L = m^2 G' (all checked here and again in Lean).
"""
import sys, os, json, subprocess
from fractions import Fraction
from math import lcm

ROWS = [4, 10, 63, 72, 77, 187, 434]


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


def gram_table(G, V):
    GV = [mv(G, v) for v in V]
    return [[dot(V[i], GV[j]) for j in range(len(V))] for i in range(len(V))]


def canon(T):
    """nauty: canonical labelling and hash of the two-layer graph of the inner products 0..3."""
    n = len(T)
    lines = ['n=%d g' % (2 * n)]
    for i in range(n):
        assert T[i][i] == 4
        a0 = [j for j in range(n) if j != i and T[i][j] in (1, 3)]
        a1 = [n + j for j in range(n) if j != i and T[i][j] in (2, 3)]
        for j in range(n):
            assert j == i or T[i][j] in (0, 1, 2, 3)
        lines.append('%d: %s %d;' % (i, ' '.join(map(str, a0)), n + i))
    for i in range(n):
        a1 = [n + j for j in range(n) if j != i and T[i][j] in (2, 3)]
        lines.append('%d: %s;' % (n + i, ' '.join(map(str, a1))))
    lines.append('.')
    lines.append('f=[0:%d|%d:%d] l=0 -a -m c x b z' % (n - 1, n, 2 * n - 1))
    lines.append('q')
    out = subprocess.run(['dreadnaut'], input='\n'.join(lines) + '\n', capture_output=True, text=True,
                         check=True).stdout
    toks = out.split('cpu time')[1].split('\n', 1)[1]
    lab = []
    for t in toks.split():
        if ':' in t:
            break
        lab.append(int(t))
    assert len(lab) >= 2 * n, (len(lab), n)
    lab = lab[:2 * n]
    h = out[out.rindex('['):out.rindex(']') + 1]
    return lab, h


def rat_inverse(A):
    n = len(A)
    M = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]


def rank_pivots(V):
    """Indices of a maximal linearly independent subset of the rows V (greedy, exact)."""
    basis, piv = [], []
    for i, v in enumerate(V):
        w = [Fraction(x) for x in v]
        for b, p in basis:
            if w[p] != 0:
                f = w[p] / b[p]
                w = [a - f * c for a, c in zip(w, b)]
        nz = [k for k in range(len(w)) if w[k] != 0]
        if nz:
            basis.append((w, nz[0]))
            piv.append(i)
    return piv


def main():
    hostsdir, orbitsdir, outp = sys.argv[1:4]
    reps = {}
    for k in ROWS:
        o = json.load(open(os.path.join(orbitsdir, 'row%03d.json' % k)))
        assert len(o['roots']) == 1
        c, z = o['survivors'][o['roots'][0]]
        reps[k] = dict(pool=o['pools'][0], c=c, z=z, n=len(o['survivors']))
    data = {k: read_pool(os.path.join(hostsdir, 'pools', reps[k]['pool'])) for k in ROWS}
    roots = {}
    for k in ROWS:
        rj = json.load(open(os.path.join(hostsdir, 'row%03d.json' % k)))
        roots[k] = rj['refl']['order'][reps[k]['c']]
        G, u, V = data[k]
        z = reps[k]['z']
        assert u == [2 * a for a in z]
        t = roots[k]
        for p in V:
            assert dot(p, mv(G, p)) == 4 and dot(p, mv(G, z)) == 2 and dot(p, mv(G, t)) == 0
    can = {}
    for k in ROWS:
        if sum(len(data[j][2]) == len(data[k][2]) for j in ROWS) > 1:
            can[k] = canon(gram_table(data[k][0], data[k][2]))
            print('row %d: pool %d, nauty hash %s' % (k, len(data[k][2]), can[k][1]), flush=True)
    classes, certs = [], {}
    for k in ROWS:
        G, u, V = data[k]
        n = len(V)
        cl = next((cl for cl in classes if len(data[cl[0]][2]) == n and k in can and can[cl[0]][1] == can[k][1]),
                  None)
        if cl is None:
            classes.append([k])
            continue
        r = cl[0]
        Gr, ur, Vr = data[r]
        labr, labk = can[r][0], can[k][0]
        pos = {v: i for i, v in enumerate(labk)}
        sigma = [labr[pos[i]] for i in range(n)]
        assert sorted(sigma) == list(range(n))
        tau = [0] * n
        for i, j in enumerate(sigma):
            tau[j] = i
        Tk, Tr = gram_table(G, V), gram_table(Gr, Vr)
        assert all(Tr[sigma[i]][sigma[j]] == Tk[i][j] for i in range(n) for j in range(n))
        piv = rank_pivots(V)
        assert len(piv) == 24
        src = [V[i] for i in piv] + [roots[k]]  # columns
        dst = [Vr[sigma[i]] for i in piv] + [roots[r]]
        # A = dst * src^-1 (matrices with these columns)
        S = [[Fraction(src[j][i]) for j in range(25)] for i in range(25)]
        D = [[Fraction(dst[j][i]) for j in range(25)] for i in range(25)]
        Si = rat_inverse(S)
        A = [[sum(D[i][l] * Si[l][j] for l in range(25)) for j in range(25)] for i in range(25)]
        m = lcm(*[x.denominator for row in A for x in row])
        L = [[int(m * x) for x in row] for row in A]
        for i in range(n):
            assert mv(L, V[i]) == [m * a for a in Vr[sigma[i]]]
        assert mv(L, u) == [m * a for a in ur]
        LT = [list(c) for c in zip(*L)]
        GL = [[sum(Gr[i][l] * L[l][j] for l in range(25)) for j in range(25)] for i in range(25)]
        assert [[sum(LT[i][l] * GL[l][j] for l in range(25)) for j in range(25)] for i in range(25)] == \
            [[m * m * x for x in row] for row in G]
        certs[k] = dict(rep=r, sigma=sigma, tau=tau, L=L, m=m)
        cl.append(k)
    out = dict(classes=[dict(rows=cl, rep=cl[0], pool=reps[cl[0]]['pool'], size=len(data[cl[0]][2]),
                             members=sum(reps[k]['n'] for k in cl)) for cl in classes],
               reps=reps, certs={str(k): c for k, c in certs.items()})
    with open(outp, 'w') as f:
        json.dump(out, f)
    for c in out['classes']:
        print('class rows %s: representative %s, pool %d, %d pools' % (c['rows'], c['pool'], c['size'], c['members']))
    for k, c in certs.items():
        print('row %d -> row %d: m = %d, max |L| = %d' % (k, c['rep'], c['m'], max(abs(x) for r in c['L'] for x in r)))


if __name__ == '__main__':
    main()
