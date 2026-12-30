#!/usr/bin/env python3
"""The case split for: no 2-(24,8,7) design consists of 69 octads of the Golay code (`NoOctadFamily`).

It fixes one block B0 and, up to the stabilizer 2^4:A8 of B0 in M24, the set of tetrads of B0 shared with
its 20 neighbours: 180 cases.  Lean defines the formula of each case and proves that the cases are complete, from
the permutations computed here (gen_data.py, emit_lean.py).

Facts about such a design (proved in Lean, KovalSRG69/Octads; by hand in README.md of this folder):
  * any two blocks meet in 2 or 4 points; an octad outside the family is disjoint from exactly 3
    blocks and meets 26 in four points (inside: 0 and 20);
  * every sextet contains at most two blocks as unions of two tetrads (the cubic Fourier identity);
  * for every tetrad x:  m3(x) - 2 #{blocks of sextet(x) disjoint from x} = 4;
  * the 20 neighbour tetrads of a block satisfy N3(x) = 4 + 2[complement(x) is one of them], and
    their bisections meet every parallel class of hyperplanes of the complement in exactly 4.

Steps, in this order (their outputs go to runs/octads, or to the folder OCTADS_OUT; about 2 minutes, needs sympy):
  python3 octads.py setup      # the code, generators of M24, the stabilizer of B0
  python3 octads.py classes    # the direction sets and the orientation classes (the 180 cases)
  python3 sp_code.py           # the isomorphism onto the code of the vendored Sphere-Packing files
  python3 gen_data.py          # the case split in the coordinates of that code, with words of generators
  python3 emit_lean.py         # the Lean files lean/KovalSRG69/Octads/{Data,Check} (tracked)
"""
import itertools, os, pickle, sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.environ.get('OCTADS_OUT') or os.path.normpath(os.path.join(HERE, '..', '..', 'runs', 'octads'))
os.makedirs(OUT, exist_ok=True)
pc = lambda m: bin(m).count('1')
FULL = (1 << 24) - 1


def save(name, obj):
    with open(os.path.join(OUT, name), 'wb') as f:
        pickle.dump(obj, f)


def load(name):
    with open(os.path.join(OUT, name), 'rb') as f:
        return pickle.load(f)


# ---------------------------------------------------------------- the code and M24
INF = 23
QR = {(i * i) % 23 for i in range(1, 23)}


def golay_octads():
    """Extended quadratic-residue code of length 24 (coordinate 23 = infinity)."""
    basis = []

    def add(m):
        for b in basis:
            m = min(m, m ^ b)
        if m:
            basis.append(m)
    for s in range(23):
        m = sum(1 << j for j in range(23) if j == s or ((j - s) % 23) in QR)
        if pc(m) % 2:
            m |= 1 << 23
        add(m)
    code = {0}
    for b in basis:
        code |= {c ^ b for c in code}
    code |= {c ^ FULL for c in code}
    assert len(code) == 4096
    octs = sorted(c for c in code if pc(c) == 8)
    assert len(octs) == 759
    return octs


def m24_generators():
    inv = lambda x: pow(x, 21, 23)
    alpha = [INF if x == INF else (x + 1) % 23 for x in range(24)]
    beta = [INF if x == INF else (2 * x) % 23 for x in range(24)]
    gamma = [0 if x == INF else INF if x == 0 else (-inv(x)) % 23 for x in range(24)]
    delta = [x if x in (0, INF) else
             (pow(x, 3, 23) * inv(9)) % 23 if x in QR else (9 * pow(x, 3, 23)) % 23
             for x in range(24)]
    return [alpha, beta, gamma, delta]


def img(p, m):
    return sum(1 << p[i] for i in range(24) if m >> i & 1)


def setup():
    from sympy.combinatorics import Permutation, PermutationGroup
    from sympy.core.random import seed
    octs = golay_octads()
    S = set(octs)
    gens = m24_generators()
    for g in gens:
        assert sorted(g) == list(range(24)) and all(img(g, o) in S for o in octs)
    G = PermutationGroup([Permutation(g) for g in gens])
    assert G.order() == 244823040, G.order()
    B0 = octs[0]
    seed(1)                      # G.random() draws from sympy's own generator
    st = []
    while len(st) < 12:
        g = G.random()
        if img(g.array_form, B0) == B0:
            st.append(g)
    G0 = PermutationGroup(st)
    assert G0.order() == 322560, G0.order()
    # sextets
    tet_oct = {}
    for o in octs:
        bits = [i for i in range(24) if o >> i & 1]
        for c in itertools.combinations(bits, 4):
            tet_oct.setdefault(sum(1 << i for i in c), []).append(o)
    seen, sextets = set(), []
    for x in tet_oct:
        if x in seen:
            continue
        tetrads = {x} | {o & ~x for o in tet_oct[x]}
        assert len(tetrads) == 6
        seen |= tetrads
        sextets.append(sorted(tetrads))
    assert len(sextets) == 1771
    save('setup.pkl', dict(octs=octs, B0=B0, g0=[g.array_form for g in G0.generators],
                           sextets=sextets))
    print('setup: M24 order checked, stabilizer of B0 has order 322560')


# ---------------------------------------------------------------- neighbourhood classes
def classes():
    from sympy.combinatorics import Permutation, PermutationGroup
    import numpy as np
    d = load('setup.pkl')
    octs, B0, g0 = d['octs'], d['B0'], d['g0']
    K = FULL & ~B0
    Bpts = [i for i in range(24) if B0 >> i & 1]
    tets = [sum(1 << i for i in c) for c in itertools.combinations(Bpts, 4)]
    tid = {t: i for i, t in enumerate(tets)}
    planes = {a: sorted(o & ~a for o in octs if o & a == a and o != B0) for a in tets}
    hyp = [o for o in octs if o & B0 == 0]
    bis, seen = [], set()
    for a in tets:
        if a not in seen:
            seen |= {a, B0 & ~a}
            bis.append((a, B0 & ~a))
    cls, seen = [], set()
    for h in hyp:
        if h not in seen:
            seen |= {h, K & ~h}
            cls.append((h, K & ~h))
    inc = [[1 if all((p & ~h) == 0 or (p & ~hb) == 0 for p in planes[a]) else 0
            for (h, hb) in cls] for a, _ in bis]
    # S' = 15 unchosen bisections, exactly 3 in every parallel class of hyperplanes
    sols = []

    def dfs(i, chosen, cnt, k):
        if k == 15:
            if all(c == 3 for c in cnt):
                sols.append(tuple(chosen))
            return
        if 35 - i < 15 - k:
            return
        if all(cnt[w] + inc[i][w] <= 3 for w in range(15)):
            for w in range(15):
                cnt[w] += inc[i][w]
            chosen.append(i)
            dfs(i + 1, chosen, cnt, k + 1)
            chosen.pop()
            for w in range(15):
                cnt[w] -= inc[i][w]
        dfs(i + 1, chosen, cnt, k)
    dfs(0, [], [0] * 15, 0)
    print('direction sets:', len(sols), flush=True)
    bidx = {}
    for i, (a, b) in enumerate(bis):
        bidx[a] = i
        bidx[b] = i
    gb = [[bidx[img(p, a)] for a, _ in bis] for p in g0]
    sidx = {frozenset(s): i for i, s in enumerate(sols)}
    parent = list(range(len(sols)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for i, s in enumerate(sols):
        for q in gb:
            j = sidx[frozenset(q[b] for b in s)]
            ri, rj = find(i), find(j)
            if ri != rj:
                parent[ri] = rj
    orbs = {}
    for i in range(len(sols)):
        orbs.setdefault(find(i), []).append(i)
    Sreps = [sols[min(v)] for v in orbs.values()]
    print('direction classes:', len(Sreps), sorted(len(v) for v in orbs.values()), flush=True)
    A8 = PermutationGroup([Permutation([tid[img(p, t)] for t in tets]) for p in g0])
    assert A8.order() == 20160
    elems = [g.array_form for g in A8.generate()]
    comp = {t: B0 & ~t for t in tets}
    cases = []
    for r, Sp in enumerate(Sreps):
        S = [b for b in range(35) if b not in Sp]
        n = len(S)
        N = 1 << n
        bits = ((np.arange(N)[:, None] >> np.arange(n)) & 1).astype(np.int8)
        ok = np.ones(N, bool)
        for x in tets:
            cnt = np.zeros(N, np.int16)
            xin = np.zeros(N, np.int16)
            for k, b in enumerate(S):
                a0, a1 = bis[b]
                if pc(a0 & x) == 3:
                    cnt += bits[:, k]
                if pc(a1 & x) == 3:
                    cnt += 1 - bits[:, k]
                if a0 == comp[x]:
                    xin += bits[:, k]
                if a1 == comp[x]:
                    xin += 1 - bits[:, k]
            ok &= (cnt == 4 + 2 * xin)
        As = {frozenset(tid[bis[b][0]] if (o >> k) & 1 else tid[bis[b][1]] for k, b in enumerate(S))
              for o in np.nonzero(ok)[0].tolist()}
        Stets = {tid[bis[b][0]] for b in S} | {tid[bis[b][1]] for b in S}
        stab = [g for g in elems if all(g[t] in Stets for t in Stets)]
        seenA = set()
        nrep = 0
        for Aset in sorted(As, key=sorted):
            if Aset in seenA:
                continue
            orb = {frozenset(g[t] for t in Aset) for g in stab}
            assert orb <= As
            seenA |= orb
            cases.append((r, sorted(Aset)))
            nrep += 1
        print(f'class {r}: orientations {len(As)}, |Stab| {len(stab)}, cases {nrep}', flush=True)
    save('classes.pkl', dict(tets=tets, planes=planes, cases=cases))
    print('total cases:', len(cases))


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'setup':
        setup()
    elif cmd == 'classes':
        classes()
