#!/usr/bin/env python3
"""Data of the case split in the coordinates of the vendored Sphere-Packing code (for the Lean bridge).

Output runs/octads/spdata.pkl with:
  b0          mask of the fixed member B0
  lvl0        {octad mask: perm}  with perm(octad) = B0
  tets        the 70 tetrad masks of B0;  side(a) = the side of a's bisection containing the lowest point of B0
  sets        list of (L, perm): L = 15 tetrad masks (one side per unchosen bisection), perm fixes B0 and maps the
              bisections of L onto those of the representative of L's class
  reps        the representatives (lists L) of the 5 classes, in class order;  setclass[i] = class of sets[i]
  orients     per class r: list of (o, perm, j): o = 20 chosen tetrads, perm fixes B0, maps o onto orep[r][j]
  orep        per class: the orientation representatives (lists of 20 tetrads)
  trans       the 16 translations (fix B0 pointwise)
  cases       list of (r, j, a0, planes): a0 = first tetrad of orep[r][j], planes = the 4 masks a0|pi
A permutation p is the list of images of 0..23 (p[i] = image of i)."""
import itertools, os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
import sp_code
pc = O.pc
FULL = (1 << 24) - 1

def img(p, m): return sum(1 << p[i] for i in range(24) if m >> i & 1)
def compose(p, q): return [p[q[i]] for i in range(24)]          # (p ∘ q)(i) = p(q(i))
def inverse(p):
    r = [0] * 24
    for i, j in enumerate(p): r[j] = i
    return r

def word_perm(G, w):
    p = list(range(24))
    for g in w: p = compose(p, G[g])
    return p

def main():
    phi = O.load('sp_phi.pkl')['phi']
    rows, octs = sp_code.sp_octads()
    S = set(octs)
    gens = [[phi[g[inverse(phi)[i]]] for i in range(24)] for g in O.m24_generators()]
    for g in gens:
        assert sorted(g) == list(range(24)) and all(img(g, o) in S for o in octs)
    gens_all = gens + [inverse(g) for g in gens]
    qr = O.load('setup.pkl')
    b0 = img(phi, qr['B0'])
    assert b0 in S
    # level 0: BFS from B0 over octads; g maps B0 to the octad, store its inverse
    ninv = len(gens)
    inv_m24 = lambda i: (i + ninv) % (2 * ninv)          # gens_all = gens + inverses
    path = {b0: []}
    frontier = [b0]
    while frontier:
        nxt = []
        for o in frontier:
            for gi, g in enumerate(gens_all):
                o2 = img(g, o)
                if o2 not in path:
                    path[o2] = path[o] + [gi]
                    nxt.append(o2)
        frontier = nxt
    assert len(path) == 759
    lvl0 = {o: [inv_m24(gi) for gi in P] for o, P in path.items()}   # word sending o to b0
    assert all(img(word_perm(gens_all, w), o) == b0 for o, w in lvl0.items())
    # stabilizer of B0: random products until the tetrad action has 20160 elements, lifts recorded
    Bpts = [i for i in range(24) if b0 >> i & 1]
    tets = [sum(1 << i for i in c) for c in itertools.combinations(Bpts, 4)]
    tid = {t: i for i, t in enumerate(tets)}
    low = min(Bpts)
    side = {a: (a if a >> low & 1 else b0 ^ a) for a in tets}
    from sympy.combinatorics import Permutation, PermutationGroup
    from sympy.core.random import seed
    G = PermutationGroup([Permutation(g) for g in gens])
    seed(7)
    stab = []
    while len(stab) < 12:
        g = G.random().array_form
        if img(g, b0) == b0: stab.append(g)
    lifts = {tuple(range(70)): list(range(24))}
    liftw = {tuple(range(70)): []}
    kernel = {tuple(range(24))}
    frontier = [(list(range(24)), [])]
    sg = stab + [inverse(g) for g in stab]
    nst = len(stab)
    inv_sg = lambda i: (i + nst) % (2 * nst)
    while frontier:
        nxt = []
        for h, wh in frontier:
            for gi, g in enumerate(sg):
                h2 = compose(g, h)
                act = tuple(tid[img(h2, t)] for t in tets)
                if act not in lifts:
                    lifts[act] = h2
                    liftw[act] = [gi] + wh
                    nxt.append((h2, [gi] + wh))
                elif len(kernel) < 16:
                    t = compose(inverse(lifts[act]), h2)      # acts trivially on the tetrads of B0
                    kernel.add(tuple(t))
        frontier = nxt
    assert len(lifts) == 20160, len(lifts)
    lift_list = list(lifts.values())
    lift_words = [liftw[a] for a in lifts]
    assert all(word_perm(sg, w) == h for h, w in zip(lift_list, lift_words))
    # translations: close the elements found under composition
    trans = set(kernel)
    changed = True
    while changed:
        changed = False
        for a in list(trans):
            for b in list(trans):
                c = tuple(compose(list(a), list(b)))
                if c not in trans: trans.add(c); changed = True
    assert len(trans) == 16, len(trans)
    trans = [list(t) for t in trans]
    assert all(all(t[i] == i for i in Bpts) for t in trans)
    # bisections, planes, hyperplane classes
    K = FULL & ~b0
    planes = {a: sorted(o & ~a for o in octs if o & a == a and o != b0) for a in tets}
    hyp = [o for o in octs if o & b0 == 0]
    bis = sorted({side[a] for a in tets})
    assert len(bis) == 35
    cls, seen = [], set()
    for h in hyp:
        if h not in seen:
            seen |= {h, K & ~h}; cls.append((h, K & ~h))
    inc = [[1 if all((p & ~h) == 0 or (p & ~hb) == 0 for p in planes[a]) else 0 for (h, hb) in cls] for a in bis]
    sols = []
    def dfs(i, chosen, cnt, k):
        if k == 15:
            if all(c == 3 for c in cnt): sols.append(tuple(chosen))
            return
        if 35 - i < 15 - k: return
        if all(cnt[w] + inc[i][w] <= 3 for w in range(15)):
            for w in range(15): cnt[w] += inc[i][w]
            chosen.append(i); dfs(i + 1, chosen, cnt, k + 1); chosen.pop()
            for w in range(15): cnt[w] -= inc[i][w]
        dfs(i + 1, chosen, cnt, k)
    dfs(0, [], [0] * 15, 0)
    assert len(sols) == 5320
    setkey = lambda L: frozenset(side[t] for t in L)
    allsets = {frozenset(bis[b] for b in s) for s in sols}
    # orbits of sets with a perm to the representative (BFS over lifts would be large; use generators of the stabilizer)
    rep_of, perm_of = {}, {}
    reps = []
    for s in sorted(allsets, key=sorted):
        if s in rep_of: continue
        rep = s; reps.append(sorted(rep))
        rep_of[s] = rep; perm_of[s] = []
        frontier = [s]
        while frontier:
            nxt = []
            for t in frontier:
                for gi, g in enumerate(sg):
                    t2 = frozenset(side[img(g, a)] for a in t)
                    if t2 not in rep_of:
                        rep_of[t2] = rep
                        perm_of[t2] = perm_of[t] + [inv_sg(gi)]     # word sending t2 to rep
                        nxt.append(t2)
            frontier = nxt
    assert len(reps) == 5 and len(rep_of) == 5320
    for t in allsets:
        p = word_perm(sg, perm_of[t])
        assert frozenset(side[img(p, a)] for a in t) == rep_of[t]
        assert img(p, b0) == b0
    sets = [(sorted(t), perm_of[t]) for t in sorted(allsets, key=sorted)]
    repidx = {frozenset(r): i for i, r in enumerate(reps)}
    setclass = [repidx[rep_of[frozenset(L)]] for L, _ in sets]
    # orientations per class
    comp = {t: b0 ^ t for t in tets}
    orients, orep = [], []
    for r, R in enumerate(reps):
        Sch = [b for b in bis if b not in R]   # chosen bisections (sides)
        valid = []
        for bits in range(1 << 20):
            A = [Sch[k] if bits >> k & 1 else comp[Sch[k]] for k in range(20)]
            Aset = set(A)
            ok = True
            for x in tets:
                n3 = sum(1 for a in A if pc(a & x) == 3)
                if n3 != 4 + 2 * (comp[x] in Aset): ok = False; break
            if ok: valid.append(frozenset(A))
        stabS = [(h, w) for h, w in zip(lift_list, lift_words)
                 if frozenset(side[img(h, a)] for a in R) == frozenset(R)]
        seen, reps_o, entries = {}, [], []
        for A in sorted(valid, key=sorted):
            if A in seen: continue
            j = len(reps_o); reps_o.append(sorted(A))
            for h, w in stabS:
                B = frozenset(img(h, a) for a in A)
                if B not in seen:
                    seen[B] = (j, [inv_sg(g) for g in reversed(w)])   # the word of h^{-1}: B back onto A
        assert set(seen) == set(valid)
        for A in sorted(valid, key=sorted):
            j, w = seen[A]
            p = word_perm(sg, w)
            assert frozenset(img(p, a) for a in A) == frozenset(reps_o[j]) and img(p, b0) == b0
            entries.append((sorted(A), w, j))
        orients.append(entries); orep.append(reps_o)
        print(f'class {r}: {len(valid)} orientations, {len(reps_o)} representatives', flush=True)
    # cases
    cases = []
    for r in range(5):
        for j, o in enumerate(orep[r]):
            a0 = o[0]
            pls = sorted(a0 | p for p in planes[a0])
            for P in pls:
                assert any(img(t, P) == pls[0] for t in trans)
            cases.append((r, j, a0, pls))
    assert len(cases) == 180
    O.save('spdata.pkl', dict(b0=b0, rows=rows, lvl0=lvl0, tets=tets, side=side, sets=sets, setclass=setclass,
                              reps=reps, orients=orients, orep=orep, trans=trans, cases=cases, gens=gens,
                              m24gens=gens_all, g0gens=sg))
    from collections import Counter
    print('word lengths: lvl0', Counter(len(w) for w in lvl0.values()), 'sets', Counter(len(w) for _, w in sets),
          'orients', Counter(len(w) for e in orients for _, w, _ in e))
    print('spdata written:', len(sets), 'sets,', sum(len(e) for e in orients), 'orientations,', len(cases), 'cases')

if __name__ == '__main__':
    main()
