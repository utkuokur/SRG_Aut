#!/usr/bin/env python3
"""Computer search: no 2-(24,8,7) design consists of 69 octads of the Golay code.

This was the first search for the statement `NoOctadFamily` (Brouwer--Calderbank) of the Lean development, on
formulas written by Python; the formulas in use are printed by Lean (srg69/tools/octads/README.md).  The search
fixes one block B0 and, up to the stabilizer 2^4:A8 of B0 in M24, the set of tetrads of B0 shared with its 20
neighbours; each of the resulting cases is sent to a pseudo-Boolean solver.

Derived facts used to strengthen the model (by hand in srg69/tools/octads/README.md):
  * any two blocks meet in 2 or 4 points; an octad outside the family is disjoint from exactly 3
    blocks and meets 26 in four points (inside: 0 and 20);
  * every sextet contains at most two blocks as unions of two tetrads (the cubic Fourier identity);
  * for every tetrad x:  m3(x) - 2 #{blocks of sextet(x) disjoint from x} = 4;
  * the 20 neighbour tetrads of a block satisfy N3(x) = 4 + 2[complement(x) is one of them], and
    their bisections meet every parallel class of hyperplanes of the complement in exactly 4.

Steps (outputs go to ./out, which git ignores):
  python3 octads.py setup      # code, M24 generators, stabilizer of B0, base model
  python3 octads.py classes    # direction sets, orientation classes (the 180 cases)
  python3 octads.py cases [i..]  # run the solver on the cases (resumable; log out/cases.log)
  python3 octads.py certify [i..]  # solve with proof log, VeriPB elaborate, CakePB check (out/certified.log)
"""
import itertools, os, pickle, random, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'out')
os.makedirs(OUT, exist_ok=True)
RS = os.path.normpath(os.path.join(HERE, '../../../../Common/ext/bin/roundingsat'))
pc = lambda m: bin(m).count('1')
FULL = (1 << 24) - 1


def opb_text(cons):
    """OPB file with the full header (needed for proof logging and cake_pb)."""
    neq = sum(1 for c in cons if ' = ' in c)
    return (f'* #variable= 759 #constraint= {len(cons)} #equal= {neq} intsize= 64\n'
            + '\n'.join(cons) + '\n')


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
    octs = golay_octads()
    S = set(octs)
    gens = m24_generators()
    for g in gens:
        assert sorted(g) == list(range(24)) and all(img(g, o) in S for o in octs)
    G = PermutationGroup([Permutation(g) for g in gens])
    assert G.order() == 244823040, G.order()
    B0 = octs[0]
    random.seed(1)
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
    write_base(octs, sextets)
    print('setup: M24 order checked, stabilizer of B0 has order 322560, base model written')


def write_base(octs, sextets):
    idx = {o: i + 1 for i, o in enumerate(octs)}
    cons = []

    def lin(terms, rhs, op='='):
        t = ' '.join(f"{'+' if v > 0 else '-'}{abs(v)} x{k}" for k, v in terms.items() if v)
        cons.append(f'{t} {op} {rhs} ;')
    for p in range(24):
        lin({idx[o]: 1 for o in octs if o >> p & 1}, 23)
    for p, q in itertools.combinations(range(24), 2):
        lin({idx[o]: 1 for o in octs if o >> p & 1 and o >> q & 1}, 7)
    nbasic = len(cons)
    for i, o in enumerate(octs):
        for o2 in octs[i + 1:]:
            if o & o2 == 0:
                lin({idx[o]: -1, idx[o2]: -1}, -1, '>=')
    for o in octs:
        t0 = {idx[b]: 1 for b in octs if o & b == 0}
        t0[idx[o]] = t0.get(idx[o], 0) + 3
        lin(t0, 3)
        t4 = {idx[b]: 1 for b in octs if pc(o & b) == 4}
        t4[idx[o]] = t4.get(idx[o], 0) + 6
        lin(t4, 26)
    for Sx in sextets:
        edges = [a | b for a, b in itertools.combinations(Sx, 2)]
        lin({idx[e]: -1 for e in edges}, -2, '>=')
        for x in Sx:
            t = {idx[b]: 1 for b in octs if pc(b & x) == 3}
            for e in edges:
                if e & x == 0:
                    t[idx[e]] = t.get(idx[e], 0) - 2
            lin(t, 4)
    with open(os.path.join(OUT, 'base.opb'), 'w') as f:
        f.write('\n'.join(cons) + '\n')
    with open(os.path.join(OUT, 'basic.opb'), 'w') as f:
        f.write('\n'.join(cons[:nbasic]) + '\n')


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


# ---------------------------------------------------------------- solver runs
def run_cases(which):
    d = load('setup.pkl')
    c = load('classes.pkl')
    octs, B0 = d['octs'], d['B0']
    idx = {o: i + 1 for i, o in enumerate(octs)}
    tets, planes, cases = c['tets'], c['planes'], c['cases']
    base = open(os.path.join(OUT, 'base.opb')).read().splitlines()
    logf = os.path.join(OUT, 'cases.log')
    done = set()
    if os.path.exists(logf):
        for line in open(logf):
            parts = line.split()
            if len(parts) > 2 and parts[1] in ('UNSATISFIABLE', 'SATISFIABLE'):
                done.add(int(parts[0]))
    TL = os.environ.get('TL', '900')
    for ci in (which or range(len(cases))):
        if ci in done:
            continue
        r, A = cases[ci]
        Aset = {tets[t] for t in A}
        cons = list(base) + [f'+1 x{idx[B0]} >= 1 ;']
        for a in tets:
            cons.append(' '.join(f'+1 x{idx[a | p]}' for p in planes[a])
                        + f' = {1 if a in Aset else 0} ;')
        a0 = tets[A[0]]
        cons.append(f'+1 x{idx[a0 | planes[a0][0]]} >= 1 ;')
        fn = os.path.join(OUT, f'case_{ci}.opb')
        with open(fn, 'w') as f:
            f.write(opb_text(cons))
        t = time.time()
        out = subprocess.run(['timeout', TL, RS, fn], capture_output=True, text=True).stdout
        st = [l for l in out.splitlines() if l.startswith('s ')]
        res = st[0].split()[1] if st else 'TIMEOUT'
        with open(logf, 'a') as f:
            f.write(f'{ci} {res} class={r} {time.time() - t:.1f}s\n')
        print(ci, res, f'{time.time() - t:.1f}s', flush=True)
        os.remove(fn)


# ---------------------------------------------------------------- certified runs
def case_constraints(ci, d, c, base):
    octs, B0 = d['octs'], d['B0']
    idx = {o: i + 1 for i, o in enumerate(octs)}
    tets, planes, cases = c['tets'], c['planes'], c['cases']
    r, A = cases[ci]
    Aset = {tets[t] for t in A}
    cons = list(base) + [f'+1 x{idx[B0]} >= 1 ;']
    for a in tets:
        cons.append(' '.join(f'+1 x{idx[a | p]}' for p in planes[a])
                    + f' = {1 if a in Aset else 0} ;')
    a0 = tets[A[0]]
    cons.append(f'+1 x{idx[a0 | planes[a0][0]]} >= 1 ;')
    return r, cons


def certify_cases(which):
    """Refute each case with RoundingSat (proof log), elaborate with VeriPB, check with CakePB.
    One line per case in out/certified.log: case, class, verdicts, times, SHA-256 of model and
    elaborated proof.  The proofs are deleted afterwards (they can be regenerated)."""
    import hashlib
    BIN = os.path.dirname(RS)
    d = load('setup.pkl')
    c = load('classes.pkl')
    base = open(os.path.join(OUT, 'base.opb')).read().splitlines()
    logf = os.path.join(OUT, 'certified.log')
    done = set()
    if os.path.exists(logf):
        for line in open(logf):
            if 'cake_pb=VERIFIED' in line:
                done.add(int(line.split()[0]))
    sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
    for ci in (which or range(len(c['cases']))):
        if ci in done:
            continue
        r, cons = case_constraints(ci, d, c, base)
        fn = os.path.join(OUT, f'cert_{ci}.opb')
        pf, ef = fn[:-4] + '.pbp', fn[:-4] + '.elab.pbp'
        with open(fn, 'w') as f:
            f.write(opb_text(cons))
        t0 = time.time()
        rs = subprocess.run([RS, fn, f'--proof-log={pf}'], capture_output=True, text=True).stdout
        t1 = time.time()
        vp = subprocess.run([f'{BIN}/veripb', '--elaborate', ef, fn, pf], capture_output=True, text=True).stdout
        t2 = time.time()
        ck = subprocess.run([f'{BIN}/cake_pb', fn, ef], capture_output=True, text=True).stdout
        t3 = time.time()
        v = lambda out, key: 'VERIFIED' if key in out else 'FAILED'
        line = (f"{ci} class={r} rs={'UNSAT' if 's UNSATISFIABLE' in rs else 'NOT-UNSAT'} "
                f"veripb={v(vp, 's VERIFIED UNSATISFIABLE')} cake_pb={v(ck, 's VERIFIED UNSATISFIABLE')} "
                f"times={t1 - t0:.1f}/{t2 - t1:.1f}/{t3 - t2:.1f}s opb={sha(fn)[:16]} "
                f"proof={sha(ef)[:16] if os.path.exists(ef) else '-'} "
                f"size={os.path.getsize(ef) // 1000 if os.path.exists(ef) else 0}kB")
        with open(logf, 'a') as f:
            f.write(line + '\n')
        print(line, flush=True)
        for p in (fn, pf, ef):
            if os.path.exists(p):
                os.remove(p)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'setup':
        setup()
    elif cmd == 'classes':
        classes()
    elif cmd == 'cases':
        run_cases([int(a) for a in sys.argv[2:]])
    elif cmd == 'certify':
        certify_cases([int(a) for a in sys.argv[2:]])
