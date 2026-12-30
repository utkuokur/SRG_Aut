#!/usr/bin/env python3
"""Order 5: search a Hermitian lattice over Z[zeta_5] for the orbit vectors of an orbit matrix.  Integer arithmetic.

The lattice is given by export_classes.jl through its trace form b(x, y) = Tr(h(x, y) / (2 - zeta - zeta^-1)): Gram
matrix G in a Z-basis, the matrix Z of multiplication by zeta, generators of the automorphism group, and the vectors
whose self-pattern is that of a moving orbit.  For vectors x, y the four integers b(x, zeta^d y), d = 0..3, determine
h(x, y); for a block D (x_s adjacent to g^d x_t for d in D) the orbit vectors satisfy h(v_s, v_t) = - sum_{d in D} zeta^d,
that is b(v_s, zeta^d v_t) = -2 [d in D] + #{e in D : e - d = +-2}.

Search: v_0 runs over representatives of the orbits of the automorphism group on the vectors of the right type, the
blocks D_0t are normalised by rotations (least among their translates), the other orbit vectors are chosen by
backtracking with forward checking on the pairs.  The orbit with the fewest candidates is chosen first, and only one
candidate from each orbit of (a subgroup of) the stabiliser of v_0 is tried for it.  The pair conditions are necessary
conditions only; every complete set is then tested exactly (M^2 = 9M over Z[zeta_5], and the graph it defines).

Environment: FS_SIZES=1 only prints the candidate numbers for every v_0; FS_NOSYM=1 switches the stabiliser reduction off; FS_COUNT=1 counts all complete sets (weighted by the
stabiliser orbits), for comparing the two.

  frame_search_z.py CLASS_PREFIX OM.json FIRST LAST        (CLASS_PREFIX.json, CLASS_PREFIX.vec; matrices FIRST..LAST-1)
"""
import sys, os, json, itertools, time, random, numpy as np
SYM = os.environ.get("FS_NOSYM") is None; COUNT = os.environ.get("FS_COUNT") is not None
LIMIT = int(os.environ.get("FS_LIMIT", 20000000))
def tval(k): return (2, 0, -1, -1, 0)[k % 5]
def pat(D): return tuple(-sum(tval(e - d) for e in D) for d in range(4))
def code(p): return sum((int(p[d]) + 32) << (6 * d) for d in range(4))
SUB = {q: [D for D in itertools.combinations(range(5), q)] for q in range(6)}
def least(D): return all(sorted(D) <= sorted((d + r) % 5 for d in D) for r in range(5))
ALLOWED = {q: np.array(sorted({code(pat(D)) for D in SUB[q]}), dtype=np.int32) for q in range(6)}
ALLOWED_MIN = {q: np.array(sorted({code(pat(D)) for D in SUB[q] if least(D) or q in (0, 5)}), dtype=np.int32) for q in range(6)}
BLOCK = {code(pat(D)): D for q in range(1, 5) for D in SUB[q]}
assert len(BLOCK) == 30 and code(pat(())) == code(pat(tuple(range(5)))) and code(pat(())) not in BLOCK

pref = sys.argv[1]; C = json.load(open(pref + ".json"))
G = np.array(C["G"], dtype=np.int64); Z = np.array(C["Z"], dtype=np.int64); gens = [np.array(g, dtype=np.int64) for g in C["gens"]]
raw = np.fromfile(pref + ".vec", dtype=np.int8).reshape(-1, 25)
X = np.concatenate([raw[:, 1:], -raw[:, 1:]]); ty = np.concatenate([raw[:, 0], raw[:, 0]])
Zp = [np.eye(24, dtype=np.int64)]
for _ in range(3): Zp.append(Zp[-1] @ Z)
A = [G @ P.T for P in Zp]; Af = [a.astype(np.float64) for a in A]          # b(x, zeta^d y) = x A_d y^T
POOL = {0: np.ascontiguousarray(X[ty == 0]), 2: np.ascontiguousarray(X[(ty == 1) | (ty == 2)]), 4: np.ascontiguousarray(X[ty == 3])}
def codes(S, T):                                                            # exact: small integers in float64
    S = S.astype(np.float64); T = T.astype(np.float64); out = np.zeros((len(S), len(T)), dtype=np.int32)
    for d in range(4): out += (np.rint((S @ Af[d]) @ T.T).astype(np.int32) + 32) << (6 * d)
    return out
I24 = np.eye(24, dtype=np.int64)
def inverse(g):                                                             # g has finite order
    p = g
    while True:
        q = p @ g
        if (q == I24).all(): return p
        p = q
GINV = [inverse(g) for g in gens]
def perms_on(P, mats):                                                      # the permutations of the rows of P induced by x -> x g
    idx = {r.tobytes(): i for i, r in enumerate(P)}
    return [[idx[r.tobytes()] for r in np.ascontiguousarray((P.astype(np.int64) @ g).astype(np.int8))] for g in mats]
def components(n, perms):
    lab = [-1] * n; reps = []; sizes = []
    for i in range(n):
        if lab[i] >= 0: continue
        lab[i] = len(reps); stack = [i]; sz = 0
        while stack:
            j = stack.pop(); sz += 1
            for p in perms:
                k = p[j]
                if lab[k] < 0: lab[k] = len(reps); stack.append(k)
        reps.append(i); sizes.append(sz)
    return reps, sizes
REPS = {}; PERMS = {}
def reps_for(typ):
    if typ not in REPS:
        PERMS[typ] = perms_on(POOL[typ], gens); r, s = components(len(POOL[typ]), PERMS[typ])
        assert all(C["aut_order"] % k == 0 for k in s) and sum(s) == len(POOL[typ])
        REPS[typ] = r
        print(json.dumps(dict(lattice=C["class"], aut_order=C["aut_order"], type=typ, vectors=len(POOL[typ]), orbits=len(r), orbit_sizes=sorted(s))), flush=True)
    return REPS[typ]
def stab_gens(typ, r, count=40):
    """Random Schreier generators of the stabiliser of the vector POOL[typ][r] (they generate a subgroup of it)."""
    P = POOL[typ]; perms = PERMS[typ]; par = {r: None}; orb = [r]
    for j in orb:
        for gi, p in enumerate(perms):
            k = p[j]
            if k not in par: par[k] = (j, gi); orb.append(k)
    def trans(j):                                                           # T with P[r] T = P[j], and its inverse
        path = []
        while par[j] is not None: j, gi = par[j]; path.append(gi)
        M = I24; Mi = I24
        for gi in reversed(path): M = M @ gens[gi]; Mi = GINV[gi] @ Mi
        return M, Mi
    rng = random.Random(12345 + r); out = []; tries = 0
    while len(out) < count and tries < 20 * count:
        tries += 1; j = rng.choice(orb); gi = rng.randrange(len(gens)); k = perms[gi][j]
        h = trans(j)[0] @ gens[gi] @ trans(k)[1]
        if (h == I24).all(): continue
        assert (P[r].astype(np.int64) @ h == P[r]).all() and (h @ G @ h.T == G).all() and (h @ Z == Z @ h).all()
        out.append(h)
    return out, len(orb)

def polymul(a, b):
    c = [0] * 5
    for i in range(5):
        for j in range(5): c[(i + j) % 5] += a[i] * b[j]
    return c
def check_solution(Q0, f, order, Dm):
    """Dm[s][t]: block in the search order.  Exact test of M^2 = 9M, then the graph with its fixed vertices."""
    m = len(order)
    M = [[[3 * (s == t and e == 0) - (e in Dm[s][t]) for e in range(5)] for t in range(m)] for s in range(m)]
    herm = all(sorted(Dm[t][s]) == sorted((-d) % 5 for d in Dm[s][t]) for s in range(m) for t in range(m))
    frame = True
    for s in range(m):
        for t in range(m):
            acc = [0] * 5
            for u in range(m):
                p = polymul(M[s][u], M[u][t])
                for e in range(5): acc[e] += p[e]
            r = [acc[e] - 9 * M[s][t][e] for e in range(5)]
            if len(set(r)) != 1: frame = False
    n = f + 5 * m; Ad = np.zeros((n, n), dtype=np.int64)
    for a in range(f):
        for b in range(f): Ad[a, b] = Q0[a][b]
        for t in range(m):
            if Q0[a][f + order[t]]: Ad[a, f + 5 * t: f + 5 * t + 5] = 1; Ad[f + 5 * t: f + 5 * t + 5, a] = 1
    for s in range(m):
        for t in range(m):
            for i in range(5):
                for d in Dm[s][t]: Ad[f + 5 * s + i, f + 5 * t + (i + d) % 5] = 1
    k = int(Ad[0].sum()); P = Ad @ Ad; sym = bool((Ad == Ad.T).all()); srg = False
    if sym and (Ad.sum(axis=1) == k).all():
        adj = [(i, j) for i in range(n) for j in range(i + 1, n) if Ad[i, j]]; non = [(i, j) for i in range(n) for j in range(i + 1, n) if not Ad[i, j]]
        la = {int(P[i, j]) for i, j in adj}; mu = {int(P[i, j]) for i, j in non}
        if len(la) == 1 and len(mu) == 1: srg = [n, k, la.pop(), mu.pop()]
    return dict(hermitian=herm, frame=frame, srg=srg)

def search(Q0, f, idx):
    m = len(Q0) - f; Qm = [[Q0[f + a][f + b] for b in range(m)] for a in range(m)]
    typ0 = min(Qm[a][a] for a in range(m))
    r0 = max((a for a in range(m) if Qm[a][a] == typ0), key=lambda a: sum(1 for b in range(m) if b != a and 0 < Qm[a][b] < 5))
    order = [r0] + [a for a in range(m) if a != r0]
    Q = [[Qm[a][b] for b in order] for a in order]
    P0 = POOL[Q[0][0]]; found = 0
    for vi, r in enumerate(reps_for(Q[0][0])):
        t0 = time.time(); v0 = P0[r:r + 1]; cand = {}
        for t in range(1, m):
            P = POOL[Q[t][t]]; cand[t] = P[np.isin(codes(v0, P)[0], ALLOWED_MIN[Q[0][t]])]
        sizes = [len(cand[t]) for t in range(1, m)]
        if os.environ.get("FS_SIZES"):
            print(json.dumps(dict(matrix=idx, v0=vi, candidates=sizes)), flush=True); continue
        if min(sizes) == 0:
            print(json.dumps(dict(matrix=idx, v0=vi, candidates=sizes, nodes=0, complete_sets=0, finished=True)), flush=True); continue
        tabs = {}
        def tab(s, t):
            if (s, t) not in tabs: tabs[(s, t)] = np.isin(codes(cand[s], cand[t]), ALLOWED[Q[s][t]])
            return tabs[(s, t)]
        t1 = min(cand, key=lambda t: len(cand[t]))                          # first orbit: fewest candidates
        if SYM:
            H, orb0 = stab_gens(Q[0][0], r); c1 = np.ascontiguousarray(cand[t1])
            first, weight = components(len(c1), perms_on(c1, H))
        else: first = list(range(len(cand[t1]))); weight = [1] * len(first)
        nodes = [1]; sols = []; nsol = [0]
        def stop(): return nodes[0] > LIMIT or (not COUNT and len(sols) >= 3)
        def dfs(masks, chosen, w):
            nodes[0] += 1
            if not masks:
                nsol[0] += w
                if len(sols) < 3: sols.append(dict(chosen))
                return
            if stop(): return
            t = min(masks, key=lambda u: int(masks[u].sum()))
            for k in np.nonzero(masks[t])[0]:
                new = {}; ok = True
                for u in masks:
                    if u == t: continue
                    T = tab(t, u) if t < u else tab(u, t).T
                    mu = masks[u] & T[k]
                    if not mu.any(): ok = False; break
                    new[u] = mu
                if ok:
                    chosen[t] = int(k); dfs(new, chosen, w); del chosen[t]
                if stop(): return
        rows1 = {u: np.isin(codes(cand[t1][first], cand[u]), ALLOWED[Q[t1][u]]) for u in cand if u != t1}
        for i, (k, w) in enumerate(zip(first, weight)):
            if all(rows1[u][i].any() for u in rows1): dfs({u: rows1[u][i] for u in rows1}, {t1: int(k)}, w)
            if stop(): break
        rec = dict(matrix=idx, v0=vi, candidates=sizes, first=[len(cand[t1]), len(first)], nodes=nodes[0], complete_sets=nsol[0] if COUNT else len(sols),
                   finished=not stop(), seconds=round(time.time() - t0, 1))
        checks = []
        for s in sols:
            W = np.concatenate([v0] + [cand[t][s[t]:s[t] + 1] for t in range(1, m)]); cc = codes(W, W)
            Dm = [[() if s_ == t_ and Q[s_][s_] == 0 else (tuple(range(5)) if Q[s_][t_] == 5 and s_ != t_ else (() if Q[s_][t_] == 0 and s_ != t_ else None))
                   for t_ in range(m)] for s_ in range(m)]
            for s_ in range(m):
                for t_ in range(m):
                    if Dm[s_][t_] is not None: continue
                    if s_ == t_:                                              # diagonal: read the type from the self-pattern
                        p = tuple(int(x) for x in ((W[s_:s_ + 1] @ A[d] @ W[s_:s_ + 1].T)[0, 0] for d in range(3)))
                        Dm[s_][t_] = {(6, -1, -2): (1, 4), (8, 1, -5): (2, 3), (8, 0, -4): (1, 2, 3, 4)}[p]
                    else: Dm[s_][t_] = BLOCK[int(cc[s_, t_])]
            ck = check_solution(Q0, f, order, Dm); ck["blocks"] = [[list(Dm[a][b]) for b in range(m)] for a in range(m)]; ck["order"] = order
            checks.append(ck)
        if checks:
            rec["checks"] = [{k: v for k, v in c.items() if k not in ("blocks", "order")} for c in checks]; rec["first_solution"] = checks[0]
            found += nsol[0] if COUNT else len(sols)
        print(json.dumps(rec), flush=True)
    return found

d = json.load(open(sys.argv[2])); f = d["f"]
lo = int(sys.argv[3]); hi = int(sys.argv[4]) if len(sys.argv) > 4 else lo + 1
for idx in range(lo, hi):
    t0 = time.time(); n = search(d["matrices"][idx], f, idx)
    print(json.dumps(dict(matrix=idx, lattice=C["class"], done=True, complete_sets=n, seconds=round(time.time() - t0, 1))), flush=True)
