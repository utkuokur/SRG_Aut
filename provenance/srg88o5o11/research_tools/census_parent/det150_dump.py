#!/usr/bin/env python3
"""Determinant 150: candidates in a complement C = (A4 + A2)^perp of rank 10 (det150_place.sage).

M = C ∩ v^perp for a vector v of norm 10.  As dump_parent.py, with the lattice C instead of M: the vectors m (norm 22)
up to the automorphisms of C, the triples of fixed-vertex vectors (norm 4, <m, a> = 4, mutually orthogonal) up to
(a subgroup of) the stabiliser of m, the vectors u (norm 30, 40, <m, u> = 20), and the vectors v (norm 10,
<m, v> = 0, with m/2 in the dual of C ∩ v^perp and det(C ∩ v^perp) = 150).

  det150_dump.py C.txt OUT.json        (Python with cypari2, e.g. Sage's)
"""
import sys, json, random, os
import numpy as np
from cypari2 import Pari
VN = int(os.environ.get("VNORM", 10)); DETM = int(os.environ.get("DETM", 150))   # positive control: VNORM=2 DETM=6
pari = Pari(); pari.allocatemem(int(float(os.environ.get("PARI_STACK", 4e9))))
Gl = [list(map(int, l.split())) for l in open(sys.argv[1])]; n = len(Gl); Gn = np.array(Gl, dtype=np.int64)
G = pari.matrix(n, n, [x for r in Gl for x in r]); D = int(G.matdet()); Gi_p = D * G**(-1)
Gi = np.array([[int(Gi_p[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)
def short(M, B, dim):
    V = pari(M).qfminim(B, None, 0)[2]; k = int(pari.matsize(V)[1])
    return np.array([[int(V[i, j]) for i in range(dim)] for j in range(k)], dtype=np.int64).reshape(k, dim)
def shell(N):
    """All vectors of norm exactly N (both signs), filtered inside PARI."""
    gs = "[" + ";".join(",".join(map(str, r)) for r in Gl) + "]"
    flat = pari(f"my(G={gs}, V=qfminim(G,{N},,0)[3]); V=select(v->qfeval(G,v)=={N}, Vec(V)); if(#V, concat(V), [])")
    X = np.array(json.loads(str(flat).rstrip("~")), dtype=np.int64).reshape(-1, n)
    return np.concatenate([X, -X])
ms = shell(22); A4 = shell(4); V10 = shell(VN)
aut = pari(G).qfauto(); order = int(aut[0])
gens = [np.array([[int(g[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64) for g in aut[1]]
for g in gens: assert (g.T @ Gn @ g == Gn).all()
inv = lambda T: (Gi @ T.T @ Gn) // D
def perp_ok(m, v):
    """det(C ∩ v^perp) = 150 and <m, x> even on C ∩ v^perp."""
    K = pari.matrix(1, n, [int(x) for x in (Gn @ v)]).matkerint()
    B = np.array([[int(K[i, j]) for j in range(n - 1)] for i in range(n)], dtype=np.int64)
    GM = B.T @ Gn @ B; d = int(pari.matrix(n - 1, n - 1, [int(x) for x in GM.flatten()]).matdet())
    return d == DETM and ((m @ Gn @ B) % 2 == 0).all()
idx = {r.tobytes(): i for i, r in enumerate(ms)}; seen = [False] * len(ms); cases = []; rng = random.Random(7)
print(dict(aut_order=order, m_vectors=len(ms), norm4=len(A4), norm10=len(V10)), flush=True)
for i0 in range(len(ms)):
    if seen[i0]: continue
    seen[i0] = True; par = {i0: None}; queue = [i0]            # par[k] = (j, g): ms[k] = gens[g] ms[j]
    for j in queue:
        for gi, g in enumerate(gens):
            k = idx[(g @ ms[j]).tobytes()]
            if k not in par: par[k] = (j, gi); seen[k] = True; queue.append(k)
    def tr(k):                                                 # tr(k) m = ms[k]
        path = []
        while par[k] is not None: j, gi = par[k]; path.append(gi); k = j
        T = np.eye(n, dtype=np.int64)
        for gi in reversed(path): T = gens[gi] @ T
        return T
    m = ms[i0]; mu = Gn @ m; stab = []
    for _ in range(4000):
        if len(stab) >= 60: break
        j = rng.choice(queue); g = rng.choice(gens); k = idx[(g @ ms[j]).tobytes()]
        s = inv(tr(k)) @ g @ tr(j)
        if (s == np.eye(n, dtype=np.int64)).all(): continue
        assert (s @ m == m).all() and (s.T @ Gn @ s == Gn).all(); stab.append(s)
    Vm = [v for v in V10[(V10 @ mu) == 0] if perp_ok(m, v)]
    if not Vm:
        print(dict(m=m.tolist(), orbit_of_m=len(queue), V=0), flush=True); continue
    Vm = np.array(Vm)
    A = A4[(A4 @ mu) == 4]; ia = {r.tobytes(): i for i, r in enumerate(A)}
    perms = [[ia[(s @ a).tobytes()] for a in A] for s in stab]
    ip = A @ Gn @ A.T; nb = [set(np.nonzero(ip[i] == 0)[0].tolist()) for i in range(len(A))]
    triples = [(i, j, k) for i in range(len(A)) for j in nb[i] if j > i for k in (nb[i] & nb[j]) if k > j]
    lab = {}; reps = []; sizes = []
    for t in triples:
        if t in lab: continue
        lab[t] = len(reps); st = [t]; sz = 0
        while st:
            x = st.pop(); sz += 1
            for p in perms:
                y = tuple(sorted((p[x[0]], p[x[1]], p[x[2]])))
                if y not in lab: lab[y] = len(reps); st.append(y)
        reps.append(t); sizes.append(sz)
    lam = 41; H = np.zeros((n + 1, n + 1), dtype=np.int64)
    H[:n, :n] = Gn + lam * np.outer(mu, mu); H[:n, n] = H[n, :n] = -20 * lam * mu; H[n, n] = 400 * lam
    hs = "[" + ";".join(",".join(map(str, r)) for r in H.tolist()) + "]"
    flat = pari(f"my(L=List()); forqfvec(v, {hs}, 40, if(v[{n + 1}], listput(L, v[{n + 1}] * v))); if(#L, concat(Vec(L)), [])")
    W = np.array(json.loads(str(flat).rstrip("~")), dtype=np.int64).reshape(-1, n + 1)
    U = W[:, :n]; nu = np.einsum("ij,jk,ik->i", U, Gn, U)
    assert ((U @ mu) == 20).all()
    cases.append(dict(m=m.tolist(), orbit_of_m=len(queue), A=len(A), triples=len(triples),
                      triple_reps=[[A[i].tolist() for i in t] for t in reps], triple_orbit_sizes=sizes,
                      U40=U[nu == 40].tolist(), U30=U[nu == 30].tolist(), V=Vm.tolist()))
    print(dict(m=m.tolist(), orbit_of_m=len(queue), A=len(A), triples=len(triples), triple_orbits=len(reps),
               U40=int((nu == 40).sum()), U30=int((nu == 30).sum()), V=len(Vm)), flush=True)
json.dump(dict(G=Gl, D=D, Gi=Gi.tolist(), aut_order=order, cases=cases), open(sys.argv[2], "w"))
