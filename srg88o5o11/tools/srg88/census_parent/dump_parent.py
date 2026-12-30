#!/usr/bin/env python3
"""Census inside a maximal even overlattice M of the census lattice: candidates.

In M (even, rank 9): m = s/16 has norm 22 and m/2 lies in the dual; a fixed vertex is a vector a of norm 4 with
<m, a> = 4; a moving orbit is a vector u of norm 40 (coclique) or 30 (5-cycle) with <m, u> = 20.  Writes, for every
orbit of the automorphism group on the vectors m: representatives of the orbits of (a subgroup of) the stabiliser
of m on the triples of mutually orthogonal vectors a, and the vectors u.

  dump_parent.py GRAM.txt OUT.json        (Python with cypari2, e.g. Sage's; PARI_STACK=bytes for a larger stack)
"""
import sys, json, random, itertools
import numpy as np
from cypari2 import Pari
import os
pari = Pari(); pari.allocatemem(int(float(os.environ.get("PARI_STACK", 6e9))))
Gl = [list(map(int, l.split())) for l in open(sys.argv[1])]; n = len(Gl); Gn = np.array(Gl, dtype=np.int64)
G = pari.matrix(n, n, [x for r in Gl for x in r]); D = int(G.matdet()); Gi_p = D * G**(-1)
Gi = np.array([[int(Gi_p[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)      # D * G^-1
def short(M, B, dim):
    V = pari(M).qfminim(B, None, 0)[2]; k = int(pari.matsize(V)[1])
    return np.array([[int(V[i, j]) for i in range(dim)] for j in range(k)], dtype=np.int64).reshape(k, dim)
S = short(G, 22, n); S = np.concatenate([S, -S]); nr = np.einsum("ij,jk,ik->i", S, Gn, S)
ms = S[(nr == 22) & (((S @ Gn) % 2) == 0).all(axis=1)]; A4 = S[nr == 4]
if len(ms) == 0:                                              # no vector m at all: nothing to search
    json.dump(dict(G=Gl, D=D, Gi=Gi.tolist(), aut_order=None, cases=[]), open(sys.argv[2], "w"))
    print(dict(vectors_m=0)); sys.exit(0)
aut = pari(G).qfauto(); order = int(aut[0])
gens = [np.array([[int(g[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64) for g in aut[1]]
for g in gens: assert (g.T @ Gn @ g == Gn).all()
inv = lambda T: (Gi @ T.T @ Gn) // D                                           # inverse of an automorphism
idx = {r.tobytes(): i for i, r in enumerate(ms)}; seen = [False] * len(ms); cases = []; rng = random.Random(7)
for i0 in range(len(ms)):
    if seen[i0]: continue
    seen[i0] = True; tr = {i0: np.eye(n, dtype=np.int64)}; queue = [i0]                # tr[j] m = ms[j]
    for j in queue:
        for g in gens:
            k = idx[(g @ ms[j]).tobytes()]
            if k not in tr: tr[k] = g @ tr[j]; seen[k] = True; queue.append(k)
    m = ms[i0]; mu = Gn @ m; stab = []
    for _ in range(4000):
        if len(stab) >= 60: break
        j = rng.choice(queue); g = rng.choice(gens); k = idx[(g @ ms[j]).tobytes()]
        s = inv(tr[k]) @ g @ tr[j]
        if (s == np.eye(n, dtype=np.int64)).all(): continue
        assert (s @ m == m).all() and (s.T @ Gn @ s == Gn).all(); stab.append(s)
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
    V = short(pari.matrix(n + 1, n + 1, [int(x) for x in H.flatten()]), 40, n + 1)
    V = V[V[:, n] != 0]; V = V * np.sign(V[:, n])[:, None]; U = V[:, :n]; nu = np.einsum("ij,jk,ik->i", U, Gn, U)
    assert ((U @ mu) == 20).all()
    cases.append(dict(m=m.tolist(), orbit_of_m=len(queue), stabiliser_generators=len(stab), A=len(A), triples=len(triples),
                      triple_reps=[[A[i].tolist() for i in t] for t in reps], triple_orbit_sizes=sizes,
                      U40=U[nu == 40].tolist(), U30=U[nu == 30].tolist()))
    print(dict(m=m.tolist(), orbit_of_m=len(queue), A=len(A), triples=len(triples), triple_orbits=len(reps), U40=int((nu == 40).sum()), U30=int((nu == 30).sum())), flush=True)
json.dump(dict(G=Gl, D=D, Gi=Gi.tolist(), aut_order=order, cases=cases), open(sys.argv[2], "w"))
