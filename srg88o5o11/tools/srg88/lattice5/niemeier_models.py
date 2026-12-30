#!/usr/bin/env python3
"""The configuration search inside the three explicit models N_A (A4^6), N_E (E8^3), N_L (Leech).

Coordinates are those of the Lean files: a vector g is given by psi(g) in Q^24 (psi_{a,j} = B(g, zeta^j r_a), index
4a + j), the form is 5 B(g, g') = sum_a psi_a^T adj psi'_a (CoxBlocks.adjM), zeta shifts each block
((zeta psi)_{a,0} = -(psi_{a,0} + ... + psi_{a,3}), (zeta psi)_{a,j} = psi_{a,j-1}), and
  N_A = {psi in Z^24 : kappa(psi) in graph AX},   N_E = {... graph AE}       (BlockGlue.roots_model_canon)
  N_L = {g : g - k rho in N_A, B(rho, g - k rho) in Z for some k},  5 psi(rho) = psi5L    (LeechModel.leech_model)
with kappa_a = sum_j (j + 1) psi_{a,j} mod 5 and graph A: kappa_{3+k} = sum_i kappa_i A[i][k].

Writes, for each model, MODEL.json in the format of export_classes.jl (Gram matrix G of B in an LLL-reduced Z-basis,
zeta as x -> x Z, generators of the automorphisms commuting with zeta) and MODEL.vec (vectors of the four self-patterns,
one of each pair), so that frame_search_z.py runs on them unchanged.  The vectors are enumerated under the positive
form T(x) = B(x, (2 - zeta - zeta^-1) x) = 2 B(x, x) - 2 B(x, zeta x), which is 12 (type 0), 14 (types 1, 2), 16 (type 3).

  niemeier_models.py OUTDIR [TMAX]        (Python with cypari2, e.g. Sage's; TMAX default 14: types 0-2 only)
"""
import sys, os, json
import numpy as np
from fractions import Fraction
from cypari2 import Pari
pari = Pari(); pari.allocatemem(int(float(os.environ.get("PARI_STACK", 3e9))))
out = sys.argv[1]; TMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 14; os.makedirs(out, exist_ok=True)
adj = np.array([[4, 3, 2, 1], [3, 6, 4, 2], [2, 4, 6, 3], [1, 2, 3, 4]], dtype=np.int64)
ADJ = np.kron(np.eye(6, dtype=np.int64), adj)                       # 5 B = psi^T ADJ psi'
ZP = np.zeros((24, 24), dtype=np.int64)                             # column convention: psi(zeta g) = ZP psi(g)
for a in range(6):
    for j in range(4): ZP[4 * a, 4 * a + j] = -1
    for j in range(1, 4): ZP[4 * a + j, 4 * a + j - 1] = 1
mX = [[2, 3, 1], [2, 1, 3], [1, 2, 2]]; mE = [[2, 0, 0], [0, 2, 0], [0, 0, 2]]
psi5L = [-9, 1, 1, 1, -4, 1, 1, 1, -3, 2, -3, 2, 1, 1, 1, 1, 3, -2, -2, 3, -2, 3, -2, -2]
PAT = {(6, 0, -3): 0, (6, -1, -2): 1, (8, 1, -5): 2, (8, 0, -4): 3}
def P(M): return pari.matrix(len(M), len(M[0]), [int(x) for r in M for x in r])
def NP(Mp, r, c): return np.array([[int(Mp[i, j]) for j in range(c)] for i in range(r)], dtype=np.int64)
def glue_lattice(A):
    """Columns: a Z-basis of {psi in Z^24 : kappa in graph A}."""
    C = np.zeros((3, 24), dtype=np.int64)
    for k in range(3):
        for j in range(4): C[k, 4 * (3 + k) + j] += j + 1
        for i in range(3):
            for j in range(4): C[k, 4 * i + j] -= A[i][k] * (j + 1)
    K = pari(f"lift(matkermod({P(C)}, 5))")
    H = pari.mathnf(pari.concat(K, 5 * pari.matid(24)))
    return NP(H, 24, 24)                                            # psi-coordinates of the basis (columns)
def leech_lattice(BA):
    """Columns: 5 * psi of a Z-basis of N_L (built inside 5 psi to stay integral)."""
    rho5 = np.array(psi5L, dtype=np.int64)
    # B(rho, h) for h = column of BA:  (1/5) rho^T ADJ h = (1/25) rho5^T ADJ h
    val = rho5 @ ADJ @ BA                                           # 25 B(rho, h)
    assert (val % 5 == 0).all()
    w = (val // 5) % 5                                              # B(rho, h) = w/5 mod 1
    K = pari(f"lift(matkermod({P([w.tolist()])}, 5))")            # coefficient vectors c with sum c_i w_i = 0 mod 5
    Lam = pari.mathnf(pari.concat(K, 5 * pari.matid(24)))
    Lam = BA @ NP(Lam, 24, 24)                                      # psi of a basis of Lambda_rho
    gens = np.concatenate([5 * Lam, rho5[:, None]], axis=1)
    H = pari.mathnf(P(gens.tolist()))
    return NP(H, 24, 24)
def finish(name, Bpsi, scale):
    """Bpsi: columns = scale * psi of a basis.  Gram, LLL, zeta, automorphisms, vectors."""
    Bq = [[Fraction(int(x), scale) for x in r] for r in Bpsi]
    G = (Bpsi.T @ ADJ @ Bpsi)
    assert (G % (5 * scale * scale) == 0).all(); G = G // (5 * scale * scale)
    assert all(G[i, i] % 2 == 0 for i in range(24)) and int(P(G).matdet()) == 1
    U = NP(P(G).qflllgram(), 24, 24); G = U.T @ G @ U; Bpsi = Bpsi @ U
    Bi = P(Bpsi) ** -1
    Zc = NP(Bi * P(ZP @ Bpsi), 24, 24)                              # zeta in the new basis, column convention
    assert (Zc.T @ G @ Zc == G).all() and (np.linalg.matrix_power(Zc, 5) == np.eye(24, dtype=np.int64)).all()
    Z = Zc.T                                                        # row convention: x -> x Z
    roots = int(P(G).qfminim(2, None, 0)[0]) * 1
    Zi = np.linalg.matrix_power(Z, 4)
    print(name, 'basis done, roots', roots, flush=True)
    cache = f"{out}/{name}.aut.json"
    if os.path.exists(cache):
        AC = json.load(open(cache)); aut = [AC["order"]]; com = [np.array(g, dtype=np.int64) for g in AC["gens"]]
    else:
        aut = pari.qfauto(pari([P(G), P(G @ Z.T)]))               # forms B(x, y) and B(x, zeta y)
        com = [NP(g, 24, 24).T for g in aut[1]]                     # row convention
        json.dump(dict(order=int(aut[0]), gens=[g.tolist() for g in com]), open(cache, "w"))
    for g in com: assert (g @ G @ g.T == G).all() and (g @ Z == Z @ g).all()
    order_zeta = int(aut[0])
    Tm = 2 * G - G @ Z.T - G @ Zi.T; assert (Tm == Tm.T).all()
    A1 = G @ Z.T; A1s = A1 + A1.T; A2 = G @ (Z @ Z).T; A2s = A2 + A2.T           # 2 B(x, zeta x), 2 B(x, zeta^2 x)
    gp = (f"my(G={P(G)}, A1={P(A1s)}, A2={P(A2s)}, L=List()); "
          f"forqfvec(v, {P(Tm)}, {TMAX}, my(n = qfeval(G, v), t = -1, p1, p2); if(n == 6 || n == 8, "
          f"p1 = qfeval(A1, v) / 2; p2 = qfeval(A2, v) / 2; "
          f"t = if(n == 6 && p1 == 0 && p2 == -3, 0, n == 6 && p1 == -1 && p2 == -2, 1, n == 8 && p1 == 1 && p2 == -5, 2, "
          f"n == 8 && p1 == 0 && p2 == -4, 3, -1)); if(t >= 0, listput(L, Vecsmall(concat([t], v~))))); Vec(L)")
    res = pari(gp); cnt = [0, 0, 0, 0]; rows = []
    for r in res:
        r = [int(x) for x in r]; cnt[r[0]] += 1; rows.append(r)
    arr = np.array(rows, dtype=np.int64).reshape(-1, 25)
    assert len(arr) == 0 or np.abs(arr).max() < 128
    arr.astype(np.int8).tofile(f"{out}/{name}.vec")
    json.dump(dict(model=name, **{"class": name, "aut_order": order_zeta}, roots=roots, zeta_aut_order=order_zeta, G=G.tolist(), Z=Z.tolist(),
                   gens=[g.tolist() for g in com], half_counts=cnt, basis_psi=Bpsi.tolist(), psi_scale=scale),
              open(f"{out}/{name}.json", "w"))
    print(dict(model=name, roots=roots, zeta_aut_order=order_zeta, gens=len(com), half_counts=cnt), flush=True)
BA = glue_lattice(mX); BE = glue_lattice(mE)
which = sys.argv[3].split(",") if len(sys.argv) > 3 else ["A", "E", "L"]
if "A" in which: finish("N_A", BA, 1)
if "E" in which: finish("N_E", BE, 1)
if "L" in which: finish("N_L", leech_lattice(BA), 5)
