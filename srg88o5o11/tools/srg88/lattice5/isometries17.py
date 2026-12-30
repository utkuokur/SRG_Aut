#!/usr/bin/env python3
"""The 17 Hermitian lattices of the three models, identified with the 7 classes by isometries commuting with zeta.

For each representative of lagrangians.py (Lambda = preimage of a Lagrangian of N/(1 - zeta)N, model N_A, N_E, N_L):
a Z-basis of Lambda (HNF of the generators, then LLL; rows, coordinates of the model's LLL basis of N), its Gram
matrix and zeta; then PARI qfisom with the two forms b(x, y), b(x, zeta y) against each class of export_classes.jl.
Row conventions as everywhere (x -> x Z).  An isometry U (integer, unimodular) maps class coordinates to Lambda
coordinates:  y_Lambda = y_class U,  U G_Lambda U^T = G_class,  Z_class U = U Z_Lambda  (all checked here).

Writes OUT.json: for each representative: model, orbit (index in N_*_lag.json), orbit_size, class, basis (rows, in
coordinates of N), basis_psi (rows, psi-coordinates times psi_scale), U, Uinv.

  sage -python isometries17.py NIEMEIER_DIR NOVAL_DIR CLS_DIR OUT.json
"""
import sys, os, json, time
import numpy as np
from cypari2 import Pari
pari = Pari(); pari.allocatemem(int(float(os.environ.get("PARI_STACK", 2e9))))
nd, nvd, cd, out = sys.argv[1:5]
def P(M): return pari.matrix(len(M), len(M[0]), [int(x) for r in M for x in r])
def NP(Mp): return np.array([[int(Mp[i, j]) for j in range(int(pari.matsize(Mp)[1]))]
                             for i in range(int(pari.matsize(Mp)[0]))], dtype=object)
def mm(A, B): return np.dot(np.array(A, dtype=object), np.array(B, dtype=object))
cls = []
for k in range(1, 8):
    C = json.load(open(f"{cd}/class_{k}.json")); G = np.array(C["G"], dtype=object); Z = np.array(C["Z"], dtype=object)
    cls.append(dict(k=k, G=G, Z=Z, init=pari.qfisominit([P(G), P(mm(G, Z.T))])))
res = []
for m in ("N_A", "N_E", "N_L"):
    mf = f"{nd}/{m}.json" if os.path.exists(f"{nd}/{m}.json") else f"{nvd}/{m}.json"
    M = json.load(open(mf)); G = np.array(M["G"], dtype=object); Z = np.array(M["Z"], dtype=object)
    Bpsi = np.array(M["basis_psi"], dtype=object)
    lag = json.load(open(f"{nd}/{m}_lag.json"))
    for o, r in enumerate(lag["reps"]):
        t0 = time.time()
        gens = r["generators"]
        H = pari.mathnf(P(np.array(gens, dtype=object).T.tolist()))           # columns: a basis of Lambda
        B = NP(H).T                                                             # rows
        assert B.shape == (24, 24) and abs(int(pari.matdet(P(B)))) == 125
        GL = mm(mm(B, G), B.T)
        T = NP(pari.qflllgram(P(GL)))                                           # columns: new basis
        B = mm(T.T, B); GL = mm(mm(B, G), B.T)
        Binv = pari.matsolve(P(B), pari.matid(24))
        ZL = NP(P(mm(B, Z)) * Binv)                                             # B Z = ZL B
        assert (mm(ZL, B) == mm(B, Z)).all()
        Fl = mm(GL, ZL.T)
        hit = None
        for c in cls:
            S = pari.qfisom(c["init"], [P(GL), P(Fl)])
            if S != 0:
                U = NP(S).T
                assert (mm(mm(U, GL), U.T) == c["G"]).all() and (mm(c["Z"], U) == mm(U, ZL)).all()
                Uinv = NP(pari.matsolve(P(U), pari.matid(24)))
                assert (mm(U, Uinv) == np.identity(24, dtype=object)).all()
                hit = (c["k"], U, Uinv); break
        assert hit is not None, (m, o)
        res.append(dict(model=m, orbit=o, orbit_size=r["orbit_size"], cls=hit[0], basis=B.tolist(),
                        basis_psi=mm(B, Bpsi).tolist(), psi_scale=M.get("psi_scale", 1),
                        U=hit[1].tolist(), Uinv=hit[2].tolist()))
        print(m, o, r["orbit_size"], "-> class", hit[0], f"({time.time() - t0:.1f} s)", flush=True)
json.dump([{k: (int(v) if isinstance(v, (np.integer,)) else v) for k, v in x.items()} for x in res],
          open(out, "w"), default=int)
from collections import Counter
print("classes:", sorted(Counter(x["cls"] for x in res).items()))
