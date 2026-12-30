#!/usr/bin/env python3
"""Data for the joint bound in the search for the candidates.  Not trusted: Lean checks it.

For the five rows f_k (second halves, 8 entries, of e_0 + e_1, m, a_1, a_2, a_3) and every depth d = 0..8:
F_d = the rows with the first d entries set to 0, G = F_d F_d^T, M = D * (pseudo-inverse of G) with the least
D > 0 that makes M integral.  Then E = D - F_d^T M F_d satisfies E^T E = D E.

  joint_cert(rows) -> list of (M, D) for d = 0..8        (used by other scripts)
"""
import sympy as sp

def joint_cert(rows):
    out = []
    for d in range(9):
        F = sp.Matrix([[0] * d + list(r[d:]) for r in rows])
        G = F * F.T
        P = G.pinv() if any(G) else sp.zeros(len(rows), len(rows))
        D = sp.ilcm(*[sp.fraction(x)[1] for x in P]) if any(P) else 1
        M = (D * P).applyfunc(sp.nsimplify)
        E = D * sp.eye(8) - F.T * M * F
        assert all(x == sp.floor(x) for x in M) and E.T * E == D * E and D > 0
        out.append(([[int(x) for x in M.row(i)] for i in range(M.rows)], int(D)))
    return out

if __name__ == "__main__":
    m2 = [0, 0, 0, 0, 0, 4, 0, -4, 4, -4, 2, 2, 2, 2, 2, 2]
    rows = [[2, 2, 0, 0, 0, 0, 0, 0], m2[8:], [2, -2, 2, 0, 0, 0, 0, 0], [0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, 0]]
    for M, D in joint_cert(rows): print(D, M)
