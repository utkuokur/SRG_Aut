#!/usr/bin/env python3
"""Hyperbolic pairs modulo 5 for the pieces of the census, as a Lean data file.

Vectors are 16 doubled coordinates of E_8 x E_8.  For m and the fixed-vertex vectors a_0, a_1, a_2 let
p = m - a_0 - a_1 - a_2 and Z = the vectors of F_5^16 orthogonal to the a_i, the seven standard roots and p
(dimension 5, radical <p>).  The script finds isotropic e1, f1, e2, f2 in Z with <e_k, f_l> = delta_kl and all
other products 0.  Nothing here is trusted: Lean checks the pairs (`SRG88K.hypOK`, evaluated by the kernel).

  hyp_data.py OUT.lean        (the three triples of <6> + E_8)
"""
import sys, itertools
import numpy as np

STD = [[-1, -1, -1, -1, 1, 1, 1, 1] + [0] * 8, [0, 0, 0, 2, -2, 0, 0, 0] + [0] * 8, [0, 0, 2, -2, 0, 0, 0, 0] + [0] * 8,
       [0, 2, -2, 0, 0, 0, 0, 0] + [0] * 8, [2, -2, 0, 0, 0, 0, 0, 0] + [0] * 8, [0, 0, 0, 2, 2, 0, 0, 0] + [0] * 8]
LAST = {False: [0, 0, 0, 0, 0, 2, -2, 0] + [0] * 8, True: [0] * 8 + [2, 2, 0, 0, 0, 0, 0, 0]}

def nullspace5(rows):
    """Basis of the vectors x with rows @ x = 0 modulo 5."""
    A = [[int(v) % 5 for v in r] for r in rows]; n = len(A[0]); piv = []; r = 0
    for c in range(n):
        k = next((i for i in range(r, len(A)) if A[i][c]), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]; inv = pow(A[r][c], -1, 5); A[r] = [(v * inv) % 5 for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(v - f * w) % 5 for v, w in zip(A[i], A[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]; basis = []
    for fc in free:
        x = [0] * n; x[fc] = 1
        for i, pc in enumerate(piv): x[pc] = (-A[i][fc]) % 5
        basis.append(x)
    return np.array(basis, dtype=np.int64)

def hyperbolic(second, m, tri):
    m = np.array(m); a = [np.array(t) for t in tri]; p = m - sum(a)
    gens = a + [np.array(r) for r in STD] + [np.array(LAST[second])]
    Zb = nullspace5(gens + [p]); assert len(Zb) == 5
    Z = [tuple((np.array(c) @ Zb) % 5) for c in itertools.product(range(5), repeat=5)]
    pm = tuple(p % 5); line = {tuple((k * np.array(pm)) % 5) for k in range(5)}
    def dot(x, y): return int(np.dot(x, y)) % 5
    def pair(space, avoid):
        for e in space:
            if e in line or dot(e, e) or any(dot(e, v) for v in avoid): continue
            for f in space:
                if dot(f, f) == 0 and dot(e, f) == 1 and not any(dot(f, v) for v in avoid): return e, f
        raise SystemExit("no hyperbolic pair")
    e1, f1 = pair(Z, []); e2, f2 = pair(Z, [e1, f1])
    return p, e1, e2, f1, f2

def L(v): return "[" + ", ".join(str(int(x)) for x in v) + "]"

if __name__ == "__main__":
    M = [0, 0, 0, 0, 0, 2, 2, -4, 8, 0, 0, 0, 0, 0, 0, 0]; z = [0] * 8
    T = {"I": [[2, 2, 2, 2, 0, 0, 0, 0], [2, 2, -2, -2, 0, 0, 0, 0], [2, -2, 2, -2, 0, 0, 0, 0]],
         "II": [[2, 2, 2, 2, 0, 0, 0, 0], [2, 2, -2, -2, 0, 0, 0, 0], [2, -2, 0, 0, 2, 2, 0, 0]],
         "III": [[2, 2, 2, 2, 0, 0, 0, 0], [2, 0, 0, -2, 2, 2, 0, 0], [2, 0, -2, 0, 0, -2, 2, 0]]}
    out = ["/-!", "# Hyperbolic pairs modulo 5 for the three triples of `⟨6⟩ ⊕ E₈` (data)", "",
           "Written by `tools/srg88/census_parent/hyp_data.py`; checked by `SRG88K.hypOK` in",
           "`SRG88O5O11/CensusLinesI.lean`.  `hypT = (e1, e2, f1, f2)`.", "-/", "", "namespace SRG88K", ""]
    for name, tri in T.items():
        p, e1, e2, f1, f2 = hyperbolic(False, M, [z + t for t in tri])
        print(name, "p =", p.tolist(), file=sys.stderr)
        out.append(f"/-- The hyperbolic pairs for the triple ({name.lower()}). -/")
        out.append(f"def hyp{name} : List Int × List Int × List Int × List Int :=\n  ({L(e1)},\n    {L(e2)},\n    {L(f1)},\n    {L(f2)})")
        out.append("")
    out.append("end SRG88K")
    open(sys.argv[1], "w").write("\n".join(out) + "\n")
