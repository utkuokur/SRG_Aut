"""Reflections in Aut(M) \\ Aut(L) (M = span(S)): normal vectors n in M^# of small norm whose reflection permutes S
but does not preserve L.  With the first 24 base vectors orthogonal to n, the index [Aut M : Aut L] = 2 stays until
the last level, where the integrality test (complete there) cuts it."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction
from aut import row_data, pari, gp


def find_reflections(Gn, S, maxnorm=2, limit=50):
    n = Gn.shape[0]
    index = {tuple(v): i for i, v in enumerate(S.tolist())}
    Hm = pari.mathnf(pari.matrix(n, len(S), [int(x) for x in S.T.flatten()]))   # basis of M, L-coords
    GM = Hm.mattranspose() * gp(Gn) * Hm
    det = abs(int(pari.matdet(GM)))
    GD = pari.matsolve(GM, pari.matid(n)) * det          # det * Gram of M^# (dual basis)
    GD = GD * (1 / pari.content(GD)) if False else GD
    # vectors of M^# of norm <= maxnorm: in dual-basis coords y, norm = y^T GM^{-1} y = y^T GD y / det
    mv = pari.qfminim(GD, maxnorm * det)[2]
    Hd = Hm * pari.matsolve(GM, pari.matid(n))             # dual basis vectors in L-coords (columns)
    G = np.array(Gn, dtype=object)
    Sobj = S.astype(object)
    out = []
    for j in range(len(mv)):
        y = mv[j]
        x = Hd * y                                          # L-coords, rational
        xv = [Fraction(int(pari.numerator(x[i])), int(pari.denominator(x[i]))) for i in range(n)]
        den = 1
        for f in xv:
            den = den * f.denominator // np.gcd(den, f.denominator)
        nv = np.array([int(f * den) for f in xv], dtype=object)   # integer multiple of n
        Gnv = G.dot(nv)
        q = int(nv.dot(Gnv))
        ips = Sobj.dot(Gnv)                                  # <s, nv>
        # s - 2<s,nv>/q nv must be integral and in S
        num = 2 * ips
        if any(int(t) % q for t in (num * 0 + num)):
            # not all integral multiples; check per vector exactly
            pass
        ok = True
        perm = np.empty(len(S), dtype=np.int64)
        for i_, s in enumerate(S.tolist()):
            t = 2 * int(ips[i_])
            if (t * nv) .__class__ is None:
                pass
            img = []
            for a in range(n):
                z = s[a] * q - t * int(nv[a])
                if z % q:
                    ok = False; break
                img.append(z // q)
            if not ok:
                break
            w = index.get(tuple(img))
            if w is None:
                ok = False; break
            perm[i_] = w
        if not ok:
            continue
        # preserves L iff the image of each basis vector e_a is integral
        inL = all((q * (1 if a == b else 0) - 2 * int(Gnv[a]) * int(nv[b])) % q == 0 for a in range(n) for b in range(n))
        if not inL:
            out.append((nv, q, perm))
            if len(out) >= limit:
                break
    return out


if __name__ == '__main__':
    for k in map(int, sys.argv[1:]):
        r, Gn, S = row_data(k)
        refl = find_reflections(Gn, S)
        print('row', k, r['roots'], 'reflections in Aut(M) \\ Aut(L):', len(refl),
              [(int(q), int(np.sum(np.array([int(t) for t in (S.astype(object).dot(np.array(Gn, dtype=object).dot(nv)))]) == 0))) for nv, q, p in refl[:5]], flush=True)
