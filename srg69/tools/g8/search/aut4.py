"""Aut(L) as permutations of the vectors of norm <= 4, from the kept group on the vectors of norm <= 3 (each
generator is the linear map determined by its action on a basis inside S3).

usage: aut4.py ROWS..."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from aut import row_data, aut_group, GDIR, pari

for k in map(int, sys.argv[1:]):
    r, Gn, S3 = row_data(k, 3)
    order, perms = aut_group(k, Gn, S3, r['aut'], verbose=False)
    _, _, S4 = row_data(k, 4)
    # 25 independent vectors of S3
    I = []
    for j in range(len(S3)):
        if np.linalg.matrix_rank(S3[I + [j]].astype(float)) == len(I) + 1:
            I.append(j)
        if len(I) == 25:
            break
    B = pari.matrix(25, 25, [int(x) for x in S3[I].T.flatten()])
    Bi = pari.matsolve(B, pari.matid(25))
    index = {tuple(v): i for i, v in enumerate(S4.tolist())}
    out = []
    for p in perms:
        Bimg = pari.matrix(25, 25, [int(x) for x in S3[np.asarray(p)[I]].T.flatten()])
        T = Bimg * Bi
        Tn = np.array([[int(T[a, b]) for b in range(25)] for a in range(25)], dtype=np.int64)
        assert all(int(pari.denominator(T[a, b])) == 1 for a in range(25) for b in range(25))
        img = S4 @ Tn.T
        out.append([index[tuple(w)] for w in img.tolist()])
    json.dump(dict(order=order, perms=out), open(os.path.join(GDIR, 'row%03d_n%d.json' % (k, len(S4))), 'w'))
    print('row', k, '|S4| =', len(S4), 'generators', len(out), flush=True)
