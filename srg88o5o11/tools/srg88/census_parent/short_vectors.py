import sys, json
from cypari2 import Pari
pari = Pari(); pari.allocatemem(2 * 10**9)
C = json.load(open(sys.argv[1])); G = C["G"]; n = len(G)
M = pari.matrix(n, n, [x for r in G for x in r])
out = {}
for B in (2, 6):
    res = pari.qfminim(M, B, 100000)
    V = res[2]; vecs = [[int(V[i, j]) for i in range(n)] for j in range(V.ncols())]
    out[str(B)] = vecs
json.dump(out, open(sys.argv[2], "w"))
print({k: len(v) for k, v in out.items()})
