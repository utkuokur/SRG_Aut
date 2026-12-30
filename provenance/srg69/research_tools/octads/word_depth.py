import os, sys, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O, sp_code
from gen_data import img, compose, inverse
d = O.load('spdata.pkl'); b0 = d['b0']; gens = d['gens']
rows, octs = sp_code.sp_octads()
# level 0 depth with the 8 M24 generators and inverses
G = gens + [inverse(g) for g in gens]
dist = {b0: 0}; fr = [b0]
while fr:
    nx = []
    for o in fr:
        for g in G:
            o2 = img(g, o)
            if o2 not in dist: dist[o2] = dist[o] + 1; nx.append(o2)
    fr = nx
from collections import Counter
print('level0 depth', Counter(dist.values()))
