#!/usr/bin/env python3
"""Count the first-row configurations of an orbit matrix without fixed points (candidate cubes).

All orbits moving (f = 0): the graph is a matrix (A_ij) over the group ring Z[Z_p], A_ii = S_i a symmetric subset of
Z_p \\ {0}, A_ij = D_ij a subset with |D_ij| = Q[i][j], A_ji = -D_ij.  The (r, r) entry of A^2 = 18 I - 3 A + 9 J reads,
for every g != 0,

    #{(a, b) in S_r^2 : a - b = g}  +  sum_{t != r} #{(a, b) in D_rt^2 : a - b = g}  =  9 - 3 [g in S_r].

A configuration of row r is S_r, one representative per class under the multipliers Z_p^*, and the sets D_rt up to
translation (rotation of orbit t), the blocks of equal size taken as a multiset.  The count is an upper bound on
the number of cubes "row r fixed" a campaign would need for that orbit matrix: the multipliers fixing S_r and the
distinction between orbits t with equal Q[r][t] but different other rows are not used.  The best row is the one
with the fewest.

  row_cubes.py OM.json            table: per matrix and row, the number of configurations
"""
import sys, json, itertools
from collections import Counter, defaultdict

def diffvec(D, p):
    """(#ordered pairs with difference g) for g = 1 .. (p-1)/2"""
    c = Counter((a - b) % p for a in D for b in D if a != b)
    return tuple(c[g] for g in range(1, (p + 1) // 2))

def classes(q, p):
    """q-subsets of Z_p up to translation -> list of (representative, difference vector)"""
    seen = {}
    for D in itertools.combinations(range(p), q):
        key = min(tuple(sorted((x + s) % p for x in D)) for s in range(p))
        if key not in seen: seen[key] = diffvec(key, p)
    return sorted(seen.items())

def count_row(Q, r, p):
    h = (p - 1) // 2; total = 0
    sizes = Counter(Q[r][t] for t in range(len(Q)) if t != r)
    cls = {q: classes(q, p) for q in sizes}
    mults = [c for c in range(1, p)]
    for pairs in itertools.combinations(range(1, h + 1), Q[r][r] // 2):
        S = sorted(set(pairs) | {p - g for g in pairs})
        # one representative of S per multiplier class: keep S only if it is the least of its images
        if any(tuple(sorted({min((c * g) % p, p - (c * g) % p) for g in pairs})) < tuple(pairs) for c in mults): continue
        target = tuple(9 - 3 * (g in S) - diffvec(S, p)[g - 1] for g in range(1, h + 1))
        if min(target) < 0: continue
        states = {tuple([0] * h): 1}                                                # sum vector -> number of selections
        for q, n in sorted(sizes.items()):                                          # n blocks of size q: a multiset of classes
            layer = {(s, 0): c for s, c in states.items()}
            for _, dv in cls[q]:
                nxt = defaultdict(int)
                for (s, used), c in layer.items():
                    for k in range(0, n - used + 1):
                        s2 = tuple(a + k * b for a, b in zip(s, dv))
                        if all(a <= b for a, b in zip(s2, target)): nxt[(s2, used + k)] += c
                layer = nxt
            states = defaultdict(int)
            for (s, used), c in layer.items():
                if used == n: states[s] += c
        total += states.get(target, 0)       # not reduced by the multipliers fixing S (at most a factor len(stab))
    return total

if __name__ == "__main__":
    d = json.load(open(sys.argv[1])); p = d["p"]
    assert d["f"] == 0
    for n, Q in enumerate(d["matrices"]):
        counts = [count_row(Q, r, p) for r in range(len(Q))]
        print(f"matrix {n}: configurations per row {counts}; best row {counts.index(min(counts))} with {min(counts)}")
