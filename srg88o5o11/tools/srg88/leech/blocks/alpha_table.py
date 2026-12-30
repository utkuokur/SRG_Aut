#!/usr/bin/env python3
"""Table for LeechModel: for each full-weight word alpha of graph(AX), a code-preserving signed permutation
(pi, eps) with rl pi eps alpha = lam * alpha_rep, its inverse (pi', eps'), and lam.
rl pi eps x = (eps_b x_{pi b})_b.  Prints Lean list literals (natural numbers; signs as 1 / 4), one entry per
word in the order of the words; an entry does not name its word (Lean finds the entry of a word by trying)."""
import itertools
A = [[2, 3, 1], [2, 1, 3], [1, 2, 2]]
rep = (1, 1, 2, 1, 3, 3)
def word(lo): return list(lo) + [sum(lo[i] * A[i][k] for i in range(3)) % 5 for k in range(3)]
C = [word(u) for u in itertools.product(range(5), repeat=3)]
def in_code(x): return all((x[3 + k] - sum(x[i] * A[i][k] for i in range(3))) % 5 == 0 for k in range(3))
sps = [(pi, eps) for pi in itertools.permutations(range(6)) for eps in itertools.product([1, 4], repeat=6)
       if all(in_code([eps[b] * x[pi[b]] % 5 for b in range(6)]) for x in C)]
def rl(pi, eps, x): return [eps[b] * x[pi[b]] % 5 for b in range(6)]
rows = []
for lo in itertools.product(range(1, 5), repeat=3):
    x = word(lo)
    if not all(x): continue
    for pi, eps in sps:
        y = rl(pi, eps, x)
        lam = y[0] * pow(rep[0], -1, 5) % 5
        if lam and all(y[b] == lam * rep[b] % 5 for b in range(6)):
            pinv = [0] * 6
            for b in range(6): pinv[pi[b]] = b
            einv = [eps[pinv[c]] for c in range(6)]   # eps' c * eps (pinv c) = eps(pinv c)^2 = 1
            assert rl(pinv, einv, y) == x
            rows.append((pi, eps, pinv, einv, lam)); break
    else:
        raise SystemExit(f"no entry for {lo}")
print(len(rows), "entries")
L = lambda t: "[" + ", ".join(map(str, t)) + "]"
print("[" + ",\n  ".join(f"⟨{L(pi)}, {L(eps)}, {L(pinv)}, {L(einv)}, {lam}⟩" for pi, eps, pinv, einv, lam in rows) + "]")
