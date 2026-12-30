"""Can the solver show 'every sextet contains at most two blocks' without the cubic identity?
Model: design equations, intersecting, octad counts (0/3, 20/26), tetrad identity; NOT the sextet cap.
Case 'star': three blocks x0∪y1, x0∪y2, x0∪y3 of one sextet; case 'tri': x0∪y1, x0∪y2, y1∪y2."""
import os, sys, itertools, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
d = O.load('setup.pkl'); octs, sextets = d['octs'], d['sextets']
idx = {o: i + 1 for i, o in enumerate(octs)}; pc = O.pc
cons = []
def lin(terms, rhs, op='='):
    cons.append(' '.join(f"{'+' if v > 0 else '-'}{abs(v)} x{k}" for k, v in terms.items() if v) + f' {op} {rhs} ;')
for p in range(24): lin({idx[o]: 1 for o in octs if o >> p & 1}, 23)
for p, q in itertools.combinations(range(24), 2): lin({idx[o]: 1 for o in octs if o >> p & 1 and o >> q & 1}, 7)
for i, o in enumerate(octs):
    for o2 in octs[i + 1:]:
        if o & o2 == 0: lin({idx[o]: -1, idx[o2]: -1}, -1, '>=')
for o in octs:
    t0 = {idx[b]: 1 for b in octs if o & b == 0}; t0[idx[o]] = t0.get(idx[o], 0) + 3; lin(t0, 3)
    t4 = {idx[b]: 1 for b in octs if pc(o & b) == 4}; t4[idx[o]] = t4.get(idx[o], 0) + 6; lin(t4, 26)
for Sx in sextets:
    edges = [a | b for a, b in itertools.combinations(Sx, 2)]
    for x in Sx:   # m3(x) + 2 s(x) = 2 e + 4
        t = {}
        for b in octs:
            k = pc(b & x)
            if k == 3: t[idx[b]] = t.get(idx[b], 0) + 1
            if k == 4: t[idx[b]] = t.get(idx[b], 0) + 2
        for e in edges: t[idx[e]] = t.get(idx[e], 0) - 2
        lin(t, 4)
mode = sys.argv[1]
S0 = sextets[0]; x0, y1, y2, y3 = S0[0], S0[1], S0[2], S0[3]
fixed = [x0 | y1, x0 | y2, x0 | y3] if mode == 'star' else [x0 | y1, x0 | y2, y1 | y2]
for o in fixed: cons.append(f'+1 x{idx[o]} >= 1 ;')
fn = os.path.join(O.OUT, f'cap_{mode}.opb'); open(fn, 'w').write(O.opb_text(cons))
t = time.time(); out = subprocess.run(['timeout', os.environ.get('TL', '1200'), O.RS, fn], capture_output=True, text=True).stdout
st = [l for l in out.splitlines() if l.startswith('s ')]
print(mode, st[0] if st else 'TIMEOUT', f'{time.time()-t:.1f}s', flush=True)
