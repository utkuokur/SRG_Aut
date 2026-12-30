# Which derived constraint families does the solver need?  Families of base.opb in order:
# point(24) pair(276) | disjoint pairs | octad counts (2 per octad) | per sextet: cap (1) + tetrad identity (6)
import os, sys, subprocess, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
d = O.load('setup.pkl'); c = O.load('classes.pkl')
octs, B0, sextets = d['octs'], d['B0'], d['sextets']
pc = O.pc
base = open(os.path.join(O.OUT, 'base.opb')).read().splitlines()
ndis = sum(1 for i, o in enumerate(octs) for o2 in octs[i + 1:] if o & o2 == 0)
i0 = 300; i1 = i0 + ndis; i2 = i1 + 2 * 759
fam = {'basic': base[:i0], 'disj': base[i0:i1], 'counts': base[i1:i2],
       'cap': [base[i2 + 7 * s] for s in range(1771)],
       'tetrad': [base[i2 + 7 * s + 1 + j] for s in range(1771) for j in range(6)]}
assert len(base) == i2 + 7 * 1771
ci = int(sys.argv[1]); use = sys.argv[2].split('+')
cons = [l for f in use for l in fam[f]]
_, case_cons = O.case_constraints(ci, d, c, [])
cons += case_cons
fn = os.path.join(O.OUT, f'sub_{ci}_{"_".join(use)}.opb'); open(fn, 'w').write(O.opb_text(cons))
t = time.time(); out = subprocess.run(['timeout', os.environ.get('TL', '600'), O.RS, fn], capture_output=True, text=True).stdout
st = [l for l in out.splitlines() if l.startswith('s ')]
print(ci, '+'.join(use), st[0] if st else 'TIMEOUT', f'{time.time()-t:.1f}s', flush=True); os.remove(fn)
