# Solve one case with only the point/pair equalities plus the case data (no derived constraints).
import os, sys, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
d = O.load('setup.pkl'); c = O.load('classes.pkl')
octs, B0 = d['octs'], d['B0']; idx = {o: i + 1 for i, o in enumerate(octs)}
tets, planes, cases = c['tets'], c['planes'], c['cases']
ci = int(sys.argv[1]); r, A = cases[ci]; Aset = {tets[t] for t in A}
cons = open(os.path.join(O.OUT, 'basic.opb')).read().splitlines() + [f'+1 x{idx[B0]} >= 1 ;']
for a in tets:
    cons.append(' '.join(f'+1 x{idx[a | p]}' for p in planes[a]) + f' = {1 if a in Aset else 0} ;')
a0 = tets[A[0]]; cons.append(f'+1 x{idx[a0 | planes[a0][0]]} >= 1 ;')
fn = os.path.join(O.OUT, f'basic_{ci}.opb')
open(fn, 'w').write(f'* #variable= 759 #constraint= {len(cons)}\n' + '\n'.join(cons) + '\n')
t = time.time(); out = subprocess.run(['timeout', os.environ.get('TL', '600'), O.RS, fn], capture_output=True, text=True).stdout
st = [l for l in out.splitlines() if l.startswith('s ')]
print(ci, 'basic', st[0] if st else 'TIMEOUT', f'{time.time()-t:.1f}s'); os.remove(fn)
