# Kernel-friendly anchors (few cases): solve with RoundingSat, report time.
#   A: octad O0 not in F, its three disjoint blocks fixed (generic type: independent normals)
#   B: B0 in F, one neighbour tetrad a1 (and its plane) fixed
import os, sys, subprocess, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
d = O.load('setup.pkl'); c = O.load('classes.pkl')
octs, B0 = d['octs'], d['B0']; idx = {o: i + 1 for i, o in enumerate(octs)}
pc = O.pc
base = open(os.path.join(O.OUT, 'base.opb')).read().splitlines()
mode = sys.argv[1]
cons = list(base)
if mode == 'A':
    O0 = octs[0]; hyp = [o for o in octs if o & O0 == 0]
    trip = next(t for t in itertools.combinations(hyp, 3)
                if all(pc(a & b) == 4 for a, b in itertools.combinations(t, 2)) and pc(t[0] & t[1] & t[2]) == 2)
    cons.append(f'-1 x{idx[O0]} >= 0 ;')
    for h in hyp:
        cons.append(f"+1 x{idx[h]} {'>= 1' if h in trip else '<= 0'} ;")
elif mode == 'B':
    tets, planes = c['tets'], c['planes']
    a1 = tets[0]
    cons += [f'+1 x{idx[B0]} >= 1 ;', f'+1 x{idx[a1 | planes[a1][0]]} >= 1 ;']
fn = os.path.join(O.OUT, f'anchor_{mode}.opb'); open(fn, 'w').write(O.opb_text(cons))
t = time.time(); out = subprocess.run(['timeout', os.environ.get('TL', '3600'), O.RS, fn], capture_output=True, text=True).stdout
st = [l for l in out.splitlines() if l.startswith('s ')]
print(mode, st[0] if st else 'TIMEOUT', f'{time.time()-t:.1f}s', flush=True)
