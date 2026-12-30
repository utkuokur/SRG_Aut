# Re-solve one case with proof logging and check the proof with cake_pb (verified checker).
import os, sys, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
BIN = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../Common/ext/bin'))
d = O.load('setup.pkl'); c = O.load('classes.pkl')
octs, B0 = d['octs'], d['B0']; idx = {o: i + 1 for i, o in enumerate(octs)}
tets, planes, cases = c['tets'], c['planes'], c['cases']
ci = int(sys.argv[1]); r, A = cases[ci]; Aset = {tets[t] for t in A}
cons = open(os.path.join(O.OUT, 'base.opb')).read().splitlines() + [f'+1 x{idx[B0]} >= 1 ;']
for a in tets:
    cons.append(' '.join(f'+1 x{idx[a | p]}' for p in planes[a]) + f' = {1 if a in Aset else 0} ;')
a0 = tets[A[0]]; cons.append(f'+1 x{idx[a0 | planes[a0][0]]} >= 1 ;')
fn = os.path.join(O.OUT, f'cert_{ci}.opb'); pf = os.path.join(O.OUT, f'cert_{ci}.pbp')
open(fn, 'w').write(O.opb_text(cons))
t = time.time()
out = subprocess.run([f'{BIN}/roundingsat', fn, f'--proof-log={pf}'], capture_output=True, text=True).stdout
st = [l for l in out.splitlines() if l.startswith('s ')]
t1 = time.time() - t
print(ci, st[0] if st else '?', f'solve {t1:.1f}s', f'proof {os.path.getsize(pf)/1e6:.1f} MB', flush=True)
t = time.time(); ef = pf.replace('.pbp', '.elab.pbp')
el = subprocess.run([f'{BIN}/veripb', '--elaborate', ef, fn, pf], capture_output=True, text=True)
print('veripb:', (el.stdout.strip().splitlines() or ['?'])[-1][:120], f'{time.time()-t:.1f}s', f'elab {os.path.getsize(ef)/1e6:.1f} MB', flush=True)
t = time.time()
chk = subprocess.run([f'{BIN}/cake_pb', fn, ef], capture_output=True, text=True)
print('cake_pb:', (chk.stdout.strip().splitlines() or ['(no output)'])[-1][:200], chk.stderr.strip()[-200:], f'{time.time()-t:.1f}s')
