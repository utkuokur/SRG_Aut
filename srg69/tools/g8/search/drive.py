"""Driver: for each row try strategies in order (plain, --refl, colour size, colour size + refl, colour profile),
each with a time limit; writes OUTDIR/rowNNN.json.  The certificate itself says which tests it uses.

usage: drive.py OUTDIR ROWS...      TIME_FACTOR=F (environment): every time limit times F (default 1)"""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from cysignals.alarm import alarm, AlarmInterrupt, cancel_alarm
from chain import Search
from aut import row_data, aut_group

TIME_FACTOR = float(os.environ.get('TIME_FACTOR') or 1)
STRATS = [
    ('plain', dict(budget=40), 120),
    ('refl', dict(budget=40, refl=True), 240),
    ('colour', dict(budget=40, colour='size'), 240),
    ('colour+refl', dict(budget=40, colour='size', refl=True), 240),
    ('profile', dict(budget=40, colour='profile'), 300),
    ('profile+refl', dict(budget=40, colour='profile', refl=True), 300),
]


def attempt(k, r, Gn, S, perms, order, opts):
    from refl import find_reflections
    if opts.get('refl'):
        refl = find_reflections(Gn, S, limit=3)
        for nv, q, p in refl:
            o2 = dict(opts); o2['normal'] = [int(t) for t in nv]
            se = Search(Gn, S, perms, order, o2)
            lv = se.run()
            if lv is not None:
                return se, lv, o2
        return None, None, opts
    se = Search(Gn, S, perms, order, opts)
    return se, se.run(), opts


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    for k in map(int, sys.argv[2:]):
        t0 = time.time()
        r, Gn, S = row_data(k)
        order, perms = aut_group(k, Gn, S, r['aut'], verbose=False)
        assert order == r['aut']
        done = False
        log = []
        from lattices import pari
        Hm = pari.mathnf(pari.matrix(25, len(S), [int(x) for x in S.T.flatten()]))
        m = abs(int(pari.matdet(Hm)))
        strats = STRATS if m == 1 else [STRATS[1], STRATS[0]] + STRATS[2:]
        for name, opts, tl in strats:
            t = time.time()
            try:
                alarm(int(tl * TIME_FACTOR))
                se, lv, used = attempt(k, r, Gn, S, perms, order, dict(opts))
                cancel_alarm()
            except AlarmInterrupt:
                log.append('%s: timeout' % name)
                continue
            if lv is None:
                log.append('%s: none (%.0fs)' % (name, time.time() - t))
                continue
            prod = 1
            for l in lv:
                prod *= l['count']
            assert prod == r['aut']
            res = dict(levels=lv, prod=prod, base=[S[l['v']].tolist() for l in lv],
                       method='%s %s' % (name, json.dumps({a: b for a, b in used.items() if a != 'normal'})),
                       row=k, roots=r['roots'], aut=r['aut'], gram=Gn.tolist(), c=3, nS=len(S))
            if used.get('normal') is not None:
                res['normal'] = used['normal']
            colour_used = se.col is not None and any('colour' in l or l.get('ckeys') for l in lv)
            if colour_used:
                res['colour_mode'] = used['colour']
                ncomp = int(se.compS.max()) + 1
                res['components'] = [S[np.nonzero(se.compS == a)[0]].tolist() for a in range(ncomp)]
                res['comp_colour'] = [int(se.col[np.nonzero(se.compS == a)[0][0]]) for a in range(ncomp)]
            json.dump(res, open(os.path.join(out, 'row%03d.json' % k), 'w'))
            code = {'linear': '.', 'R': 'r', 'S': 's', 'I': 'i', 'IR': 'j', 'IS': 'k', 'C': 'c', 'CI': 'd', 'CS': 'e', 'CIS': 'f'}
            tests = ''.join(code[l['test']] for l in lv)
            cost = sum(l['lin'] * (len(l.get('keys', [])) + len(l.get('ckeys', []))) for l in lv)
            log.append('%s: EXACT %s cand*keys=%d (%.0fs)%s' % (name, tests, cost, time.time() - t,
                                                               ' [colour]' if colour_used else ''))
            done = True
            break
        print('row %3d %-22s |S|=%5d %s | %s  total %.0fs' % (k, r['roots'], len(S), 'EXACT' if done else 'OPEN',
                                                         '; '.join(log), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
