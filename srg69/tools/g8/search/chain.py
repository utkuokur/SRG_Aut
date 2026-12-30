"""Exact stabilizer-chain certificates by depth-first search over base choices.

Same certificate format as ../chains.py (emit_row.py reads it).  Differences: the automorphism group comes
from aut.py (qfauto on span(S) and the stabilizer of L), every level tries integrality tests (not only when keys
fail), and the base is found by a depth-first search in which every level must be exact (refined class = orbit);
on a dead end the search backtracks.

usage: chain.py OUTDIR [--c4] [--budget N] [--seed s] [--order large|small|rand] ROWS..."""
import os, sys, json, time, random, hashlib
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from aut import row_data, aut_group
from chains import keys_split, int_tests, int_ok, Chain
from sage.all import libgap

SHIFT = 1 << 20


def root_components(ch):
    """Connected components of the graph on the norm-2 vectors of S (edges: nonzero inner product)."""
    R = np.nonzero(ch.nrm == 2)[0]
    IP = ch.SG[R] @ ch.S[R].T
    comp = -np.ones(len(R), dtype=np.int64)
    c = 0
    for s in range(len(R)):
        if comp[s] >= 0:
            continue
        st = [s]; comp[s] = c
        while st:
            x = st.pop()
            for y in np.nonzero(IP[x] != 0)[0]:
                if comp[y] < 0:
                    comp[y] = c; st.append(int(y))
        c += 1
    compS = -np.ones(len(ch.S), dtype=np.int64)
    compS[R] = comp
    return compS, c


def colouring(ch, mode):
    """An Aut-invariant colouring of S: 0 off the norm-2 vectors; on a norm-2 vector the class of the invariant of
    its component P: 'size' = |P|; 'profile' = (|P|, multiset over w in S of (|w|^2, #{x in P: <w,x> = t}, t=1,2,3))."""
    from collections import Counter
    compS, m = root_components(ch)
    inv = []
    for a in range(m):
        P = np.nonzero(compS == a)[0]
        key = (len(P),)
        if mode == 'profile':
            IP = ch.SG @ ch.S[P].T
            cols = [ch.nrm] + [(IP == t).sum(axis=1) for t in (1, 2, 3)]
            prof = Counter(zip(*[c_.tolist() for c_ in cols]))
            key = (len(P), tuple(sorted(prof.items())))
        inv.append(key)
    ids = {k: i + 1 for i, k in enumerate(sorted(set(inv)))}
    col = np.zeros(len(ch.S), dtype=np.int64)
    for a in range(m):
        col[compS == a] = ids[inv[a]]
    return col, compS, inv, ids


def keys_split_col(ch, col, v, cand, base, orbit, max_keys=64, block=64):
    """keys_split with the colour of w as an extra key entry: keys [col(w), |w|^2, <w,u>, <w,b_1>, ...]."""
    W = np.arange(len(ch.S))
    basecols = np.stack([col, ch.nrm] + [ch.ip(b) for b in base], axis=1)
    _, idw = np.unique(basecols, axis=0, return_inverse=True)
    idw = idw.reshape(-1).astype(np.int64)
    SGW = ch.SG

    def sigs(us):
        IP = SGW @ ch.S[np.asarray(us)].T
        return np.sort(idw[:, None] * SHIFT + (IP + SHIFT // 2), axis=0)

    sig_v = sigs([v])[:, 0]
    vals_v, cnt_v = np.unique(sig_v, return_counts=True)
    tv = dict(zip(vals_v.tolist(), cnt_v.tolist()))
    orbit = set(int(o) for o in orbit)
    keys = []

    def counts(c_, ks):
        return [int(np.searchsorted(c_, kk, 'right') - np.searchsorted(c_, kk, 'left')) for kk in ks]

    for lo in range(0, len(cand), block):
        us = [int(u) for u in cand[lo:lo + block]]
        sg = sigs(us)
        for j, u in enumerate(us):
            c_ = sg[:, j]
            same = np.array_equal(c_, sig_v)
            if u in orbit:
                assert same
                continue
            if same:
                return None
            if keys and counts(c_, keys) != [tv.get(kk, 0) for kk in keys]:
                continue
            vals_u, cnt_u = np.unique(c_, return_counts=True)
            tu = dict(zip(vals_u.tolist(), cnt_u.tolist()))
            diff = min(kk for kk in set(tu) | set(tv) if tu.get(kk, 0) != tv.get(kk, 0))
            keys.append(diff)
            if len(keys) > max_keys:
                return None
    out = []
    for kk in keys:
        idv, ipv = divmod(kk, SHIFT)
        row = basecols[np.nonzero(idw == idv)[0][0]]
        out.append([int(row[0]), int(row[1]), int(ipv - SHIFT // 2)] + [int(t) for t in row[2:]])
    return out


def int_filter(S, base, v, T, cand):
    """The candidates u (indices into S) passing the integrality tests T of the level of v (vectorized int_ok)."""
    cand = np.asarray(cand, dtype=np.int64)
    if not T or len(cand) == 0:
        return [int(u) for u in cand]
    ok = np.ones(len(cand), dtype=bool)
    U = S[cand].astype(object)
    for c, d in T:
        part = np.zeros(S.shape[1], dtype=object)
        for j, b in enumerate(base):
            part = part + int(c[j]) * S[b].astype(object)
        tot = part[None, :] + int(c[-1]) * U
        ok &= np.all(tot % int(d) == 0, axis=1)
    return [int(u) for u in cand[ok]]


class Search:
    def __init__(self, Gn, S, perms, order, opts):
        self.Gn, self.S = Gn, S
        self.ch = Chain(Gn, S)
        self.nS = len(S)
        self.order = order
        self.A0 = libgap.Group([libgap.PermList([int(x) + 1 for x in p]) for p in perms])
        assert int(libgap.Size(self.A0)) == order
        self.opts = opts
        self.rng = random.Random(opts.get('seed', 0))
        self.nodes = 0
        self.budget = opts.get('budget', 200)
        self.t0 = time.time()
        self.best_depth = 0
        self.col = None
        self.normal = opts.get('normal')
        self.nnormals = 1
        if self.normal is not None:
            nvs = self.normal if isinstance(self.normal[0], list) else [self.normal]
            self.nnormals = len(nvs)
            self.perp = np.ones(len(S), dtype=bool)
            for nv in nvs:
                self.perp &= (self.ch.SG @ np.array(nv, dtype=np.int64)) == 0
        if opts.get('colour'):
            self.col, self.compS, self.cinv, self.cids = colouring(self.ch, opts['colour'])

    def outside(self, base):
        S = self.S
        if not base:
            return np.any(S != 0, axis=1)
        Bm = S[base].astype(float).T
        Qm, _ = np.linalg.qr(Bm)
        Sf = S.astype(float)
        resid = Sf - (Sf @ Qm) @ Qm.T
        return np.linalg.norm(resid, axis=1) > 1e-6

    def sigs(self, base, cand, colour=False):
        """profile signatures (bytes) of the candidates (one-step refinement over all of S); the ids of the base
        parts of the w in S are cached per (base, colour)."""
        ch = self.ch
        ck = (tuple(base), colour)
        if getattr(self, '_idw_key', None) != ck:
            extra = [self.col] if colour else []
            basecols = np.stack(extra + [ch.nrm] + [ch.ip(b) for b in base], axis=1)
            _, idw = np.unique(basecols, axis=0, return_inverse=True)
            self._idw = idw.reshape(-1).astype(np.int64)
            self._idw_key = ck
        idw = self._idw
        out = {}
        cand = list(cand)
        for lo in range(0, len(cand), 256):
            c = np.asarray(cand[lo:lo + 256])
            IP = ch.SG @ ch.S[c].T
            sg = np.sort(idw[:, None] * SHIFT + (IP + SHIFT // 2), axis=0)
            sgT = np.ascontiguousarray(sg.T)
            for j in range(len(c)):
                out[int(c[j])] = hashlib.blake2b(sgT[j].tobytes(), digest_size=16).digest()
        return out

    def level_options(self, base, A, cls, csize):
        """Exact options at this level: integrality cuts first (they bring glue into the span), then clean orbits
        (largest first, or as --order says), then keyed ones (smallest filtered class first); with --colour, a
        second pass with the colour filter and coloured keys."""
        n = self.nS
        orbs = [[int(x) - 1 for x in o] for o in libgap.Orbits(A, list(range(1, n + 1)))]
        if base:
            from lattices import pari
            At = pari.matrix(len(base), self.S.shape[1], [int(x) for x in self.S[base].flatten()])
            W = pari.matkerint(At)
            Wn = np.array([[int(W[a, b]) for b in range(self.S.shape[1] - len(base))] for a in range(self.S.shape[1])],
                          dtype=np.int64)
            Vbar = self.S @ Wn
            content = np.gcd.reduce(np.abs(Vbar), axis=1)
        else:
            content = np.gcd.reduce(np.abs(self.S), axis=1)
        outside = content > 0
        clean, rest = [], []
        perp = None
        if self.normal is not None and len(base) < 25 - self.nnormals:
            perp = self.perp
        for O in orbs:
            v = O[0]
            if perp is not None:
                vs = [x for x in O if perp[x]]
                if not vs:
                    continue
                v = vs[0]
            if not outside[v]:
                continue
            nL = int(csize[cls[v]])
            if nL == len(O):
                clean.append((v, O))
            else:
                rest.append((nL, v, O))
        order = self.opts.get('order', 'large')
        if order == 'large':
            clean.sort(key=lambda t: -len(t[1]))
        elif order == 'small':
            clean.sort(key=lambda t: len(t[1]))
        else:
            self.rng.shuffle(clean)
        rest.sort(key=lambda t: t[0])
        Bv0 = [self.S[b].tolist() for b in base]
        passes = [False, True] if self.col is not None else [False]
        prepared = {}
        # integrality cuts
        for nL, v, O in rest:
            if nL > self.opts.get('max_cand', 6000):
                continue
            L = np.nonzero(cls == cls[v])[0]
            Bv = Bv0 + [self.S[v].tolist()]
            T = int_tests(Bv) if (base and content[v] > 1) else []
            F = int_filter(self.S, base, v, T, L) if T else [int(u) for u in L]
            if T and len(F) == len(L):
                T = []
            prepared[v] = (L, T, F)
            if T and set(F) == set(O):
                yield ('I', v, O, dict(T=T, L=L, F=F, colour=False))
        for v, O in clean:
            yield ('linear', v, O, None)
        if self.col is not None and self.opts.get('colour_first'):
            # cheap colour filters (no profiles) before any keyed option
            rest_c = list(rest)
            if order == 'large':
                rest_c.sort(key=lambda t: -len(t[2]))
            elif order == 'rand':
                self.rng.shuffle(rest_c)
            for nL, v, O in rest_c:
                if v not in prepared:
                    continue
                L, T, F = prepared[v]
                Fc = [u for u in F if self.col[u] == self.col[v]]
                if len(Fc) < len(F) and set(Fc) == set(O):
                    Lc = [int(u) for u in L if self.col[u] == self.col[v]]
                    yield (('CI' if T and len(Fc) < len(Lc) else 'C'), v, O,
                           dict(T=T if len(Fc) < len(Lc) else [], L=L, F=Fc, colour=True))
        sigc = {False: {}, True: {}}
        for colour in passes:
            keyed = []
            for nL, v, O in rest:
                if v not in prepared:
                    continue
                L, T, F = prepared[v]
                Oset = set(O)
                if colour:
                    Fc = [u for u in F if self.col[u] == self.col[v]]
                    if len(Fc) == len(F):
                        continue
                    Lc = [int(u) for u in L if self.col[u] == self.col[v]]
                    if set(Fc) == Oset:
                        yield (('CI' if T and len(Fc) < len(Lc) else 'C'), v, O,
                               dict(T=T if len(Fc) < len(Lc) else [], L=L, F=Fc, colour=True))
                        continue
                    keyed.append((len(Fc), nL, v, O, T, L, Fc))
                else:
                    if T and set(F) == Oset:
                        continue        # yielded above
                    keyed.append((len(F), nL, v, O, T, L, F))
            keyed.sort(key=lambda t: (t[0], t[1]))
            allneed = set()
            for nF, nL, v, O, T, L, F in keyed:
                if len(allneed) > 20000:
                    break
                allneed.update(F)
            need = [u for u in allneed if u not in sigc[colour]]
            if need:
                sigc[colour].update(self.sigs(base, need, colour))
            for nF, nL, v, O, T, L, F in keyed:
                Oset = set(O)
                fakes = [u for u in F if u not in Oset]
                need = [u for u in [v] + fakes if u not in sigc[colour]]
                if need:
                    sigc[colour].update(self.sigs(base, need, colour))
                sg = sigc[colour]
                if all(sg[u] != sg[v] for u in fakes):
                    kind = ('C' if colour else '') + ('I' if T else '') + 'S'
                    yield (kind, v, O, dict(T=T, L=L, F=F, colour=colour))

    def make_level(self, base, kind, v, O, info):
        ch = self.ch
        lev = dict(v=int(v), norm=int(ch.nrm[v]), count=len(O), orbit=len(O))
        if kind == 'linear':
            lev.update(lin=len(O), test='linear')
            return lev
        L, F, T = info['L'], info['F'], info['T']
        lev['lin'] = len(L)
        if T:
            lev['ints'] = [[list(map(int, c)), int(d)] for c, d in T]
        if info.get('colour'):
            lev['colour'] = int(self.col[v])
        if not kind.endswith('S'):
            lev.update(test=kind, keys=[])
            return lev
        if info.get('colour'):
            ks = keys_split_col(ch, self.col, v, F, base, O, max_keys=self.opts.get('max_keys', 64))
            if ks is None:
                return None
            lev['keys'] = [k[1:] for k in ks if k[0] == 0]
            lev['ckeys'] = [[k[0]] + k[2:] for k in ks if k[0] != 0]
            lev['test'] = kind
            return lev
        ks = None
        R = np.nonzero(ch.nrm <= 2)[0]
        for wname, W in (('R', R), ('S', np.arange(self.nS))):
            ks = keys_split(ch, W, v, F, base, O, max_keys=self.opts.get('max_keys', 64))
            if ks is not None:
                break
        if ks is None:
            return None
        lev.update(test=('I' + wname) if T else wname, keys=[list(k) for k in ks])
        return lev

    def dfs(self, base, A, cls, csize, levels):
        i = len(base)
        if self.opts.get('verbose'):
            print('   level %d  %s  t=%.1fs' % (i, ''.join(l['test'][0] if l['test'] != 'linear' else '.' for l in levels), time.time() - self.t0), flush=True)
        if i > self.best_depth:
            self.best_depth = i
        if i == 25:
            return levels
        self.nodes += 1
        if self.nodes > self.budget:
            return None
        br = 0
        for kind, v, O, info in self.level_options(base, A, cls, csize):
            lev = self.make_level(base, kind, v, O, info)
            if lev is None:
                continue
            key = np.stack([cls, self.ch.ip(v)], axis=1)
            _, cls2, cs2 = np.unique(key, axis=0, return_inverse=True, return_counts=True)
            A2 = libgap.Stabilizer(A, v + 1)
            res = self.dfs(base + [v], A2, cls2.reshape(-1), cs2, levels + [lev])
            if res is not None:
                return res
            if self.nodes > self.budget:
                return None
            br += 1
            if br >= self.opts.get('branch', 3):
                return None
        return None

    def run(self):
        cls = np.zeros(self.nS, dtype=np.int64)
        key = self.ch.nrm
        _, cls, cs = np.unique(key, return_inverse=True, return_counts=True)
        return self.dfs([], self.A0, cls.reshape(-1), cs, [])


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    args = sys.argv[2:]
    opts = dict(budget=200, seed=0, order='large', branch=3)
    c = 3
    ks = []
    it = iter(args)
    for a in it:
        if a == '--c4':
            c = 4
        elif a == '--budget':
            opts['budget'] = int(next(it))
        elif a == '--seed':
            opts['seed'] = int(next(it))
        elif a == '--order':
            opts['order'] = next(it)
        elif a == '--branch':
            opts['branch'] = int(next(it))
        elif a == '--refl':
            opts['refl'] = True
        elif a == '--colour-first':
            opts['colour_first'] = True
        elif a == '--verbose':
            opts['verbose'] = True
        elif a == '--colour':
            opts['colour'] = next(it)
        elif a == '--max-cand':
            opts['max_cand'] = int(next(it))
        else:
            ks.append(int(a))
    for k in ks:
        t = time.time()
        r, Gn, S = row_data(k, c)
        order, perms = aut_group(k, Gn, S, r['aut'], verbose=False)
        assert order == r['aut']
        lv = None
        if opts.get('refl'):
            from refl import find_reflections
            refl = find_reflections(Gn, S, limit=opts.get('refl_max', 3))
            for nv, q, p in refl:
                o2 = dict(opts); o2['normal'] = [int(t) for t in nv]
                se = Search(Gn, S, perms, order, o2)
                lv = se.run()
                if lv is not None:
                    opts = o2
                    break
            if not refl:
                print('row %d: no reflection in Aut(M) outside Aut(L)' % k, flush=True)
        if lv is None:
            se = Search(Gn, S, perms, order, opts)
            lv = se.run()
        if lv is None:
            print('row %3d %-22s |S|=%5d NOT FOUND (nodes %d, deepest %d) %.1fs' % (
                k, r['roots'], len(S), se.nodes, se.best_depth, time.time() - t), flush=True)
            continue
        prod = 1
        for l in lv:
            prod *= l['count']
        assert prod == r['aut']
        res = dict(levels=lv, prod=prod, base=[S[l['v']].tolist() for l in lv], method='depth-first search %s' % json.dumps(opts),
                   row=k, roots=r['roots'], aut=r['aut'], gram=Gn.tolist(), c=c, nS=len(S))
        if se.col is not None and any('colour' in l for l in lv):
            res['colour_mode'] = opts['colour']
            res['components'] = [S[np.nonzero(se.compS == a)[0]].tolist() for a in range(int(se.compS.max()) + 1)]
            res['comp_colour'] = [int(se.col[np.nonzero(se.compS == a)[0][0]]) for a in range(int(se.compS.max()) + 1)]
        json.dump(res, open(os.path.join(out, 'row%03d.json' % k), 'w'))
        code = {'linear': '.', 'R': 'r', 'S': 's', 'I': 'i', 'IR': 'j', 'IS': 'k', 'C': 'c', 'CI': 'd', 'CS': 'e', 'CIS': 'f'}
        tests = ''.join(code[l['test']] for l in lv)
        cost = sum(l['lin'] * (len(l.get('keys', [])) + len(l.get('ckeys', []))) for l in lv)
        print('row %3d %-22s |S|=%5d EXACT %s norms=%s cand*keys=%d nodes=%d %.1fs' % (
            k, r['roots'], len(S), tests, ''.join(str(l['norm']) for l in lv), cost, se.nodes, time.time() - t), flush=True)


if __name__ == '__main__':
    main()
