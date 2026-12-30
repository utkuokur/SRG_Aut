"""End-block certificates: an exact prefix b_0..b_{j-1} of the stabilizer chain (levels as in chains.py),
then a complete enumeration of the tuples (u_j, ..., u_24) of vectors of S with the norms and Gram matrix of
(b_j, ..., b_24) and the inner products with b_0..b_{j-1}, such that the linear map phi (b_i -> b_i for i < j,
b_i -> u_i for i >= j) maps L into L (phi = U adj(B) / det B integral).  Each such tuple is the image of the base
under exactly one automorphism fixing b_0..b_{j-1}, so the count is |Aut_(b_0..b_{j-1})| and
|Aut| <= prod_{i<j} count_i * (number of valid tuples).

usage: block.py OUTDIR [--colour size|profile] [--budget N] ROWS..."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from chain import Search
from aut import row_data, aut_group
from sage.all import libgap
from lattices import pari


def deepest_prefix(se):
    """Depth-first search as Search.dfs, keeping the deepest exact prefix (base, levels, A, cls)."""
    best = [None]

    def rec(base, A, cls, csize, levels):
        if best[0] is None or len(base) > len(best[0][0]):
            best[0] = (list(base), list(levels), A, cls.copy())
        if len(base) == 25:
            return True
        se.nodes += 1
        if se.nodes > se.budget:
            return False
        br = 0
        for kind, v, O, info in se.level_options(base, A, cls, csize):
            lev = se.make_level(base, kind, v, O, info)
            if lev is None:
                continue
            key = np.stack([cls, se.ch.ip(v)], axis=1)
            _, cls2, cs2 = np.unique(key, axis=0, return_inverse=True, return_counts=True)
            A2 = libgap.Stabilizer(A, v + 1)
            if rec(base + [v], A2, cls2.reshape(-1), cs2, levels + [lev]):
                return True
            if se.nodes > se.budget:
                return False
            br += 1
            if br >= se.opts.get('branch', 3):
                return False
        return False

    _, cls, cs = np.unique(se.ch.nrm, return_inverse=True, return_counts=True)
    ok = rec([], se.A0, cls.reshape(-1), cs, [])
    return ok, best[0]


def complete_base(se, base):
    """Extend `base` to 25 vectors: each time the vector outside the span with the smallest linear class."""
    S, ch = se.S, se.ch
    base = list(base)
    while len(base) < 25:
        key = np.stack([ch.nrm] + [ch.ip(b) for b in base], axis=1)
        _, cls, cs = np.unique(key, axis=0, return_inverse=True, return_counts=True)
        cls = cls.reshape(-1)
        Bm = S[base].astype(float).T if base else np.zeros((25, 0))
        if base:
            Qm, _ = np.linalg.qr(Bm)
            Sf = S.astype(float)
            outside = np.linalg.norm(Sf - (Sf @ Qm) @ Qm.T, axis=1) > 1e-6
        else:
            outside = np.ones(len(S), dtype=bool)
        cand = np.nonzero(outside)[0]
        v = int(cand[np.argmin(cs[cls[cand]] * 1000 + ch.nrm[cand])])
        base.append(v)
    return base


def count_block(se, base, j, limit=10**7):
    """Enumerate the tuples (u_j..u_24); returns (valid, leaves, nodes)."""
    S, ch = se.S, se.ch
    n = 25
    beta = np.array([[int(S[a] @ se.Gn @ S[b]) for b in base] for a in base], dtype=np.int64)
    fixed = []
    for k in range(j, n):
        m = ch.nrm == ch.nrm[base[k]]
        for l in range(j):
            m &= ch.ip(base[l]) == beta[k, l]
        fixed.append(np.nonzero(m)[0])
    B = np.array([S[b] for b in base], dtype=object).T          # columns = base vectors
    Bp = pari.matrix(n, n, [int(x) for x in np.array([S[b] for b in base]).T.flatten()])
    det = int(pari.matdet(Bp))
    adj = pari.matadjoint(Bp)
    adjn = np.array([[int(adj[a, b]) for b in range(n)] for a in range(n)], dtype=object)
    Uf = B[:, :j]
    # integrality tests of each depth k >= j (generators of the saturation of span(b_0..b_k) with a fractional
    # coefficient of b_k): (sum_l c_l x_l) / d integral, x_l = b_l (l < j) or u_l (l >= j)
    from chains import int_tests
    Tk = []
    for k in range(j, n):
        T = int_tests([S[b].tolist() for b in base[:k + 1]])
        Tk.append([(np.array(c, dtype=object), int(d), sum(int(c[l]) * S[base[l]].astype(object) for l in range(j)))
                   for c, d in T])
    stats = dict(valid=0, leaves=0, nodes=0)
    SGo = ch.SG
    tup = []

    def rec(k):
        stats['nodes'] += 1
        if stats['nodes'] > limit:
            raise RuntimeError('tree too large')
        if k == n:
            stats['leaves'] += 1
            U = np.concatenate([Uf, np.array([S[u] for u in tup], dtype=object).T], axis=1)
            P = U.dot(adjn)
            if all(int(x) % det == 0 for x in P.flatten()):
                stats['valid'] += 1
            return
        cand = fixed[k - j]
        if tup:
            m = np.ones(len(cand), dtype=bool)
            for l, u in enumerate(tup):
                m &= (SGo[cand] @ S[u]) == beta[k, j + l]
            cand = cand[m]
        for u in cand:
            tup.append(int(u))
            okk = True
            for c, d, part in Tk[k - j]:
                tot = part + sum(int(c[j + l]) * S[w].astype(object) for l, w in enumerate(tup))
                if any(int(x) % d for x in tot):
                    okk = False
                    break
            if okk:
                rec(k + 1)
            tup.pop()

    rec(j)
    return stats


def main():
    out = sys.argv[1]
    args = sys.argv[2:]
    opts = dict(budget=60, order='large', branch=2)
    ks = []
    it = iter(args)
    for a in it:
        if a == '--colour':
            opts['colour'] = next(it)
        elif a == '--budget':
            opts['budget'] = int(next(it))
        elif a == '--branch':
            opts['branch'] = int(next(it))
        elif a == '--multirefl':
            opts['multirefl'] = True
        elif a == '--start':
            opts['start'] = int(next(it))
        else:
            ks.append(int(a))
    os.makedirs(out, exist_ok=True)
    for k in ks:
        t = time.time()
        r, Gn, S = row_data(k)
        order, perms = aut_group(k, Gn, S, r['aut'], verbose=False)
        o2 = dict(opts)
        if opts.get('multirefl'):
            from refl import find_reflections
            from chain import root_components
            se0 = Search(Gn, S, perms, order, {})
            compS, m = root_components(se0.ch)
            chosen, used = [], set()
            for nv, q, p in find_reflections(Gn, S, limit=200):
                ip = se0.ch.SG @ np.array([int(t) for t in nv], dtype=np.int64)
                comps = set(compS[(ip != 0) & (se0.ch.nrm == 2)].tolist())
                if len(comps) == 1 and not (comps & used):
                    chosen.append([int(t) for t in nv]); used |= comps
            if chosen:
                o2['normal'] = chosen
            print('  row %d: %d reflection normals' % (k, len(chosen)), flush=True)
        se = Search(Gn, S, perms, order, o2)
        ok, (base, levels, A, cls) = deepest_prefix(se)
        j = len(base)
        if 'start' in opts and opts['start'] < j:
            j = opts['start']; base = base[:j]; levels = levels[:j]
        Kj = int(libgap.Size(libgap.Stabilizer(se.A0, [b + 1 for b in base], libgap.OnTuples))) if j else order
        print('  row %d: prefix %d (%s), |K_j| = %d, %.1fs' % (k, j, ''.join(l['test'][0] if l['test'] != 'linear' else '.'
              for l in levels), Kj, time.time() - t), flush=True)
        full = complete_base(se, base)
        try:
            st = count_block(se, full, j, limit=opts.get('limit', 200000))
        except RuntimeError as e:
            print('  row %d: %s' % (k, e), flush=True)
            continue
        prod = 1
        for l in levels:
            prod *= l['count']
        bound = prod * st['valid']
        print('row %3d %-18s |S|=%4d prefix %2d %s |K_j|=%d block: valid %d leaves %d nodes %d  bound/aut = %s  %.1fs' % (
            k, r['roots'], len(S), j, ''.join(l['test'][0] if l['test'] != 'linear' else '.' for l in levels), Kj,
            st['valid'], st['leaves'], st['nodes'], bound / r['aut'], time.time() - t), flush=True)
        if bound == r['aut']:
            res = dict(levels=levels, prod=bound, base=[S[b].tolist() for b in full], block=dict(start=j, pruned=True, **st),
                       method='end block %s' % json.dumps(opts), row=k, roots=r['roots'], aut=r['aut'],
                       gram=Gn.tolist(), c=3, nS=len(S))
            if se.col is not None and any('colour' in l or l.get('ckeys') for l in levels):
                res['colour_mode'] = opts['colour']
                ncomp = int(se.compS.max()) + 1
                res['components'] = [S[np.nonzero(se.compS == a)[0]].tolist() for a in range(ncomp)]
                res['comp_colour'] = [int(se.col[np.nonzero(se.compS == a)[0][0]]) for a in range(ncomp)]
            json.dump(res, open(os.path.join(out, 'row%03d.json' % k), 'w'))


if __name__ == '__main__':
    main()
