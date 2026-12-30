"""Writes the Lean file of one row of Borcherds' table: the data (RowData), the chunk starts, the chunk counts and
the bound on |Aut| (lean/KovalSRG69/Catalogue/Rows/RowNNN.lean).

The enumeration is a faithful port of lean/KovalSRG69/Catalogue/EnumDefs.lean (same packing, same order), so that the
front list and the counts written here are exactly what the kernel computes.

A certificate with colour levels (test 'C': `components`, `comp_colour`) gets the root-component filter
of Colour.lean: the components of the roots are recomputed here (connected components of the graph of nonzero inner
products, a breadth-first spanning tree each) and must be the certificate's; the colours of the certificate; profile
facts for the components of equal size and different colours; the bound `aut_le` from `card_aut_le_colour`.  A block
certificate (`block`, the chain levels of b_0..b_{j-1}) gets the block test of Block.lean: the invariant
level and the integrality tests (Smith normal form, sympy) of each level k >= j, the number of leaves of the search
for the images of b_j..b_{n-1} (a port of `BlkData.leaves`), the bound `aut_le` from `card_aut_le_block`.

usage: emit_row.py borcherds_norm4.txt CERTDIR ROW OUTDIR [--target-nodes N]
  --target-nodes N  the size of a chunk of the enumeration (default 40000; 8000 for the certificates with c = 4, whose
                    enumerations have about 95,000 records)"""
import os, sys, json, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.set_int_max_str_digits(0)
from fractions import Fraction

F, OFF, OFF2 = 32, 128, 8192
BAD = (0, 0)


def bareiss(G):
    n = len(G); M = [list(map(int, r)) for r in G]; prev = 1
    for k in range(n - 1):
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[k][k] * M[i][j] - M[i][k] * M[k][j]
                assert num % prev == 0
                M[i][j] = num // prev
        prev = M[k][k]
    L = [[M[k][j] if j >= k else 0 for j in range(n)] for k in range(n)]
    d = [1] + [L[k][k] for k in range(n)]
    return L, d


class Enum:
    """Port of goL / scanDown / scanUp / child of EnumDefs.lean; lists are cons cells (head, tail)."""

    def __init__(self, n, L, d, c, fuel):
        self.n, self.L, self.d, self.c, self.fuel = n, L, d, c, fuel
        self.SH, self.MOD, self.TOP = 2 ** (F * (n - 1)), 2 ** F, 2 * OFF
        self.lv = [self.mk_level(k) for k in range(n)]
        self.nodes = 0

    def mk_level(self, k):
        n, L, d = self.n, self.L, self.d
        js = range(k + 1, n)
        Lp = sum(max(L[k][j], 0) * 2 ** (F * (n - 1 - j)) for j in js)
        Lm = sum(max(-L[k][j], 0) * 2 ** (F * (n - 1 - j)) for j in js)
        sp = sum(max(L[k][j], 0) for j in js); sm = sum(max(-L[k][j], 0) for j in js)
        return dict(dk=d[k], D=d[k + 1], Lp=Lp, Lm=Lm, cP=OFF * sm, cB=OFF * sp + d[k + 1] * OFF, w=2 ** (F * k))

    @staticmethod
    def absU(D, P, B, v):
        a = D * v + P
        return max(B - a, 0) + max(a - B, 0)

    def go(self, levels, leaf, X, E, z, acc):
        """levels: list of level indices from the top; acc: cons list."""
        self.nodes += 1
        if not levels:
            return leaf(X, E, z, acc)
        hd = self.lv[levels[0]]; rest = levels[1:]
        P = (X * hd['Lp'] // self.SH) % self.MOD + hd['cP']
        B = (X * hd['Lm'] // self.SH) % self.MOD + hd['cB']
        R = E * hd['dk']
        v0 = max(B - P, 0) // hd['D']
        lo = OFF if z else 0
        D = hd['D']

        def f(v, uu, a):
            num = R - uu
            if num % D == 0:
                return self.go(rest, leaf, X + v * hd['w'], num // D, z and v == OFF, a)
            return (BAD, a)

        if P <= B:
            if lo <= v0:
                return self.scan_down(D, P, B, R, lo, f, v0, self.scan_up(D, P, B, R, f, v0 + 1, acc))
            return self.scan_up(D, P, B, R, f, lo, acc)
        return (BAD, acc)

    def scan_down(self, D, P, B, R, lo, f, v, acc):
        for _ in range(self.fuel):
            u = self.absU(D, P, B, v); uu = u * u
            if uu <= R:
                if self.TOP <= v or v == 0:
                    return (BAD, acc)
                if v <= lo:
                    return f(v, uu, acc)
                acc = f(v, uu, acc); v = v - 1
            else:
                return acc
        return (BAD, acc)

    def scan_up(self, D, P, B, R, f, v, acc):
        vals = []; tail = None
        for _ in range(self.fuel):
            u = self.absU(D, P, B, v); uu = u * u
            if uu <= R:
                if self.TOP <= v or v == 0:
                    tail = (BAD, acc); break
                vals.append((v, uu)); v = v + 1
            else:
                tail = acc; break
        if tail is None and len(vals) == self.fuel:
            tail = (BAD, acc)
        res = tail
        for v, uu in reversed(vals):
            res = f(v, uu, res)
        return res


def to_list(cons):
    out = []
    while cons is not None:
        out.append(cons[0]); cons = cons[1]
    return out


def unpack(X, n):
    return [((X >> (F * j)) & (2 ** F - 1)) - OFF for j in range(n)]


def adjugate_det(B):
    """Exact det and adjugate of an integer matrix (fractions; small n)."""
    n = len(B)
    M = [[Fraction(B[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]; det = -det
        det *= M[col][col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fct = M[r][col]
                M[r] = [a - fct * b for a, b in zip(M[r], M[col])]
    inv = [row[n:] for row in M]
    adj = [[inv[i][j] * det for j in range(n)] for i in range(n)]
    assert all(x.denominator == 1 for row in adj for x in row) and det.denominator == 1
    return int(det), [[int(x) for x in row] for row in adj]


def lean_ilist(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def lean_iilist(rows):
    return '[' + ',\n    '.join(lean_ilist(r) for r in rows) + ']'


def salted(X, rng):
    """`X * 2^64 + s` with a random salt `s` (read back by `unsalt`): distinct low bits for the kernel's hashes."""
    return (X << 64) + rng.getrandbits(64)


def packx(v):
    """The packed vector `packFrom 0 v` of the Lean check: sum_a (v_a + OFF) 2^(F a)."""
    assert all(-OFF < x < OFF for x in v)
    return sum((x + OFF) << (F * a) for a, x in enumerate(v))


def packz(v):
    """The packed form read by `unpackL`: sum_a (v_a + 2^31) 2^(32 a)."""
    assert all(-2 ** 31 <= x < 2 ** 31 for x in v)
    return sum((x + 2 ** 31) << (32 * a) for a, x in enumerate(v))


def packn(v):
    """The packed form read by `unpackN`: sum_a v_a 2^(32 a)."""
    assert all(0 <= x < 2 ** 32 for x in v)
    return sum(x << (32 * a) for a, x in enumerate(v))


# The data definitions of a row are only read by the kernel (`decide +kernel`), so they are `noncomputable`: the
# compiler would recurse through every long literal list (`maximum recursion depth` beyond about 1500 entries).  The
# elaboration of one definition is limited by `maxHeartbeats` (default 200000; about 20000 numbers, or 10000
# triples, per definition), so a long list is split into definitions of weight at most WMAX, joined by
# `List.flatten`.  The weight of a term: its numbers (commas + 1), plus one per 200 characters.
WMAX = 4000
WINLINE = 400
# The kernel keeps the intermediate results of a declaration until its end (about 20 KB per comparison of two
# packed vectors): a histogram block of the profiles of the vectors of one norm has at most HISTW comparisons
# (about 2 GB besides the 2.4 GB of the imports).
HISTW = 100000
# The checks of the chunks of a group (`group_g`), measured on rows 14 and 17 (fit within 5%): 36 KB per enumeration
# node, 467 KB per record with sign (the linear tests of all levels), 20 KB per comparison of a record with a candidate
# of a refined level (for each key whose base test it passes), 25 KB per stored key count (a chunk stores the counts of
# a key, one per candidate, only if one of its records passes the key's base test: `candCountsS`), and 0.3 GB per
# group.  A chunk has at most `target` nodes and, unless the front would have too many chunks, at most CHUNKKB;
# consecutive chunks are grouped up to `target` nodes and GROUPKB.  A chunk above CHUNKKB (many records which pass
# the base test of a key with many candidates, e.g. all roots in one chunk) is checked in blocks of candidates
# (`chunk_j_base`, `chunk_j_b`: `chunkFull_of_blocks`), each block below CHUNKKB.  The front has at most MAXCHUNKS
# chunks (only the certificates with c = 4 have more, see `many`) and at most NLEVW stored key counts: `aut_le`
# (`Nlev`) adds up the stored key counts of all chunks in one declaration, about one heartbeat per stored count (row 14:
# 37894 counts, 38517 heartbeats of the default 200000).
CHUNKKB = 3500 * 1024
GROUPKB = 2000 * 1024
MAXCHUNKS = 300
NLEVW = 120000
# The candidates of an invariant level or a refined level are checked (`candP`) in blocks of at most CANDB
# (`invs_ok_of_blocks`, `refs_ok_of_blocks`; about 22 heartbeats per candidate), the packed key tests of the refined
# levels (`rtests_ok`) in blocks of candidates with at most RTB pairs (candidate, key) (`rtests_eq_of_blocks`; about
# 8 heartbeats per pair).
CANDB = 3000
RTB = 12000
# The orthogonality check of the root components (`ColData.orthB`) in blocks of roots with at most ORTHW packed
# products each (about 20 KB each, as the histogram blocks).
ORTHW = 60000
# The key counts of a chunk are stored in pieces (m, X) of m <= KPIECE counts, read by `unpackN m (unsalt X)` (unpacking
# one number of all counts would take time and memory quadratic in the number of candidates: about 10 bytes per
# square; without the salt the kernel's caches degenerate: row 14, level 0: 172283 instead of 20369 heartbeats).
KPIECE = 64


def weight(s):
    return s.count(',') + 1 + len(s) // 200


def lean_type_list(ty):
    return 'List %s' % (ty if ' ' not in ty else '(%s)' % ty)


def name_common(out, name, ty, items):
    """The entries `items` of a list, with a definition `name_z : ty` for the most frequent one: with tens of thousands of
    chunks most of them have the same counts (none), and Lean reads the name faster than the literal."""
    z = collections.Counter(items).most_common(1)[0][0]
    out.append('noncomputable def %s_z : %s := %s\n' % (name, ty, z))
    return [name + '_z' if s == z else s for s in items]


def list_defs(out, name, ty, items):
    """Writes `noncomputable def name : List ty` with the entries `items` (Lean terms): one literal list, or the parts
    `name_p0, name_p1, ...` of weight at most WMAX each and `name` their `List.flatten`."""
    parts, cur, cw = [], [], 0
    for s in items:
        w = weight(s)
        if cur and cw + w > WMAX:
            parts.append(cur); cur, cw = [], 0
        cur.append(s); cw += w
    parts.append(cur)
    T = lean_type_list(ty)
    if len(parts) == 1:
        out.append('noncomputable def %s : %s := [%s]\n' % (name, T, ',\n  '.join(parts[0])))
        return
    for p, ps in enumerate(parts):
        out.append('noncomputable def %s_p%d : %s := [%s]\n' % (name, p, T, ',\n  '.join(ps)))
    out.append('noncomputable def %s : %s := List.flatten [%s]\n'
               % (name, T, ', '.join('%s_p%d' % (name, p) for p in range(len(parts)))))


def list_term(out, name, ty, items):
    """The Lean term of the list `items`: the literal list if it is light (weight at most WINLINE), else `name`, written
    by `list_defs`."""
    if sum(weight(s) for s in items) <= WINLINE:
        return '[%s]' % ', '.join(items)
    list_defs(out, name, ty, items)
    return name


def main():
    src, certdir, k, outdir = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    cert = json.load(open(os.path.join(certdir, 'row%03d.json' % k)))
    target = 8000 if cert['c'] == 4 else 40000
    if '--target-nodes' in sys.argv:
        target = int(sys.argv[sys.argv.index('--target-nodes') + 1])
    G = cert['gram']; n = len(G); c = cert['c']
    base = cert['base']
    levels = cert['levels']
    # a block certificate (Block.lean): the chain levels b_0..b_{j-1}, then a search for the images of
    # b_j..b_{n-1}; the levels from j on are written as linear levels (their bounds are not used)
    blk = cert.get('block')
    if blk:
        jB = blk['start']
        assert len(levels) == jB < n and len(base) == n and c >= 3
        levels = levels + [dict(test='linear') for _ in range(n - jB)]
    assert cert['prod'] == cert['aut'], 'certificate not exact'
    assert all(l['test'] in ('linear', 'R', 'S', 'I', 'IR', 'IS', 'C', 'CI') for l in levels), 'inexact level'
    assert all('ckeys' not in l and (l['test'] in ('C', 'CI')) == ('colour' in l) for l in levels), 'colour keys'
    L, d = bareiss(G)
    assert d[n] == 1
    Lam = 1
    for i in range(n):
        Lam = Lam * d[i] * d[i + 1] // math.gcd(Lam, d[i] * d[i + 1])
    w = [Lam // (d[i] * d[i + 1]) for i in range(n)]
    sc = [Lam // d[i] for i in range(n + 1)]
    Lmax = max(abs(x) for r in L for x in r)
    assert n * (2 * OFF) * Lmax < 2 ** F
    E0 = c * d[n]
    fuel = 2 * OFF + 2
    hvec = [[sum(G[a][cc] * b[cc] for cc in range(n)) for a in range(n)] for b in base]
    assert max(abs(x) for r in hvec for x in r) < OFF2
    assert n * (2 * OFF) * (2 * OFF2) < 2 ** F
    Bm = [[base[j][a] for j in range(n)] for a in range(n)]   # columns = base vectors
    det, adj = adjugate_det(Bm)
    en = Enum(n, L, d, c, fuel)
    import numpy as np
    hvec_np = np.array(hvec, dtype=np.int64)
    refl = [(i, l_) for i, l_ in enumerate(levels) if l_['test'] != 'linear']
    # the slots (refined level, key) of the key counts, with their numbers of candidates
    slots = [(ri, kk_i) for ri, (i, l_) in enumerate(refl) for kk_i in range(len(l_['keys']))]
    slotL = np.array([refl[ri][1]['lin'] for ri, kk_i in slots], dtype=np.int64)

    def rec_pass(recs):
        """Per record: the number of its signs (0, 1, 2) which pass the base test of each slot."""
        NP = np.zeros((len(recs), len(slots)), dtype=np.int64)
        if not recs:
            return NP
        X1 = np.array([unpack(X, n) for (X, q) in recs], dtype=np.int64).reshape(-1, n)
        Q1 = np.array([q for (X, q) in recs], dtype=np.int64)
        for sgn in (1, -1):
            V = sgn * X1
            si = 0
            for i, l_ in refl:
                ipb = V @ hvec_np[:i].T if i else np.zeros((len(V), 0), dtype=np.int64)
                for kk in l_['keys']:
                    okb = (Q1 == kk[0])
                    for j in range(i):
                        okb &= ipb[:, j] == kk[j + 2]
                    NP[:, si] += okb
                    si += 1
        return NP

    def chunk_stats(sz, ch):
        """The estimated kernel memory (KB) of the checks of a chunk (see CHUNKKB), the numbers of records with sign
        which pass the base test of each slot, and the number of stored key counts."""
        W = NP[[rix[r[0]] for r in ch]].sum(axis=0) if ch else np.zeros(len(slots), dtype=np.int64)
        stored = int(((W > 0) * slotL).sum())
        return 36 * sz + 2 * 467 * len(ch) + 20 * int((W * slotL).sum()) + 25 * stored, W, stored

    def block_kb(sz, ch, W, M):
        """The estimated kernel memory (KB) of the key counts of a chunk for a block of M candidates."""
        return (36 * sz + 300 * 1024 + 6 * len(ch) * len(slots)
                + int(((20 * W + 25 * (W > 0)) * np.minimum(slotL, M)).sum()))

    # choose k0: the largest k0 (fewest top levels) with every chunk below the target size and CHUNKKB (see NLEVW)
    NP, rix = None, None
    prev = None
    for t in range(1, n + 1):
        k0 = n - t
        en.nodes = 0
        front = to_list(en.go(list(range(n - 1, k0 - 1, -1)), lambda X, E, z, a: ((X, 2 * E + (1 if z else 0)), a),
                              0, E0, True, None))
        assert BAD not in front
        sizes, chunks = [], []
        for st in front:
            en.nodes = 0
            recs = to_list(en.go(list(range(k0 - 1, -1, -1)),
                                 lambda X, E, z, a: a if z else ((X, c - E), a), st[0], st[1] // 2, st[1] % 2 == 1, None))
            assert BAD not in recs
            sizes.append(en.nodes); chunks.append(recs)
        if NP is None:
            allr = [r for ch in chunks for r in ch]
            NP = rec_pass(allr)
            rix = {r[0]: ix for ix, r in enumerate(allr)}
        stats = [chunk_stats(sz, ch) for sz, ch in zip(sizes, chunks)]
        est = [st_[0] for st_ in stats]
        too_many = len(front) > MAXCHUNKS or sum(st_[2] for st_ in stats) > NLEVW
        if prev is not None and too_many and max(prev[2]) <= target:
            k0, front, sizes, chunks, est, stats = prev
            break
        if (max(sizes) <= target and (max(est) <= CHUNKKB or too_many)) or k0 == 0:
            break
        prev = (k0, front, sizes, chunks, est, stats)
    # the chunks above CHUNKKB are checked in blocks of M candidates (the largest M with each block below CHUNKKB);
    # the others in groups of consecutive chunks
    split = {}
    for j, (sz, ch) in enumerate(zip(sizes, chunks)):
        if est[j] <= CHUNKKB:
            continue
        W = stats[j][1]
        Lne = int(max((slotL[si] for si in range(len(slots)) if W[si] > 0), default=1))
        lo, hi = 1, Lne
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if block_kb(sz, ch, W, mid) <= CHUNKKB:
                lo = mid
            else:
                hi = mid - 1
        M = lo
        split[j] = (M, -(-Lne // M), 36 * sz + 300 * 1024 + 2 * 467 * len(ch) + 6 * len(ch) * len(slots),
                    block_kb(sz, ch, W, M))
    units, cur, curn, cure = [], [], 0, 0
    for j, (sz, e) in enumerate(zip(sizes, est)):
        if j in split:
            if cur:
                units.append(('group', cur)); cur, curn, cure = [], 0, 0
            units.append(('split', j))
            continue
        if cur and (curn + sz > target or cure + e > GROUPKB):
            units.append(('group', cur)); cur, curn, cure = [], 0, 0
        cur.append(j); curn += sz; cure += e
    if cur:
        units.append(('group', cur))
    groups = [u[1] for u in units if u[0] == 'group']
    gest = [sum(est[j] for j in js) for js in groups] + [max(split[j][2], split[j][3]) for j in split]
    allrecs = [r for ch in chunks for r in ch]
    beta = [[sum(base[i][a] * hvec[j][a] for a in range(n)) for j in range(n)] for i in range(n)]
    # linear counts per chunk
    counts = []
    for ch in chunks:
        cs = [0] * n
        for (X, q) in ch:
            x = unpack(X, n)
            for sgn in (1, -1):
                v = [sgn * t for t in x]
                ips = [sum(v[a] * hvec[j][a] for a in range(n)) for j in range(n)]
                for i in range(n):
                    if q == beta[i][i] and all(ips[j] == beta[i][j] for j in range(i)):
                        cs[i] += 1
        counts.append(cs)
    tot = [sum(cs[i] for cs in counts) for i in range(n)]
    import numpy as np
    G_np = np.array(G, dtype=np.int64)
    base_np = np.array(base, dtype=np.int64)
    # all records with signs, per chunk: vectors, norms
    chunk_vecs = []
    for ch in chunks:
        vs, qs = [], []
        for (X, q) in ch:
            x = unpack(X, n)
            vs.append(x); qs.append(q)
            vs.append([-t for t in x]); qs.append(q)
        chunk_vecs.append((np.array(vs, dtype=np.int64).reshape(-1, n), np.array(qs, dtype=np.int64)))
    refines, rtests_data, kcounts = [], [], [[] for _ in chunks]
    # the root-component filter (Colour.lean): the roots in the order of the invariant level of norm 2, their
    # components (connected components of the graph of nonzero inner products), a spanning tree of each component
    # (breadth first: parent, depth; the tree root is the first root of the component), the colours of the
    # certificate; the colour levels (level, colour of b_i, the roots of the candidates)
    colour = any('colour' in l_ for l_ in levels)
    clevels = []
    if colour:
        assert c >= 3
        roots = sorted((tuple(int(t) for t in v) for (V, Qs) in chunk_vecs for v, qq in zip(V, Qs) if qq == 2),
                       key=packx)
        ridx = {v: t for t, v in enumerate(roots)}
        RT = np.array(roots, dtype=np.int64).reshape(-1, n)
        IPR = RT @ G_np @ RT.T
        rcomp, rpar, rdep, tops = [-1] * len(roots), [0] * len(roots), [0] * len(roots), []
        for s0 in range(len(roots)):
            if rcomp[s0] >= 0:
                continue
            a = len(tops)
            tops.append(s0); rcomp[s0] = a; rpar[s0] = s0
            queue = [s0]
            for x in queue:
                for y in np.nonzero(IPR[x] != 0)[0].tolist():
                    if rcomp[y] < 0:
                        rcomp[y] = a; rpar[y] = x; rdep[y] = rdep[x] + 1; queue.append(y)
        # the colours of the certificate's components (the same partition of the roots)
        cert_comp = {}
        for P, cc in zip(cert['components'], cert['comp_colour']):
            for v in P:
                cert_comp[tuple(v)] = (len(P), cc, tuple(P[0]))
        assert len(cert_comp) == len(roots) and set(cert_comp) == set(roots)
        ccol = []
        for a, t0 in enumerate(tops):
            mem = [roots[t] for t in range(len(roots)) if rcomp[t] == a]
            assert len({cert_comp[v][2] for v in mem}) == 1 and cert_comp[mem[0]][0] == len(mem), 'components differ'
            ccol.append(cert_comp[roots[t0]][1])
        csize = [rcomp.count(a) for a in range(len(tops))]

    def packCond(h, sval):
        """The packed condition `Bf w x = sval` for `h = G x` (`packCond` of the Lean check)."""
        M = sum((h[a] + OFF2) * 2 ** (F * (n - 1 - a)) for a in range(n))
        z = sval + OFF * sum(h)
        return (M, max(z, 0), max(-z, 0))

    Nlev = list(tot)
    hvec_np = np.array(hvec, dtype=np.int64)
    for i, lv_ in enumerate(levels):
        if lv_['test'] == 'linear':
            continue
        # the linear class of level i: all short vectors with the norm and inner products of b_i
        cands = []
        for (V, Qs) in chunk_vecs:
            if len(V) == 0:
                continue
            ips = V @ hvec_np[:i].T if i else np.zeros((len(V), 0), dtype=np.int64)
            ok = (Qs == beta[i][i])
            for j in range(i):
                ok &= ips[:, j] == beta[i][j]
            cands += [tuple(int(t) for t in v) for v in V[ok]]
        bi = tuple(base[i])
        assert bi in cands and len(cands) == len(set(cands)) == tot[i] == lv_['lin'], (i, len(cands), tot[i], lv_['lin'])
        # b_i first, then by the packed vector (strictly increasing, the duplicate test `distinctN`)
        cands = [bi] + sorted((c for c in cands if c != bi), key=packx)
        assert all(packx(a) < packx(b) for a, b in zip(cands[1:], cands[2:]))
        gvs = [[int(t) for t in G_np @ np.array(c)] for c in cands]
        assert max(abs(t) for g in gvs for t in g) < OFF2
        keys = lv_['keys']
        refines.append((i, [list(c) for c in cands], gvs, keys))
        rt = [((max(kk[0], 0), [packCond(hvec[j], kk[j + 2]) for j in range(i)]), [packCond(gv, kk[1]) for gv in gvs])
              for kk in keys]
        rtests_data.append(rt)
        # key counts per chunk: for each candidate, each key
        C = np.array(cands, dtype=np.int64)
        GC = C @ G_np            # rows: (G v)^T for each candidate
        totals = np.zeros((len(cands), len(keys)), dtype=np.int64)
        for cj, (V, Qs) in enumerate(chunk_vecs):
            per = np.zeros((len(cands), len(keys)), dtype=np.int64)
            nonempty = [False] * len(keys)
            if len(V):
                ipb = V @ hvec_np[:i].T if i else np.zeros((len(V), 0), dtype=np.int64)
                ipc = V @ GC.T     # |V| x |cands|
                for kk_i, kk in enumerate(keys):
                    okb = (Qs == kk[0])
                    for j in range(i):
                        okb &= ipb[:, j] == kk[j + 2]
                    nonempty[kk_i] = bool(okb.any())
                    per[:, kk_i] = ((ipc == kk[1]) & okb[:, None]).sum(axis=0)
            # no stored counts (`[]`) for a key whose base test no record of the chunk passes (`candCountsS`)
            kcounts[cj].append([row if ne else [] for row, ne in zip(per.T.tolist(), nonempty)])
            totals += per
        ints_i = lv_.get('ints', [])
        Bv = [list(base[j]) for j in range(i)]

        def int_ok(u):
            return all(all((sum(cs[j] * Bv[j][a] for j in range(i)) + cs[i] * u[a]) % dd == 0 for a in range(n))
                       for cs, dd in ints_i)
        assert int_ok(list(base[i]))
        colok = [True] * len(cands)
        if 'colour' in lv_:
            idx = [ridx[c_] for c_ in cands]
            cl = ccol[rcomp[idx[0]]]
            assert cl == lv_['colour'], (i, cl, lv_['colour'])
            colok = [ccol[rcomp[t]] == cl for t in idx]
            clevels.append((i, cl, idx))
        good = sum(1 for m in range(len(cands))
                   if all(totals[m, t] == totals[0, t] for t in range(len(keys))) and int_ok(list(cands[m]))
                   and colok[m])
        assert good == lv_['count'], (i, good, lv_['count'])
        Nlev[i] = good
    N = 1
    for t_ in (Nlev[:jB] if blk else Nlev):
        N *= t_
    Npre = N
    if not blk:
        assert N == cert['aut'], (N, cert['aut'], Nlev, [l['count'] for l in levels])
    # invariant levels (InvRow.lean): all vectors of norm 1, 2, 3 (both signs); the keys [j, t] of the norm-3 level
    # count the vectors w of level j with Bf(w, x) = t
    INV = [(1, []), (2, []), (3, [[1, 1], [1, 2], [0, 1]])] if c >= 3 else []
    invs, ncounts, hists = [], [[] for _ in chunks], []
    lvl_vecs = []
    for (q, ikeys) in INV:
        cands = sorted((tuple(int(t) for t in v) for (V, Qs) in chunk_vecs for v, qq in zip(V, Qs) if qq == q),
                       key=packx)
        assert all(packx(a_) < packx(b_) for a_, b_ in zip(cands, cands[1:]))
        assert all(abs(int(t)) < OFF2 for cv in cands for t in G_np @ np.array(cv))
        invs.append((q, cands, ikeys))
        lvl_vecs.append(np.array(cands, dtype=np.int64).reshape(-1, n))
        for cj, (V, Qs) in enumerate(chunk_vecs):
            ncounts[cj].append(int((Qs == q).sum()) if len(V) else 0)
    for li, (q, cands, ikeys) in enumerate(invs):
        C = lvl_vecs[li]
        if ikeys:
            cols = []
            for (j, t) in ikeys:
                W = lvl_vecs[j]
                cols.append(((W @ G_np @ C.T) == t).sum(axis=0) if len(W) else np.zeros(len(C), dtype=np.int64))
            profs = [tuple(int(col[m]) for col in cols) for m in range(len(C))]
            per = 2 * sum(len(lvl_vecs[j]) for (j, t) in ikeys if j < len(lvl_vecs))
            per = sum(len(lvl_vecs[j]) for (j, t) in ikeys)
            M = max(1, min(len(C), HISTW // max(per, 1)))
        else:
            profs = [() for _ in range(len(C))]
            M = max(1, len(C))
        K = max(1, -(-len(C) // M))
        blocks = []
        for kb in range(K):
            cnt = collections.Counter(profs[kb * M:(kb + 1) * M])
            blocks.append(sorted(cnt.items()))
        hists.append((M, blocks))
    # the block test (Block.lean): per level k >= j the invariant level of the norm of b_k and the integrality tests
    # of b_0..b_k (Smith normal form: (c, d) with d | sum_l c_l b_l and d not dividing c_k, c mod d); the search
    # below is a port of `BlkData.leaves`
    blvs, bints, bleaves = [], [], 0
    if blk:
        from sympy import Matrix, ZZ
        from sympy.matrices.normalforms import smith_normal_decomp
        for k_ in range(jB, n):
            blvs.append(next(vi for vi, (qq, cs_, ks_) in enumerate(invs) if qq == beta[k_][k_]))
            A_ = Matrix([[base[l][a] for l in range(k_ + 1)] for a in range(n)])
            D_, U_, V_ = smith_normal_decomp(A_, domain=ZZ)
            assert D_ == U_ * A_ * V_
            T_ = []
            for i_ in range(k_ + 1):
                d_ = abs(int(D_[i_, i_]))
                if d_ > 1:
                    cs_ = [int(V_[l, i_]) % d_ for l in range(k_ + 1)]
                    if cs_[k_] % d_:
                        assert all(sum(cs_[l] * base[l][a] for l in range(k_ + 1)) % d_ == 0 for a in range(n))
                        T_.append((cs_, d_))
            bints.append(T_)
        fixc = {}
        for k_ in range(jB, n):
            Wv = invs[blvs[k_ - jB]][1]
            Wm = np.array(Wv, dtype=np.int64).reshape(-1, n)
            okm = np.ones(len(Wv), dtype=bool)
            for l in range(jB):
                okm &= (Wm @ hvec_np[l]) == beta[k_][l]
            fixc[k_] = [Wv[t] for t in np.nonzero(okm)[0]]

        def bstep(k_, tup, u):
            if any(int(np.array(u) @ G_np @ np.array(w)) != beta[k_][jB + l] for l, w in enumerate(tup)):
                return False
            xs = tup + [u]
            return all(all((sum(cs_[l] * base[l][a] for l in range(jB)) +
                            sum(cc * x[a] for cc, x in zip(cs_[jB:], xs))) % d_ == 0 for a in range(n))
                       for cs_, d_ in bints[k_ - jB])

        def bsearch(k_, tup):
            if k_ == n:
                return 1
            return sum(bsearch(k_ + 1, tup + [u]) for u in fixc[k_] if bstep(k_, tup, u))
        bleaves = bsearch(jB, [])
        N = Npre * bleaves
        assert N == cert['aut'], (N, cert['aut'], Npre, bleaves)
    # the colour certificate: profile facts for the components of equal size and different colours (the smallest
    # invariant level and the first value t which tell them apart), and the blocks of the orthogonality check
    cfacts, orthM, orthK = [], 1, 1
    if colour:
        assert invs[1][0] == 2 and invs[1][1] == roots
        K_ = len(tops)
        need = [(a, b) for a in range(K_) for b in range(a + 1, K_) if ccol[a] != ccol[b] and csize[a] == csize[b]]
        hcache = {}

        def chist(a, j, t):
            if (a, j, t) not in hcache:
                P = RT[[x for x in range(len(roots)) if rcomp[x] == a]]
                W = lvl_vecs[j]
                hcache[(a, j, t)] = collections.Counter(((W @ G_np @ P.T) == t).sum(axis=1).tolist()) if len(W) else {}
            return hcache[(a, j, t)]
        fd = {}
        for a, b in need:
            found = False
            for j in sorted(range(len(invs)), key=lambda j_: len(invs[j_][1])):
                for t in (1, 2, -1, -2, 0):
                    ha, hb = chist(a, j, t), chist(b, j, t)
                    diff = [k_ for k_ in sorted(set(ha) | set(hb)) if ha.get(k_, 0) != hb.get(k_, 0)]
                    if diff:
                        fd[(a, j, t, diff[0])] = ha.get(diff[0], 0)
                        fd[(b, j, t, diff[0])] = hb.get(diff[0], 0)
                        found = True
                        break
                if found:
                    break
            assert found, ('components not separated', a, b)
        cfacts = [(a, j, t, k_, v) for (a, j, t, k_), v in sorted(fd.items())]
        # per root: the later roots of other components (one packed product each); blocks of orthM roots with at
        # most ORTHW products each
        NRt = len(roots)
        rc = np.array(rcomp)
        ocost = [int((rc[t + 1:] != rc[t]).sum()) for t in range(NRt)]
        orthM = 1
        for M_ in range(NRt, 0, -1):
            if max(sum(ocost[a:a + M_]) for a in range(0, NRt, M_)) <= ORTHW:
                orthM = M_
                break
        orthK = -(-NRt // orthM)
    # order facts of the chunks and the front
    for st, ch in zip(front, chunks):
        xs = [r[0] for r in ch]
        assert all(a < b for a, b in zip(xs, xs[1:]))
        assert all(st[0] <= x < st[0] + 2 ** (F * k0) for x in xs)
    fx = [st[0] for st in front]
    assert all(a < b for a, b in zip(fx, fx[1:])) and all(x % 2 ** (F * k0) == 0 for x in fx)
    name = 'Row%03d' % k
    # literal tables
    lv = [en.lv[kk] for kk in range(n)]
    Hsum = [sum(hvec[j]) for j in range(n)]
    Mvec = [sum((hvec[j][a] + OFF2) * 2 ** (F * (n - 1 - a)) for a in range(n)) for j in range(n)]
    tests = []
    for i in range(n):
        conds = []
        for j in range(i):
            z = beta[i][j] + OFF * Hsum[j]
            conds.append((Mvec[j], max(z, 0), max(-z, 0)))
        tests.append((max(beta[i][i], 0), conds))
    ONESv = sum(2 ** (F * (n - 1 - a)) for a in range(n))
    ZERO = sum(OFF * 2 ** (F * j) for j in range(n))
    # A row with more than MAXCHUNKS chunks (c = 4: up to 44,103) is written in the form of ChunkBlocks.lean: the kernel
    # walks along the lists once per group.  With `getD j` for every chunk j a late group would need hundreds of GB.
    many = len(front) > MAXCHUNKS
    out = []
    out.append('import KovalSRG69.Catalogue.%s\n%s' % ('Colour' if colour else 'Block' if blk else 'InvRow',
                                                      'import KovalSRG69.Catalogue.ChunkBlocks\n' if many else ''))
    out.append('/-! Row %d of Borcherds\' table (root system `%s`): `|Aut| ≤ %d`; %d chunks in %d groups, %d records. -/\n'
               % (k, cert['roots'], N, len(front), len(groups), len(allrecs)))
    out.append('namespace KovalSRG69.Catalogue.Rows.%s\n\nopen KovalSRG69.Catalogue\n' % name)
    lvs = ',\n    '.join('⟨%d, %d, %d, %d, %d, %d, %d⟩' % (l['dk'], l['D'], l['Lp'], l['Lm'], l['cP'], l['cB'], l['w']) for l in lv)
    tst = ',\n    '.join('(%d, [%s])' % (q, ', '.join('(%d, %d, %d)' % c for c in cs)) for q, cs in tests)
    import random
    rng = random.Random(1000003 * k + 17)
    # the data (see `list_defs`): refined levels, invariant levels, key tests; salts drawn in this order
    list_defs(out, 'refP', 'ℕ × List ℕ × List ℕ', [
        '(%d, %s, %s)' % (i_, list_term(out, 'refC%d' % ri, 'ℕ', [str(salted(packx(v), rng)) for v in c_]),
                          list_term(out, 'refK%d' % ri, 'ℕ', [str(packz(kk)) for kk in k_]))
        for ri, (i_, c_, g_, k_) in enumerate(refines)])
    list_defs(out, 'invP', 'ℕ × List ℕ × List ℕ', [
        '(%d, %s, %s)' % (q, list_term(out, 'invC%d' % li, 'ℕ', [str(salted(packx(v), rng)) for v in cs]),
                          list_term(out, 'invK%d' % li, 'ℕ', [str(packz(kk)) for kk in ks]))
        for li, (q, cs, ks) in enumerate(invs)])
    list_defs(out, 'rtestsP', 'List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))', [
        list_term(out, 'rtL%d' % ri, '(ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)', [
            '((%d, [%s]), %s)' % (bq, ', '.join('(%d, %d, %d)' % cc for cc in bcs),
                                  list_term(out, 'rtC%d_%d' % (ri, t), 'ℕ × ℕ × ℕ',
                                            ['(%d, %d, %d)' % (salted(cc[0], rng), cc[1], cc[2]) for cc in ccs]))
            for t, ((bq, bcs), ccs) in enumerate(rt)])
        for ri, rt in enumerate(rtests_data)])
    out.append('noncomputable def R : RowData where\n  n := %d\n  gram := %s\n  L := %s\n  d := %s\n  w := %s\n  sc := %s\n'
               '  Λ := %d\n  c := %d\n  F := %d\n  OFF := %d\n  Lmax := %d\n  fuel := %d\n  k0 := %d\n  E0 := %d\n'
               '  base := %s\n  hvec := %s\n  OFF2 := %d\n  adjB := %s\n  δ := %d\n  lv := [%s]\n  tests := [%s]\n'
               '  ONESv := %d\n  ZERO := %d\n  refines := refP.map unpackRef\n  rtests := rtestsP.map unpackRT\n'
               '  ints := %s\n'
               '  invs := invP.map RowData.unpackInv\n'
               % (n, lean_iilist(G), lean_iilist(L), lean_ilist(d), lean_ilist(w), lean_ilist(sc), Lam, c, F, OFF,
                  Lmax, fuel, k0, E0, lean_iilist(base), lean_iilist(hvec), OFF2, lean_iilist(adj), det, lvs, tst,
                  ONESv, ZERO,
                  '[' + ', '.join('(%d, [%s])' % (i_, ', '.join('([%s], %d)' % (', '.join(map(str, cs)), dd)
                                                                for cs, dd in l_['ints']))
                                  for i_, l_ in enumerate(levels) if l_.get('ints')) + ']'))
    if many:
        # the packed starts X end with more than 64 zero bits: salted, as the candidates (`unsalt`)
        rngf = random.Random(1000003 * k + 31)
        list_defs(out, 'frontS', 'ℕ × ℕ', ['(%d, %d)' % (salted(X, rngf), y) for X, y in front])
        out.append('noncomputable def front : List (ℕ × ℕ) := frontS.map fun p => (unsalt p.1, p.2)\n')
    else:
        list_defs(out, 'front', 'ℕ × ℕ', ['(%d, %d)' % st for st in front])
    common = name_common if many else lambda out, name, ty, items: items
    list_defs(out, 'counts', 'List ℕ', common(out, 'counts', 'List ℕ', [lean_ilist(cs) for cs in counts]))
    rngk = random.Random(1000003 * k + 29)

    def pieces(row):
        """The pieces `(m, X)` of a list of key counts, `X` salted (see `unsalt`): the packed counts agree in their
        lowest 64 bits in large groups (their first counts are small)."""
        return '[%s]' % ', '.join('(%d, %d)' % (len(row[a:a + KPIECE]), salted(packn(row[a:a + KPIECE]), rngk))
                                  for a in range(0, len(row), KPIECE))
    kty = 'List (List (List (ℕ × ℕ)))'
    list_defs(out, 'kcountsP', kty, common(out, 'kcountsP', kty, [
        '[' + ', '.join('[' + ', '.join(pieces(row) for row in per) + ']' for per in kc) + ']' for kc in kcounts]))
    out.append('noncomputable def kcounts : List (List (List (List ℕ))) :=\n'
               '  kcountsP.map fun c => c.map fun l => l.map fun ps => ps.flatMap fun p => unpackN p.1 (unsalt p.2)\n')
    list_defs(out, 'ncounts', 'List ℕ', common(out, 'ncounts', 'List ℕ', [lean_ilist(r) for r in ncounts]))
    for li, (M, blocks) in enumerate(hists):
        list_defs(out, 'hist%d' % li, 'List (List ℕ × ℕ)', [
            list_term(out, 'hist%d_b%d' % (li, kb), 'List ℕ × ℕ',
                      ['([%s], %d)' % (', '.join(str(t) for t in pr), ct) for pr, ct in bl])
            for kb, bl in enumerate(blocks)])
    if colour:
        # the colour certificate (Colour.lean)
        out.append('noncomputable def CD : ColData where\n  rlev := 1\n  roots := %s\n  top := %s\n  col := %s\n'
                   '  facts := [%s]\n  levels := [%s]\n'
                   % (list_term(out, 'colRoots', 'ℕ × ℕ × ℕ', ['(%d, %d, %d)' % e for e in zip(rcomp, rpar, rdep)]),
                      lean_ilist(tops), lean_ilist(ccol), ', '.join('(%d, %d, %d, %d, %d)' % f for f in cfacts),
                      ', '.join('(%d, %d, %s)' % (i_, cl_, list_term(out, 'colIdx%d' % i_, 'ℕ', [str(t) for t in idx_]))
                                for i_, cl_, idx_ in clevels)))
    if blk:
        # the block certificate (Block.lean)
        out.append('noncomputable def BK : BlkData where\n  j := %d\n  lvs := %s\n  ints := [%s]\n'
                   % (jB, lean_ilist(blvs), ', '.join('[%s]' % ', '.join('(%s, %d)' % (lean_ilist(cs_), d_)
                                                                        for cs_, d_ in T_) for T_ in bints)))
    out.append('theorem static_ok : R.staticB = true := by decide +kernel\n')
    out.append('theorem base_ok : R.baseB = true := by decide +kernel\n')
    out.append('theorem tables_ok : R.tablesB = true := by decide +kernel\n')
    out.append('theorem enum_ok : R.enumB front = true := by decide +kernel\n')
    out.append('theorem gram_ok : R.gramB = true := by decide +kernel\n')
    out.append('theorem ints_ok : R.intsB = true := by decide +kernel\n')
    Ls = [len(c_) for (i_, c_, g_, k_) in refines]
    Ks = [len(k_) for (i_, c_, g_, k_) in refines]
    if sum(L_ * K_ for L_, K_ in zip(Ls, Ks)) <= RTB:
        out.append('theorem rtests_ok : R.rtests = R.refTestsP := by decide +kernel\n')
    else:
        lo, hi = 1, max(Ls)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if sum(K_ * min(mid, L_) for L_, K_ in zip(Ls, Ks)) <= RTB:
                lo = mid
            else:
                hi = mid - 1
        Mrt, NBrt = lo, -(-max(Ls) // lo)
        for b in range(NBrt):
            out.append('theorem rtests_b%d : R.rtests.map (RowData.blockRT %d %d) = R.refTestsP.map (RowData.blockRT %d %d) '
                       ':= by decide +kernel\n' % (b, b * Mrt, Mrt, b * Mrt, Mrt))
        out.append('theorem rtests_t : R.rtests.map (RowData.dropRT (%d * %d)) = R.refTestsP.map (RowData.dropRT (%d * %d)) '
                   ':= by decide +kernel\n' % (NBrt, Mrt, NBrt, Mrt))
        alts = '\n'.join('  | %d, _ => rtests_b%d' % (b, b) for b in range(NBrt))
        out.append('theorem rtests_bs : ∀ b < %d, R.rtests.map (RowData.blockRT (b * %d) %d) = '
                   'R.refTestsP.map (RowData.blockRT (b * %d) %d) := by\n'
                   '  intro b hb\n  exact match b, hb with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                   % (NBrt, Mrt, Mrt, Mrt, Mrt, alts, NBrt))
        out.append('theorem rtests_ok : R.rtests = R.refTestsP := RowData.rtests_eq_of_blocks %d %d rtests_bs rtests_t\n'
                   % (Mrt, NBrt))
    if invs:
        # the candidates of each invariant level in blocks of at most CANDB (`invs_ok_of_blocks`)
        out.append('theorem invh_ok : R.invs.all R.invHead = true := by decide +kernel\n')
        cblk = []
        for li, (q, cs, ks) in enumerate(invs):
            Mi = max(1, min(len(cs), CANDB))
            Ki = max(1, -(-len(cs) // Mi))
            cblk.append((Mi, Ki))
            for kb in range(Ki):
                out.append('theorem cands%d_%d : R.candsOKr %d %d %d = true := by decide +kernel\n'
                           % (li, kb, li, kb * Mi, Mi))
            alts = '\n'.join('  | %d, _ => cands%d_%d' % (kb, li, kb) for kb in range(Ki))
            out.append('theorem cands%d : ∀ k < %d, R.candsOKr %d (k * %d) %d = true := by\n'
                       '  intro k hk\n'
                       '  exact match k, hk with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                       % (li, Ki, li, Mi, Mi, alts, Ki))
        alts = '\n'.join('  | %d, _ => ⟨%d, %d, by decide +kernel, cands%d⟩' % (li, Mi, Ki, li)
                         for li, (Mi, Ki) in enumerate(cblk))
        out.append('theorem invs_ok : R.invs.all R.invOK = true := by\n'
                   '  refine RowData.invs_ok_of_blocks invh_ok fun vi hvi => ?_\n'
                   '  have hl : R.invs.length = %d := by decide +kernel\n'
                   '  rw [hl] at hvi\n'
                   '  exact match vi, hvi with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                   % (len(invs), alts, len(invs)))
    else:
        out.append('theorem invs_ok : R.invs.all R.invOK = true := by decide +kernel\n')
    if sum(Ls) <= CANDB:
        out.append('theorem refs_ok : R.refines.all R.refOK = true := by decide +kernel\n')
    else:
        # the candidates of each refined level in blocks of at most CANDB (`refs_ok_of_blocks`)
        out.append('theorem refh_ok : R.refines.all R.refHead = true := by decide +kernel\n')
        rblk = []
        for ri, L_ in enumerate(Ls):
            Mi = max(1, min(L_, CANDB))
            Ki = max(1, -(-L_ // Mi))
            rblk.append((Mi, Ki))
            for kb in range(Ki):
                out.append('theorem refc%d_%d : R.refCandsOKr %d %d %d = true := by decide +kernel\n'
                           % (ri, kb, ri, kb * Mi, Mi))
            alts = '\n'.join('  | %d, _ => refc%d_%d' % (kb, ri, kb) for kb in range(Ki))
            out.append('theorem refc%d : ∀ k < %d, R.refCandsOKr %d (k * %d) %d = true := by\n'
                       '  intro k hk\n'
                       '  exact match k, hk with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                       % (ri, Ki, ri, Mi, Mi, alts, Ki))
        alts = '\n'.join('  | %d, _ => ⟨%d, %d, by decide +kernel, refc%d⟩' % (ri, Mi, Ki, ri)
                         for ri, (Mi, Ki) in enumerate(rblk))
        out.append('theorem refs_ok : R.refines.all R.refOK = true := by\n'
                   '  refine RowData.refs_ok_of_blocks refh_ok fun ri hri => ?_\n'
                   '  have hl : R.refines.length = %d := by decide +kernel\n'
                   '  rw [hl] at hri\n'
                   '  exact match ri, hri with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                   % (len(refines), alts, len(refines)))
    out.append('theorem front_order : R.frontB front = true := by decide +kernel\n')
    out.append('theorem front_eq : R.toSetup.front R.fuel R.k0 R.E0 = front := by decide +kernel\n')
    rl, cl, g = [], [], 0
    done, last = 0, 'RowData.chunksUpTo_zero'     # `last` proves the checks of the first `done` chunks
    for u in units:
        if u[0] == 'group' and many:
            js = u[1]
            assert js[0] == done
            out.append('theorem block_%d : R.chunksB %d (front.drop %d) (counts.drop %d) (kcounts.drop %d) (ncounts.drop %d) = true '
                       ':= by decide +kernel\n' % (g, len(js), done, done, done, done))
            done += len(js)
            out.append('theorem upto_%d : R.ChunksUpTo front counts kcounts ncounts %d := %s.step %d block_%d\n'
                       % (done, done, last, len(js), g))
            last = 'upto_%d' % done
            g += 1
            continue
        if u[0] == 'group':
            js = u[1]
            out.append('theorem group_%d : (List.range\' %d %d).all (fun j => R.chunkFull (front.getD j (0, 0)) '
                       '(counts.getD j []) (kcounts.getD j []) && R.chunkInv (front.getD j (0, 0)) (ncounts.getD j [])) = true '
                       ':= by decide +kernel\n' % (g, js[0], len(js)))
            rl.append("List.range' %d %d" % (js[0], len(js)))
            cl.append('  · exact Bool.and_eq_true _ _ ▸ List.all_eq_true.1 group_%d j h' % g)
            g += 1
            continue
        j = u[1]
        M, NB = split[j][0], split[j][1]
        cj_ = '(front.getD %d (0, 0)) (counts.getD %d []) (kcounts.getD %d [])' % (j, j, j)
        out.append('theorem chunk_%d_base : (R.chunkBase %s (%d * %d) && R.chunkInv (front.getD %d (0, 0)) '
                   '(ncounts.getD %d [])) = true := by decide +kernel\n' % (j, cj_, NB, M, j, j))
        for b in range(NB):
            out.append('theorem chunk_%d_b%d : R.chunkKeys (front.getD %d (0, 0)) (kcounts.getD %d []) %d %d = true := '
                       'by decide +kernel\n' % (j, b, j, j, b * M, M))
        alts_ = '\n'.join('  | %d, _ => chunk_%d_b%d' % (b, j, b) for b in range(NB))
        out.append('theorem chunk_%d_keys : ∀ b < %d, R.chunkKeys (front.getD %d (0, 0)) (kcounts.getD %d []) (b * %d) %d = '
                   'true := by\n  intro b hb\n  exact match b, hb with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                   % (j, NB, j, j, M, M, alts_, NB))
        out.append('theorem chunk_%d : R.chunkFull %s = true ∧ R.chunkInv (front.getD %d (0, 0)) (ncounts.getD %d []) = '
                   'true := by\n  have h := chunk_%d_base\n  rw [Bool.and_eq_true] at h\n'
                   '  exact ⟨RowData.chunkFull_of_blocks _ _ _ %d %d h.1 chunk_%d_keys, h.2⟩\n'
                   % (j, cj_, j, j, j, M, NB, j))
        if many:
            assert j == done
            done += 1
            out.append('theorem upto_%d : R.ChunksUpTo front counts kcounts ncounts %d := %s.step_chunk chunk_%d\n'
                       % (done, done, last, j))
            last = 'upto_%d' % done
            continue
        rl.append("List.range' %d 1" % j)
        cl.append("  · obtain rfl : j = %d := by simp only [List.mem_range'_1] at h; omega\n    exact chunk_%d" % (j, j))
    if not many:
        ranges = rl[-1]
        for r_ in reversed(rl[:-1]):
            ranges = '%s ++ (%s)' % (r_, ranges)
        alts = ' | '.join('h' for _ in rl)
        cases = '\n'.join(cl)
    head = ('theorem chunks_ok : ∀ j < front.length, R.chunkFull (front.getD j (0, 0)) (counts.getD j []) (kcounts.getD j []) = true ∧\n'
            '    R.chunkInv (front.getD j (0, 0)) (ncounts.getD j []) = true := by\n'
            '  intro j hj\n'
            '  have hl : front.length = %d := by decide +kernel\n' % len(front))
    if many:
        assert done == len(front)
        out.append('theorem chunks_ok : R.ChunksUpTo front counts kcounts ncounts front.length := by\n'
                   '  have hl : front.length = %d := by decide +kernel\n  exact hl ▸ %s\n' % (len(front), last))
    elif len(rl) > 1:
        out.append(head + '  have hj\' : j ∈ %s := by simp only [List.mem_append, List.mem_range\'_1]; omega\n'
                   '  simp only [List.mem_append] at hj\'\n'
                   '  rcases hj\' with %s\n%s\n' % (ranges, alts, cases))
    else:
        # one unit: no case split (the case text without its bullet)
        out.append(head + '  have h : j ∈ %s := by simp only [List.mem_range\'_1]; omega\n%s\n'
                   % (ranges, cl[0].replace('  · ', '  ', 1).replace('\n    ', '\n  ')))
    out.append('theorem row_ok : R.RowOK front counts kcounts :=\n'
               '  RowData.rowOK_of_checks front counts kcounts static_ok base_ok tables_ok gram_ok ints_ok rtests_ok refs_ok\n'
               '    enum_ok front_order front_eq (by decide +kernel) (by decide +kernel) (fun j hj => (chunks_ok j hj).1)\n'
               '    (by decide +kernel)\n')
    def prod_proof(m, f, vals):
        """The proof of `∏ i ∈ Finset.range m, f i = _` in `aut_le`: one kernel check, or with many chunks one check for
        each level (`lev_i`), since a single one would hold the counts of all levels in memory."""
        if not many:
            return 'by decide +kernel'
        for i, v in enumerate(vals):
            out.append('theorem lev_%d : %s %d = %d := by decide +kernel\n' % (i, f, i, v))
        alts = '\n'.join('  | %d, _ => lev_%d' % (i, i) for i in range(len(vals)))
        out.append('theorem levs : ∀ i < %d, %s i = %s.getD i 1 := fun i hi =>\n  match i, hi with\n%s\n'
                   '  | n + %d, h => absurd h (by omega)\n' % (len(vals), f, lean_ilist(vals), alts, len(vals)))
        out.append('theorem lev_prod : (∏ i ∈ Finset.range %d, %s i) = %d :=\n'
                   '  (prod_range_of_levels %s levs).trans (by decide +kernel)\n'
                   % (len(vals), f, math.prod(vals), lean_ilist(vals)))
        return 'by\n    rw [show %s = %d by decide +kernel]\n    exact lev_prod' % (m, len(vals))
    inv_txt = ('theorem inv_ok : R.InvOK front ncounts :=\n'
               '  RowData.invOK_of_checks row_ok tables_ok ncounts invs_ok (by decide +kernel)\n'
               '    (fun j hj => (chunks_ok j hj).2) (by decide +kernel)\n')
    if blk:
        assert not colour
        out.append(inv_txt)
        out.append('theorem blk_head : BK.headB R = true := by decide +kernel\n')
        out.append('theorem blk_leaves : (BK.leaves R (R.n - BK.j) BK.j []).length = %d := by decide +kernel\n'
                   % bleaves)
        prf = prod_proof('BK.j', 'R.Nlev counts kcounts', Nlev[:jB])
        out.append('theorem aut_le : Nat.card (autGroup R.G) ≤ %d := by\n'
                   '  have hN : (∏ i ∈ Finset.range BK.j, R.Nlev counts kcounts i) = %d := %s\n'
                   '  have h := BlkData.card_aut_le_block row_ok inv_ok blk_head\n'
                   '  rw [hN, blk_leaves] at h\n'
                   '  exact h.trans_eq (by decide +kernel)\n' % (N, Npre, prf))
    elif not colour:
        prf = prod_proof('R.n', 'R.Nlev counts kcounts', Nlev)
        out.append('theorem aut_le : Nat.card (autGroup R.G) ≤ %d := by\n'
                   '  have hN : (∏ i ∈ Finset.range R.n, R.Nlev counts kcounts i) = %d := %s\n'
                   '  exact hN ▸ RowData.card_aut_le_rowOK row_ok\n' % (N, N, prf))
        out.append(inv_txt)
    else:
        # the colour checks (Colour.lean): the lists and the tree, the orthogonality in blocks of roots, the
        # separation of the colours, the profile facts (one declaration each), the colour levels
        out.append(inv_txt)
        out.append('theorem col_head : CD.headB R = true := by decide +kernel\n')
        out.append('theorem col_tree : CD.treeB R = true := by decide +kernel\n')
        for b in range(orthK):
            out.append('theorem col_orth_%d : CD.orthB R %d %d = true := by decide +kernel\n' % (b, b * orthM, orthM))
        alts = '\n'.join('  | %d, _ => col_orth_%d' % (b, b) for b in range(orthK))
        out.append('theorem col_orth : ∀ k < %d, CD.orthB R (k * %d) %d = true := by\n'
                   '  intro k hk\n  exact match k, hk with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                   % (orthK, orthM, orthM, alts, orthK))
        out.append('theorem col_sep : CD.sepB R = true := by decide +kernel\n')
        if cfacts:
            for fi in range(len(cfacts)):
                out.append('theorem col_fact_%d : CD.factB R (CD.facts.getD %d (0, 0, 0, 0, 0)) = true := '
                           'by decide +kernel\n' % (fi, fi))
            alts = '\n'.join('  | %d, _ => col_fact_%d' % (fi, fi) for fi in range(len(cfacts)))
            out.append('theorem col_facts : CD.facts.all (CD.factB R) = true := by\n'
                       '  refine ColData.all_of_getD _ (0, 0, 0, 0, 0) _ fun k hk => ?_\n'
                       '  have hl : CD.facts.length = %d := by decide +kernel\n'
                       '  rw [hl] at hk\n'
                       '  exact match k, hk with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                       % (len(cfacts), alts, len(cfacts)))
        else:
            out.append('theorem col_facts : CD.facts.all (CD.factB R) = true := by decide +kernel\n')
        out.append('theorem col_lev : CD.levels.all (CD.levOK R) = true := by decide +kernel\n')
        out.append('theorem col_ok : CD.Facts R :=\n'
                   '  ColData.facts_of_checks col_head col_tree %d %d (by decide +kernel) col_orth col_sep col_facts col_lev\n'
                   % (orthM, orthK))
        prf = prod_proof('R.n', 'CD.NlevC R counts kcounts', Nlev)
        out.append('theorem aut_le : Nat.card (autGroup R.G) ≤ %d := by\n'
                   '  have hN : (∏ i ∈ Finset.range R.n, CD.NlevC R counts kcounts i) = %d := %s\n'
                   '  exact hN ▸ ColData.card_aut_le_colour row_ok inv_ok col_ok\n' % (N, N, prf))
    for li, (M, blocks) in enumerate(hists):
        q = invs[li][0]
        for kb in range(len(blocks)):
            out.append('theorem hist%d_%d : R.histOKr %d %d %d (hist%d.getD %d []) = true := by decide +kernel\n'
                       % (li, kb, li, kb * M, M, li, kb))
        alts = '\n'.join('  | %d, _ => hist%d_%d' % (kb, li, kb) for kb in range(len(blocks)))
        out.append('theorem hists%d : ∀ k < hist%d.length, R.histOKr %d (k * %d) %d (hist%d.getD k []) = true := by\n'
                   '  intro k hk\n'
                   '  have hl : hist%d.length = %d := by decide +kernel\n'
                   '  rw [hl] at hk\n'
                   '  exact match k, hk with\n%s\n  | n + %d, h => absurd h (by omega)\n'
                   % (li, li, li, M, M, li, li, len(blocks), alts, len(blocks)))
        out.append('/-- The number of vectors of norm %d with profile `p`. -/\n'
                   'theorem prof%d (p : List ℕ) : profCount R.G (%d : ℕ) (R.invKeys %d) p =\n'
                   '    (hist%d.map fun H => (H.lookup p).getD 0).sum :=\n'
                   '  RowData.profCount_blocks row_ok inv_ok %d (by decide +kernel) %d hist%d (by decide +kernel) hists%d p\n'
                   % (q, li, q, li, li, li, M, li, li))
    out.append('\nend KovalSRG69.Catalogue.Rows.%s\n' % name)
    os.makedirs(outdir, exist_ok=True)
    open(os.path.join(outdir, name + '.lean'), 'w').write('\n'.join(out))
    print('row', k, 'k0', k0, 'chunks', len(front), 'groups', len(groups),
          'split', {j: (sp[0], sp[1]) for j, sp in split.items()}, 'max chunk nodes', max(sizes),
          'max group MB (estimated)', max(gest) // 1024,
          'stored key counts', sum(st_[2] for st_ in stats),
          'records', len(allrecs), 'refined', [r_[0] for r_ in refines],
          'candidates', [len(r_[1]) for r_ in refines], 'N ok', N == cert['aut'])
    if blk:
        print('block: from level', jB, 'prefix bound', Npre, 'leaves', bleaves, 'tests per level', [len(T_) for T_ in bints],
              'candidates per level', [len(fixc[k_]) for k_ in range(jB, n)])
    if colour:
        print('colour: roots', len(roots), 'components', len(tops), 'sizes', csize, 'colours', ccol,
              'levels', [(i_, cl_, len(idx_)) for i_, cl_, idx_ in clevels], 'facts', cfacts,
              'orth blocks', (orthM, orthK), 'max block products', max(sum(ocost[a:a + orthM])
                                                                    for a in range(0, len(roots), orthM)))


if __name__ == '__main__':
    main()
