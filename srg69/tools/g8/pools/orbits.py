"""The survivors of the solver stage in orbits of lattice automorphisms (Kovaľ, Section 8, Table "six").

usage: SAGEPY -I tools/g8/pools/orbits.py HOSTSDIR ROWSDIR OUTDIR ROW [ROW ...]
  SAGEPY    the Python of the sage environment (cypari2): ~/.local/micromamba/envs/sage/bin/python
  HOSTSDIR  runs/data/hosts (rowNNN.json of hosts.py, pools/rowNNN_cC_zJ.txt)
  ROWSDIR   lean/KovalSRG69/Catalogue/Rows (RowNNN.lean: the chunk starts, for the order of the survivors)
  OUTDIR    runs/data/pools/orbits: writes rowNNN.json

A survivor is a pair (c, z) of `HostsData.survivors` (the order of `survL` in HostsNNN.lean): the representative
root t = order[c] of a root component and a surviving candidate z.  For an automorphism M of the row lattice
(M^T G M = G) with M t = +-t' and M z = +-z' the host (t, z) goes to the host (t', z') (HalfHost along M, and -v).
The generators: PARI's qfauto of the family [G, (G t)(G t)^T] (the stabiliser of +-t) for the root t of the
first survivor, and for every other component c with survivors one isometry (qfisom) moving +-t_c to +-t.  A
breadth-first search over the survivors from the first one gives a Schreier tree: for every survivor s other than
the root, a generator `via` with M_via (t_s, z_s) = (+-t_parent, +-z_parent) and level(parent) < level(s).  Every
survivor must be reached (else the row has several orbits: the output lists the roots, one tree per root).

Output rowNNN.json: survivors [[c, z]], roots [s], gens [M (rows)], via, parent, level, and for each root its pool
file (rowNNN_cC_zJ.txt: J is the index of z among the candidates of hosts.py).
"""
import sys, os, json, re, bisect
from collections import deque

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)

F, OFF = 32, 128  # the packing of the records (tools/g8/emit_row.py)


def read_front(rowfile):
    s = open(rowfile).read()
    h = 'def front : List (ℕ × ℕ) := ['
    i = s.index(h) + len(h)
    j = s.index(']', i)
    xs = [int(a) for a, b in re.findall(r'\((\d+), (\d+)\)', s[i:j])]
    k0 = int(re.search(r'\bk0 := (\d+)', s).group(1))
    assert xs == sorted(xs)
    return xs, k0


def packv(x):
    return sum((int(t) + OFF) << (F * a) for a, t in enumerate(x))


def chunk_of(xs, k0, x):
    P = packv(x)
    j = bisect.bisect_right(xs, P) - 1
    assert j >= 0 and xs[j] <= P < xs[j] + (1 << (F * k0)), 'record outside the chunks'
    return j


def rec_of(x):
    for t in reversed(x):
        if t != 0:
            return tuple(x) if t > 0 else tuple(-u for u in x)
    raise ValueError('zero vector')


def mat_mul_vec(M, x):
    return tuple(sum(a * b for a, b in zip(row, x)) for row in M)


def to_py(m):
    """A PARI matrix as a list of rows of Python ints."""
    r, c = int(pari.matsize(m)[0]), int(pari.matsize(m)[1])
    return [[int(m[i, j]) for j in range(c)] for i in range(r)]


def gp_mat(M):
    return pari.matrix(len(M), len(M[0]), [x for row in M for x in row])


def survivors_of(d, xs, k0):
    """The survivors in the order of `HostsData.survivors` (tools/g8/hosts/emit_hosts.py)."""
    perm = sorted(range(len(d['cands'])), key=lambda i: (chunk_of(xs, k0, d['cands'][i]), i))
    out = []
    for c, h in enumerate(d['hosts']):
        if not d['cands'] or h['unit'] is not None or h['hostrank'] is not None:
            continue
        for i in perm:
            if h['cands'][i]['kind'] == 'survive':
                out.append((c, tuple(d['cands'][i]), i))
    return out


def run(k, hostsdir, rowsdir, outdir):
    d = json.load(open(os.path.join(hostsdir, 'row%03d.json' % k)))
    pool_any = [f for f in os.listdir(os.path.join(hostsdir, 'pools')) if f.startswith('row%03d_' % k)][0]
    words = open(os.path.join(hostsdir, 'pools', pool_any)).read().split()
    G = [[int(words[2 + 25 * i + j]) for j in range(25)] for i in range(25)]
    xs, k0 = read_front(os.path.join(rowsdir, 'Row%03d.lean' % k))
    order = [tuple(r) for r in d['refl']['order']]
    S = survivors_of(d, xs, k0)
    index = {(c, z): s for s, (c, z, _) in enumerate(S)}
    Gm = gp_mat(G)
    gens = []

    def gram_ok(M):
        Mg = gp_mat(M)
        return Mg.mattranspose() * Gm * Mg == Gm

    def F_of(t):
        Gt = [sum(G[i][j] * t[j] for j in range(25)) for i in range(25)]
        return gp_mat([[a * b for b in Gt] for a in Gt])

    c0, z0, _ = S[0]
    t0 = order[c0]
    o, gs = pari.qfauto([Gm, F_of(t0)])
    for g in gs:
        M = to_py(g)
        assert gram_ok(M)
        assert mat_mul_vec(M, t0) in (t0, tuple(-a for a in t0))
        gens.append(M)
    nstab = len(gens)
    # one isometry per other component with survivors: M t_c = +-t0
    cross = {}
    for c in sorted(set(c for c, _, _ in S)):
        if c == c0:
            continue
        S_ = pari.qfisom([Gm, F_of(order[c])], [Gm, F_of(t0)])
        assert S_ != 0, 'no isometry between the components %d and %d' % (c, c0)
        M = to_py(S_)
        if not gram_ok(M):
            M = to_py(pari.matsolve(gp_mat(M), pari.matid(25)))  # the convention of qfisom: try the inverse
        assert gram_ok(M)
        tc = mat_mul_vec(M, order[c])
        assert tc in (t0, tuple(-a for a in t0)), 'qfisom does not move t_c to +-t0'
        cross[c] = len(gens)
        gens.append(M)
    # inverses of the stabiliser generators, for the search
    inv = [to_py(pari.matsolve(gp_mat(M), pari.matid(25))) for M in gens[:nstab]]
    for M in inv:
        assert gram_ok(M)
    n = len(S)
    level = [None] * n
    via = [0] * n
    parent = [0] * n
    roots = []

    def norm_z(z):
        return rec_of(z)

    for s0 in range(n):
        if level[s0] is not None:
            continue
        c, z, _ = S[s0]
        if c != c0:
            continue
        roots.append(s0)
        level[s0] = 0
        q = deque([s0])
        while q:
            s1 = q.popleft()
            c1, z1, _ = S[s1]
            for a in range(nstab):
                # s = inv[a] s1, so gens[a] s = s1
                z2 = norm_z(mat_mul_vec(inv[a], z1))
                s2 = index.get((c0, z2))
                assert s2 is not None, 'the image of a survivor is not a survivor'
                if level[s2] is None:
                    level[s2] = level[s1] + 1
                    via[s2] = a
                    parent[s2] = s1
                    q.append(s2)
    # the other components: one step to the component c0
    for s in range(n):
        c, z, _ = S[s]
        if c == c0:
            continue
        M = gens[cross[c]]
        z2 = norm_z(mat_mul_vec(M, z))
        s2 = index[(c0, z2)]
        assert level[s2] is not None
        level[s] = level[s2] + 1
        via[s] = cross[c]
        parent[s] = s2
    assert all(l is not None for l in level)
    # check the tree
    for s in range(n):
        if level[s] == 0:
            continue
        c, z, _ = S[s]
        cp, zp, _ = S[parent[s]]
        M = gens[via[s]]
        assert mat_mul_vec(M, order[c]) in (order[cp], tuple(-a for a in order[cp]))
        assert mat_mul_vec(M, z) in (zp, tuple(-a for a in zp))
        assert level[parent[s]] < level[s]
    used = sorted(set(via[s] for s in range(n) if level[s] > 0))
    out = dict(row=k, autorder=int(o), survivors=[[c, list(z)] for c, z, _ in S], roots=roots,
               pools=['row%03d_c%d_z%d.txt' % (k, S[r][0], S[r][2]) for r in roots],
               gens=gens, via=via, parent=parent, level=level, used=used)
    with open(os.path.join(outdir, 'row%03d.json' % k), 'w') as f:
        json.dump(out, f)
    print('row %d: |Aut| %s, %d survivors, %d roots %s, %d generators (%d used), depth %d, pools %s' % (
        k, o, n, len(roots), roots, len(gens), len(used), max(level), out['pools']), flush=True)


def main():
    hostsdir, rowsdir, outdir = sys.argv[1:4]
    os.makedirs(outdir, exist_ok=True)
    for a in sys.argv[4:]:
        run(int(a), hostsdir, rowsdir, outdir)


if __name__ == '__main__':
    main()
