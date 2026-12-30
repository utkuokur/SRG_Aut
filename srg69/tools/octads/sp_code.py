"""Sphere-Packing's concrete Golay code (systematic (I | X) from the biplane 2-(11,5,2)) and an explicit
isomorphism from the quadratic-residue code of octads.py onto it."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import octads as O
pc = O.pc
SQ = {1, 3, 4, 5, 9}
def X(i, j):
    if i == 0:
        return 0 if j == 0 else 1
    if j == 0:
        return 1
    return 1 ^ (1 if ((j - 1) - (i - 1)) % 11 in SQ else 0)
def sp_octads():
    rows = [(1 << i) | sum(X(i, j) << (12 + j) for j in range(12)) for i in range(12)]
    code = {0}
    for r in rows:
        code |= {c ^ r for c in code}
    assert len(code) == 4096
    octs = sorted(c for c in code if pc(c) == 8)
    assert len(octs) == 759 and min(pc(c) for c in code if c) == 8
    return rows, octs
def isomorphism(src, dst):
    """Permutation phi of 0..23 with phi(src octads) = dst octads (backtracking on points)."""
    D = set(dst)
    by5 = {}
    for o in dst:
        pts = [i for i in range(24) if o >> i & 1]
        for c in itertools.combinations(pts, 5):
            by5[c] = o
    phi = [-1] * 24
    def ok():
        for o in src:
            pts = [i for i in range(24) if o >> i & 1]
            im = [phi[i] for i in pts if phi[i] >= 0]
            if len(im) >= 5:
                t = by5.get(tuple(sorted(im[:5])))
                if t is None or any(not (t >> j & 1) for j in im):
                    return False
        return True
    def bt(k, used):
        if k == 24:
            return True
        for v in range(24):
            if not used >> v & 1:
                phi[k] = v
                if ok() and bt(k + 1, used | 1 << v):
                    return True
                phi[k] = -1
        return False
    assert bt(0, 0)
    assert {O.img(phi, o) for o in src} == D
    return phi
if __name__ == '__main__':
    rows, sp = sp_octads()
    qr = O.golay_octads()
    phi = isomorphism(qr, sp)
    print('phi (QR coordinate -> Sphere-Packing coordinate):', phi)
    O.save('sp_phi.pkl', dict(phi=phi, rows=rows))
