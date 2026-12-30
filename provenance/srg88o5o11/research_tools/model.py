#!/usr/bin/env python3
"""The stratum formula F(p, f): an srg(88,27,6,9) invariant under sigma of prime order p with f fixed vertices.

Vertices: fixed F_0 .. F_{f-1}, then moving (i, a), i < m = (88 - f)/p, a in Z_p, with sigma (i, a) = (i, a+1).
A sigma-invariant graph is one Boolean per sigma-orbit of vertex pairs ("edge orbit"), numbered from 1 in this
order (the order is part of the specification; the Lean generator must reproduce it):

  ff(s, t)     s < t            F_s ~ F_t
  fm(s, i)                      F_s ~ (i, a) for all a
  then, for i = 0 .. m-1 ("row i"):
  mm(i, i, d)  1 <= d <= (p-1)/2      (i, a) ~ (i, a +- d)
  mm(i, j, d)  j > i, d in Z_p        (i, a) ~ (j, a + d)

Constraints, one per orbit representative (the others are their sigma-images):
  degree    for u in {F_s} + {(i, 0)}:         sum_v x[u, v] = 27
  pairs     for every edge orbit {u, v}:       sum_w x[u, w] x[v, w] + 3 x[u, v] = 9      (lambda = 6, mu = 9)
A product x_a x_b of two different edge orbits is a fresh variable z with z <-> x_a & x_b (three clauses),
allocated on first use in constraint order; x_a x_a is x_a itself.

Symmetry breaking (optional, sound): the normaliser of <sigma> acts on the edge orbits; for each generator g in
  - transpositions of adjacent fixed vertices, transpositions of adjacent moving orbits,
  - rotations (i, a) -> (i, a + r) of one orbit, r = 1 .. p-1,
  - multipliers (i, a) -> (i, c a) of all orbits, c = 2 .. p-1,
the lex-leader constraint x <=lex x o g over the edge-orbit variables in numbering order (false < true).  Every
sigma-invariant graph has an image under the normaliser satisfying all of them (its lex-least image).

Orbit matrix (--om): the block sums are fixed to a labelled orbit matrix of orbit_matrices.py, and only the swaps
preserving the labelled matrix are broken.

First-row cubes (f = 0): the variables of row 0, mm(0, 0, .) and mm(0, j, .), are a prefix of the numbering, closed
under every generator except the swap of the orbits 0 and 1.  The rows of F that involve only them (degree of
(0, 0), the pairs inside orbit 0, the block sums of row 0) and the lex-leader rows cut at the prefix form the
row formula R; every model of F restricts to a model of R.  `cubes` lists the models of R on the prefix (one cube
each) by a direct search and writes the cover formula R + (one clause per cube, its negation), which must be
unsatisfiable: then every model of F extends one of the cubes.

  model.py info P F                 sizes
  model.py opb P F OUT [--nosym]    OPB file for RoundingSat / VeriPB / CakePB
  model.py cpsat P F [--time S] [--workers N] [--nosym]     solve with CP-SAT (exploration only, no certificate)
  ... --om FILE.json --index N      the same restricted to the N-th orbit matrix of orbit_matrices.py
  model.py cubes P F DIR --om FILE.json --index N [--row R]
                                    DIR/base.opb (F with the orbit matrix, row R moved first), DIR/cubes.txt (one
                                    line of prefix bits per cube), DIR/cover.opb, DIR/spec.json
  model.py cube-opb DIR I OUT       the formula of cube I: base.opb + one unit row per prefix variable
  model.py children DIR I OUTDIR    second level: cube I split by the connection sets of the orbits 1 .. m-1
  model.py sub P F OUT --om FILE.json --index N --rows A,B,C [--diagsum N]
                                    the sub-formula on the variables of the orbits A, B, C (moved to the front)
Gates (the formula must be satisfiable where a graph with such an automorphism exists, and every model must
decode to a graph with the parameters):  --srg 10,3,0,1 (Petersen: p = 5, f = 0; p = 3, f = 1),
--srg 16,5,0,2 (Clebsch: p = 5, f = 1), --srg 9,4,1,2 (p = 3, f = 0), --srg 15,6,1,3 (p = 5, f = 0; p = 3, f = 0).
"""
import sys, os, json, itertools, argparse

V, K, LAM, MU = 88, 27, 6, 9

class Stratum:
    def __init__(self, p, f):
        assert (V - f) % p == 0 and p % 2 == 1
        self.p, self.f, self.m = p, f, (V - f) // p
        self.verts = [("F", s) for s in range(f)] + [("M", i, a) for i in range(self.m) for a in range(p)]
        self.reps = [("F", s) for s in range(f)] + [("M", i, 0) for i in range(self.m)]
        self.index, self.names = {}, [None]
        def new(key):
            self.index[key] = len(self.names); self.names.append(key)
        for s in range(f):
            for t in range(s + 1, f): new(("ff", s, t))
        for s in range(f):
            for i in range(self.m): new(("fm", s, i))
        for i in range(self.m):
            for d in range(1, (p + 1) // 2): new(("mm", i, i, d))
            for j in range(i + 1, self.m):
                for d in range(p): new(("mm", i, j, d))
        self.nx = len(self.names) - 1

    def nprefix(self, k=1):
        """number of variables of the rows 0 .. k-1 (no fixed vertices)"""
        assert self.f == 0
        return sum((self.p - 1) // 2 + (self.m - 1 - i) * self.p for i in range(k))

    def key(self, u, v):
        """the edge orbit of the pair {u, v}, u != v"""
        p = self.p
        if u[0] == "F" and v[0] == "F": return ("ff", min(u[1], v[1]), max(u[1], v[1]))
        if u[0] == "F": return ("fm", u[1], v[1])
        if v[0] == "F": return ("fm", v[1], u[1])
        (_, i, a), (_, j, b) = u, v
        if i == j:
            d = (b - a) % p
            return ("mm", i, i, min(d, p - d))
        if i > j: i, a, j, b = j, b, i, a
        return ("mm", i, j, (b - a) % p)

    def x(self, u, v): return self.index[self.key(u, v)]

    def pair_reps(self):
        """one representative pair (u, v) per edge orbit, in numbering order"""
        out = []
        for k in self.names[1:]:
            if k[0] == "ff": out.append((("F", k[1]), ("F", k[2])))
            elif k[0] == "fm": out.append((("F", k[1]), ("M", k[2], 0)))
            else: out.append((("M", k[1], 0), ("M", k[2], k[3])))
        return out

    # ---- symmetry generators as vertex maps
    def generators(self):
        p, f, m = self.p, self.f, self.m
        gens = []
        for s in range(f - 1):
            gens.append((f"swapF{s}", lambda u, s=s: ("F", {s: s + 1, s + 1: s}.get(u[1], u[1])) if u[0] == "F" else u))
        for i in range(m - 1):
            gens.append((f"swapM{i}", lambda u, i=i: ("M", {i: i + 1, i + 1: i}.get(u[1], u[1]), u[2]) if u[0] == "M" else u))
        for i in range(m):
            for r in range(1, p):
                gens.append((f"rot{i}_{r}", lambda u, i=i, r=r: ("M", i, (u[2] + r) % p) if u[0] == "M" and u[1] == i else u))
        for c in range(2, p):
            gens.append((f"mul{c}", lambda u, c=c: ("M", u[1], (c * u[2]) % p) if u[0] == "M" else u))
        return gens

    def var_perm(self, g):
        """perm[k] = the edge orbit that g maps orbit k onto (1-based, perm[0] unused)"""
        perm = [0] * (self.nx + 1)
        for k, (u, v) in zip(range(1, self.nx + 1), self.pair_reps()):
            perm[k] = self.x(g(u), g(v))
        assert sorted(perm[1:]) == list(range(1, self.nx + 1))
        return perm

    def perms(self, om=None):
        """the variable permutations of the generators (with an orbit matrix: only the swaps preserving it)"""
        return [(name, self.var_perm(g)) for name, g in self.generators()
                if om is None or not name.startswith("swap") or om_invariant(self, om, g)]

def om_rows(st, Q, row0_only=False):
    """the rows fixing the orbit matrix Q (orbits_matrices.py; fixed orbits first): block sums of the edge orbits"""
    f, m, p = st.f, st.m, st.p; rows = []
    for s in range(f):
        for t in range(s + 1, f): rows.append(([(1, st.index[("ff", s, t)])], "=", Q[s][t]))
        for i in range(m): rows.append(([(1, st.index[("fm", s, i)])], "=", Q[f + i][s]))
    for i in range(1 if row0_only else m):
        rows.append(([(2, st.index[("mm", i, i, d)]) for d in range(1, (p + 1) // 2)], "=", Q[f + i][f + i]))
        for j in range(i + 1, m):
            rows.append(([(1, st.index[("mm", i, j, d)]) for d in range(p)], "=", Q[f + i][f + j]))
    return rows

def om_invariant(st, Q, g):
    """does the vertex map g (a swap of two orbits) preserve the labelled orbit matrix?"""
    f = st.f
    orb = lambda u: u[1] if u[0] == "F" else f + u[1]
    img = [orb(g(u)) for u in st.reps]                 # reps are in orbit order
    return all(Q[img[a]][img[b]] == Q[a][b] for a in range(len(img)) for b in range(len(img)))

class Formula:
    """rows [(terms, op, rhs)], terms [(coef, lit)], op in '=', '>='; literals are signed variable numbers and
    clauses are '>= 1' rows"""
    def __init__(self, st):
        self.st, self.nv, self.cons, self.prod = st, st.nx, [], {}

    def product(self, a, b):
        if a == b: return a
        k = (min(a, b), max(a, b))
        if k not in self.prod:
            self.nv += 1; z = self.nv; self.prod[k] = z
            self.cons.append(([(1, -z), (1, a)], ">=", 1)); self.cons.append(([(1, -z), (1, b)], ">=", 1))
            self.cons.append(([(1, z), (1, -a), (1, -b)], ">=", 1))
        return self.prod[k]

    def degree(self, u):
        st = self.st; deg = {}                          # (i, 0) meets the orbit mm(i, i, d) twice: coefficient 2
        for v in st.verts:
            if v != u: deg[st.x(u, v)] = deg.get(st.x(u, v), 0) + 1
        self.cons.append(([(c, l) for l, c in sorted(deg.items())], "=", K))

    def pair(self, u, v):
        st = self.st; terms = {}
        for w in st.verts:
            if w == u or w == v: continue
            z = self.product(st.x(u, w), st.x(v, w))
            terms[z] = terms.get(z, 0) + 1
        xuv = st.x(u, v)
        if MU >= LAM:                                   # sum z + (mu - lambda) x = mu
            if MU > LAM: terms[xuv] = terms.get(xuv, 0) + (MU - LAM)
            self.cons.append(([(c, l) for l, c in sorted(terms.items())], "=", MU))
        else:                                           # sum z + (lambda - mu) ~x = lambda   (gates only)
            assert xuv not in terms
            self.cons.append(([(c, l) for l, c in sorted(terms.items())] + [(LAM - MU, -xuv)], "=", LAM))

    def lex(self, perm, limit=None):
        """x <=lex y with y_k = x_perm[k], over the variables 1 .. limit; e = "equal so far" chain, started true"""
        limit = limit or self.st.nx
        ks = [k for k in range(1, limit + 1) if perm[k] != k]
        e = None
        for n, k in enumerate(ks):
            a, b = k, perm[k]
            pre = [] if e is None else [(1, -e)]
            self.cons.append((pre + [(1, -a), (1, b)], ">=", 1))                 # equal so far -> x_k <= y_k
            if n + 1 < len(ks):
                self.nv += 1; e2 = self.nv
                self.cons.append((pre + [(1, -a), (1, e2)], ">=", 1))            # equal so far & x_k = y_k = 1 -> e2
                self.cons.append((pre + [(1, b), (1, e2)], ">=", 1))             # equal so far & x_k = y_k = 0 -> e2
                e = e2

def diag_rows(st, n):
    """the trace rows: every d = 1 .. (p-1)/2 lies in the connection set of exactly n orbits.  Not a row of F:
    it follows from the character of sigma^d on the eigenspaces (a_1(sigma^d) = n p, tools/srg88/strata.py:
    n = 3 for p = 11 without fixed vertices) and needs its own Lean proof before it may enter a certificate."""
    return [([(1, st.index[("mm", i, i, d)]) for i in range(st.m)], "=", n) for d in range(1, (st.p + 1) // 2)]

def build(st, sym=True, om=None, diagsum=None):
    """the stratum formula -> (nvars, rows, info).  With an orbit matrix `om` the block sums are fixed and only
    the symmetries preserving the labelled matrix are broken; `diagsum` adds the trace rows."""
    F = Formula(st)
    for u in st.reps: F.degree(u)
    for (u, v) in st.pair_reps(): F.pair(u, v)
    if om is not None: F.cons.extend(om_rows(st, om))
    if diagsum is not None: F.cons.extend(diag_rows(st, diagsum))
    nsym = 0
    if sym:
        for name, perm in st.perms(om):
            F.lex(perm); nsym += 1
    return F.nv, F.cons, dict(edge_orbits=st.nx, products=len(F.prod), lex_generators=nsym)

# ---- first-row cubes (no fixed vertices)

def prefix_perms(st, om, k=1):
    """the generators acting on the prefix of the rows 0 .. k-1 (all but the swap of the orbits k-1 and k)"""
    n0 = st.nprefix(k)
    return [(name, perm) for name, perm in st.perms(om) if all(perm[v] <= n0 for v in range(1, n0 + 1))]

def build_sub(st, om, k, diagsum=None):
    """the sub-formula R_k: the rows of F on the variables of the rows 0 .. k-1 (degrees and pairs of the orbits
    below k, their block sums), the lex-leader rows cut at that prefix and, with `diagsum`, the trace rows as
    upper bounds.  Every model of F restricts to a model of R_k."""
    F = Formula(st); n0 = st.nprefix(k); h = (st.p - 1) // 2
    for i in range(k): F.degree(("M", i, 0))
    for i in range(k):
        for d in range(1, h + 1): F.pair(("M", i, 0), ("M", i, d))
        for j in range(i + 1, k):
            for d in range(st.p): F.pair(("M", i, 0), ("M", j, d))
    F.cons.extend(r for r in om_rows(st, om) if all(l <= n0 for _, l in r[0]))
    if diagsum is not None and k > diagsum:
        for d in range(1, h + 1):
            F.cons.append(([(1, -st.index[("mm", i, i, d)]) for i in range(k)], ">=", k - diagsum))
    for name, perm in prefix_perms(st, om, k): F.lex(perm, n0)
    return F

def build_row(st, om):
    """the row formula R: the rows of F on the row-0 variables, lex-leader rows cut at the prefix"""
    F = Formula(st); n0 = st.nprefix(); h = (st.p - 1) // 2
    F.degree(("M", 0, 0))
    for d in range(1, h + 1): F.pair(("M", 0, 0), ("M", 0, d))
    F.cons.extend(om_rows(st, om, row0_only=True))
    for name, perm in prefix_perms(st, om): F.lex(perm, n0)
    return F

def first_rows(st, om):
    """the models of R on the prefix, as bit tuples (x_1 .. x_n0): S_0 (pairs +-d), then the blocks D_0j, j >= 1.
    Direct search: every block least among its rotations, blocks of interchangeable orbits sorted, the difference
    equations of orbit 0 as a running bound; every lex-leader row of R is then evaluated on the result."""
    p, m = st.p, st.m; h = (p - 1) // 2; n0 = st.nprefix()
    assert MU >= LAM
    perms = prefix_perms(st, om); names = {name for name, _ in perms}
    def lexok(x, perm):                                # x is 1-based
        for k in range(1, n0 + 1):
            a, b = x[k], x[perm[k]]
            if a != b: return a < b
        return True
    def diff(D):                                       # D a bit tuple over Z_p -> #{(a, b): a - b = g}, g = 1 .. h
        el = [d for d in range(p) if D[d]]
        return tuple(sum(1 for a in el for b in el if (a - b) % p == g) for g in range(1, h + 1))
    blocks = {}
    for q in {om[0][j] for j in range(1, m)}:
        cand = []
        for el in itertools.combinations(range(p), q):
            D = tuple(1 if d in el else 0 for d in range(p))
            if all(D <= tuple(D[(d + r) % p] for d in range(p)) for r in range(1, p)): cand.append((D, diff(D)))
        blocks[q] = cand
    out = []
    for pairs in itertools.combinations(range(1, h + 1), om[0][0] // 2):
        S = tuple(1 if d in pairs else 0 for d in range(1, h + 1))
        full = tuple(1 if min(d, p - d) in pairs else 0 for d in range(p))
        target = tuple(MU - (MU - LAM) * S[g - 1] - c for g, c in zip(range(1, h + 1), diff(full)))
        if min(target) < 0: continue
        def rec(j, acc, chosen):
            if j == m:
                if acc != target: return
                x = (0,) + S + tuple(b for D in chosen for b in D)
                if all(lexok(x, perm) for _, perm in perms): out.append(x[1:])
                return
            for D, dv in blocks[om[0][j]]:
                if j >= 2 and f"swapM{j - 1}" in names and chosen[-1] > D: continue
                acc2 = tuple(a + b for a, b in zip(acc, dv))
                if any(a > b for a, b in zip(acc2, target)): continue
                rec(j + 1, acc2, chosen + [D])
        rec(1, tuple([0] * h), [])
    return out

def opb_text(nv, cons):
    def lit(l): return f"x{l}" if l > 0 else f"~x{-l}"
    lines = [f"* #variable= {nv} #constraint= {len(cons)} #equal= {sum(op == '=' for _, op, _ in cons)} intsize= 64"]
    for terms, op, rhs in cons:
        lines.append(" ".join(f"+{c} {lit(l)}" for c, l in terms) + f" {op} {rhs} ;")
    return "\n".join(lines) + "\n"

def write_cubes(st, om, row, outdir, diagsum=None):
    """relabel the orbits so that `row` is first, write base.opb, cubes.txt, cover.opb, spec.json"""
    order = [row] + [i for i in range(st.m) if i != row]
    Q = [[om[a][b] for b in order] for a in order]
    os.makedirs(outdir, exist_ok=True)
    nv, cons, info = build(st, True, Q, diagsum)
    open(os.path.join(outdir, "base.opb"), "w").write(opb_text(nv, cons))
    cubes = first_rows(st, Q); n0 = st.nprefix()
    open(os.path.join(outdir, "cubes.txt"), "w").write("".join("".join(map(str, c)) + "\n" for c in cubes))
    R = build_row(st, Q)
    neg = [([(1, -(k + 1)) if b else (1, k + 1) for k, b in enumerate(c)], ">=", 1) for c in cubes]
    open(os.path.join(outdir, "cover.opb"), "w").write(opb_text(R.nv, R.cons + neg))
    spec = dict(p=st.p, f=st.f, row=row, orbit_order=order, matrix=Q, diagsum=diagsum, prefix=n0, variables=nv, constraints=len(cons),
                equal=sum(op == "=" for _, op, _ in cons), cubes=len(cubes), **info)
    json.dump(spec, open(os.path.join(outdir, "spec.json"), "w"), indent=1)
    return spec

def cube_opb(outdir, i, out):
    """base.opb with the unit rows of cube i appended and the header's constraint count raised"""
    spec = json.load(open(os.path.join(outdir, "spec.json")))
    with open(os.path.join(outdir, "cubes.txt")) as f:
        bits = next(itertools.islice(f, i, None)).strip()
    assert len(bits) == spec["prefix"]
    with open(os.path.join(outdir, "base.opb")) as f:
        f.readline(); body = f.read()
    head = f"* #variable= {spec['variables']} #constraint= {spec['constraints'] + len(bits)} #equal= {spec['equal']} intsize= 64\n"
    units = "".join(f"+1 x{k + 1} >= 1 ;\n" if b == "1" else f"+1 ~x{k + 1} >= 1 ;\n" for k, b in enumerate(bits))
    open(out, "w").write(head + body + units)

def write_children(dirname, i, outdir):
    """children of cube i by the connection sets of the other orbits: every assignment of the variables
    mm(j, j, .), j >= 1, with the block sums of the orbit matrix and the trace rows (needs diagsum).  The children
    cover the cube: these rows hold in every model.  outdir gets base.opb (link), spec.json, cubes.txt (literals)."""
    spec = json.load(open(os.path.join(dirname, "spec.json")))
    with open(os.path.join(dirname, "cubes.txt")) as f:
        bits = next(itertools.islice(f, i, None)).strip()
    parent = [k + 1 if b == "1" else -(k + 1) for k, b in enumerate(bits)]
    out = child_literals(spec, bits)
    os.makedirs(outdir, exist_ok=True)
    base = os.path.join(outdir, "base.opb")
    if not os.path.lexists(base): os.symlink(os.path.relpath(os.path.join(dirname, "base.opb"), outdir), base)
    spec.update(parent_dir=dirname, parent_cube=i, cubes=len(out))
    json.dump(spec, open(os.path.join(outdir, "spec.json"), "w"), indent=1)
    open(os.path.join(outdir, "cubes.txt"), "w").write("".join(" ".join(map(str, parent + c)) + "\n" for c in out))
    return len(out)

def child_literals(spec, bits):
    """the children of the first-row cube `bits`, each as the list of literals on mm(j, j, .), j >= 1, in order"""
    st = Stratum(spec["p"], spec["f"]); Q = spec["matrix"]; n = spec["diagsum"]; h = (st.p - 1) // 2
    assert n is not None
    need = [n - int(bits[d - 1]) for d in range(1, h + 1)]            # how often d must still occur
    out = []
    def rec(j, need, chosen):
        if j == st.m:
            if not any(need): out.append(chosen)
            return
        for pairs in itertools.combinations(range(1, h + 1), Q[j][j] // 2):
            if any(need[d - 1] == 0 for d in pairs): continue
            need2 = [c - (d + 1 in pairs) for d, c in enumerate(need)]
            if sum(need2) > sum(Q[t][t] // 2 for t in range(j + 1, st.m)): continue
            rec(j + 1, need2, chosen + [st.index[("mm", j, j, d)] if d in pairs else -st.index[("mm", j, j, d)] for d in range(1, h + 1)])
    rec(1, need, [])
    return out

def solve_cpsat(nv, cons, seconds, workers, log=False):
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    xs = [None] + [m.NewBoolVar(f"x{i}") for i in range(1, nv + 1)]
    L = lambda l: xs[l] if l > 0 else xs[-l].Not()
    for terms, op, rhs in cons:
        if op == ">=" and rhs == 1 and all(c == 1 for c, _ in terms):
            m.AddBoolOr([L(l) for _, l in terms])
        else:
            e = sum(c * (xs[l] if l > 0 else 1 - xs[-l]) for c, l in terms)
            m.Add(e == rhs) if op == "=" else m.Add(e >= rhs)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = seconds; s.parameters.num_workers = workers
    s.parameters.log_search_progress = log
    r = s.Solve(m)
    sol = [None] + [s.Value(xs[i]) for i in range(1, nv + 1)] if r in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return s.StatusName(r), s.WallTime(), sol

def check_solution(st, sol):
    """independent check of a claimed solution: rebuild the 88-vertex graph and test srg(88,27,6,9)"""
    n = len(st.verts); idx = {v: i for i, v in enumerate(st.verts)}
    A = [[0] * n for _ in range(n)]
    for u in st.verts:
        for v in st.verts:
            if u != v: A[idx[u]][idx[v]] = sol[st.x(u, v)]
    for i in range(n):
        if sum(A[i]) != K: return False
        for j in range(i + 1, n):
            c = sum(A[i][w] & A[j][w] for w in range(n))
            if c != (LAM if A[i][j] else MU): return False
    return True

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["info", "opb", "cpsat", "cubes", "cube-opb", "sub", "children"])
    ap.add_argument("--rows", default=None, help="sub: the orbits to move to the front, e.g. 5,6,7")
    ap.add_argument("args", nargs="*")
    ap.add_argument("--nosym", action="store_true")
    ap.add_argument("--time", type=float, default=600); ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--log", action="store_true")
    ap.add_argument("--srg", default=None, help="v,k,lambda,mu of another graph (gates on graphs known to exist)")
    ap.add_argument("--om", default=None, help="JSON of orbit_matrices.py: restrict to one orbit matrix")
    ap.add_argument("--index", type=int, default=0, help="which matrix of --om")
    ap.add_argument("--row", type=int, default=0, help="cubes: the row of the orbit matrix to split on")
    ap.add_argument("--diagsum", type=int, default=None, help="add the trace rows (experimental, see diag_rows)")
    a = ap.parse_args()
    if a.srg: V, K, LAM, MU = map(int, a.srg.split(","))
    if a.mode == "cube-opb":
        cube_opb(a.args[0], int(a.args[1]), a.args[2]); sys.exit(0)
    if a.mode == "children":
        print(dict(parent=int(a.args[1]), children=write_children(a.args[0], int(a.args[1]), a.args[2]))); sys.exit(0)
    p, f = int(a.args[0]), int(a.args[1]); out = a.args[2] if len(a.args) > 2 else None
    om = json.load(open(a.om))["matrices"][a.index] if a.om else None
    st = Stratum(p, f)
    if a.mode == "sub":
        front = [int(x) for x in a.rows.split(",")]
        order = front + [i for i in range(st.m) if i not in front]
        Q = [[om[x][y] for y in order] for x in order]
        F = build_sub(st, Q, len(front), a.diagsum)
        open(out, "w").write(opb_text(F.nv, F.cons))
        print(dict(rows=front, prefix=st.nprefix(len(front)), variables=F.nv, constraints=len(F.cons), matrix_rows=[Q[i] for i in range(len(front))]))
        sys.exit(0)
    if a.mode == "cubes":
        spec = write_cubes(st, om, a.row, out, a.diagsum)
        print({k: spec[k] for k in ("p", "f", "row", "prefix", "variables", "constraints", "cubes")}); sys.exit(0)
    nv, cons, info = build(st, not a.nosym, om, a.diagsum)
    if om is not None: info["orbit_matrix"] = a.index
    info.update(p=p, f=f, moving_orbits=st.m, variables=nv, constraints=len(cons))
    if a.mode == "info": print(info)
    elif a.mode == "opb":
        open(out, "w").write(opb_text(nv, cons)); print(info)
    else:
        status, t, sol = solve_cpsat(nv, cons, a.time, a.workers, a.log)
        info.update(status=status, seconds=round(t, 1))
        if sol: info["srg_check"] = check_solution(st, sol)
        print(info)
