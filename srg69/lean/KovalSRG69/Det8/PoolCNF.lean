import GraphCert.SAT.Dimacs

/-!
# The solver stage: the formula of a pool (definitions, without Mathlib)

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 8.  A configuration lying
in a host is a set `X` of vectors of the pool `P`: (a) `|X| = 69`, the inner products in `X` lie in `{1, 2}`, every
`v ∈ X` has exactly 20 others at inner product 2; (b) `Σ X = 23u`; and every configuration satisfies the moment
identities `Σ_{v ∈ X} ⟨y, v⟩ = 23 ⟨y, u⟩`, `Σ_{v ∈ X} ⟨y, v⟩² = 8|y|² + 7⟨y, u⟩²` for the vectors `y` of the span.
This file builds a formula in conjunctive normal form from these constraints, as Kovaľ's engine 2 does
(exact counters, the count profiles of test vectors); `PoolSound.lean` proves that a set `X` with these properties
gives a satisfying assignment, so "the formula is unsatisfiable" excludes every configuration in the pool.

The pool vector `i < n` is the DIMACS variable `i + 1` ("`i ∈ X`").  The formula is a list of *gadgets* placed one
after the other: a gadget gets the first free variable `t` and uses the fresh variables `t + 1, …, t + size`.

* `exactGadget g idx k`: if the pool vector `g` lies in `X` (no `g`: always), exactly `k` of the pool vectors `idx`
  lie in `X`.  A sequential counter with both directions: the register `(i, j)` says "at least `j + 1` of the first
  `i + 1` inputs".
* `pairClauses`: no two vectors with inner product outside `{1, 2}`.
* `profileGadget`: the count profile of a test vector.  The classes of equal values `c` of the test vector on the
  pool; the numbers `n_c = |X ∩ class c|` satisfy `Σ n_c = 69`, `Σ c n_c = F1`, `Σ c² n_c = F2`; all solutions are
  enumerated (`enumProfiles`, complete by `PoolSound.lean`), each class except one gets a counter up to the
  largest value in a solution, and one selector variable per solution says "these are the numbers".

The definitions avoid Mathlib, so that the compiled printer `poolscnf` (`PoolsDimacs.lean`) needs no Mathlib.
-/

namespace KovalSRG69.Det8.PoolCNF

open GraphCert GraphCert.Sat

/-! ### Gadgets -/

/-- A gadget: the number of its fresh variables and its clauses (DIMACS literals) when its fresh variables start
after `t`. -/
structure Gadget where
  size : Nat
  cls : Nat → List (List Int)

/-- The clauses of gadgets placed one after the other, the first after the variable `t`. -/
def placeClauses : Nat → List Gadget → List (List Int)
  | _, [] => []
  | t, g :: gs => g.cls t ++ placeClauses (t + g.size) gs

/-- The last variable of the gadgets placed after `t`. -/
def placeTop : Nat → List Gadget → Nat
  | t, [] => t
  | t, g :: gs => placeTop (t + g.size) gs

/-- A list of DIMACS clauses as a formula of `GraphCert.Sat` (the variable `v ≥ 1` is the variable `v - 1`). -/
def toCnf (cs : List (List Int)) : CNF Nat := ⟨(cs.map fun c => c.map Dimacs.litOfInt).toArray⟩

/-! ### Exact counting -/

/-- The variable of the pool vector `i`. -/
def poolLit (i : Nat) : Int := (i : Int) + 1

/-- The register `(i, j)` of a counter with `B` columns whose variables start after `t`. -/
def reg (t B i j : Nat) : Int := ((t + 1 + i * B + j : Nat) : Int)

/-- The clauses of row `i` of the sequential counter over the pool vectors `idx`: the register `(i, j)` is true
if and only if at least `j + 1` of `idx[0], …, idx[i]` lie in `X`. -/
def counterRow (idx : Array Nat) (B t i : Nat) : List (List Int) :=
  (List.range B).flatMap fun j =>
    if i = 0 then
      (if j = 0 then [[-(poolLit idx[0]!), reg t B 0 0], [-(reg t B 0 0), poolLit idx[0]!]]
       else [[-(reg t B 0 j)]])
    else
      [[-(reg t B (i - 1) j), reg t B i j],
       (if j = 0 then [-(poolLit idx[i]!), reg t B i 0]
        else [-(poolLit idx[i]!), -(reg t B (i - 1) (j - 1)), reg t B i j]),
       [-(reg t B i j), reg t B (i - 1) j, poolLit idx[i]!]] ++
      (if j = 0 then [] else [[-(reg t B i j), reg t B (i - 1) (j - 1)]])

/-- The sequential counter over the pool vectors `idx` with `B` columns (`idx.size * B` registers). -/
def counterClauses (idx : Array Nat) (B t : Nat) : List (List Int) :=
  (List.range idx.size).flatMap (counterRow idx B t)

/-- The variable "at least `k` of the `m` inputs" (`1 ≤ k ≤ B`): the register `(m - 1, k - 1)`. -/
def geVar (m B t k : Nat) : Int := reg t B (m - 1) (k - 1)

/-- The clause `c`, guarded by the pool vector `g`: `g ∉ X ∨ c`. -/
def guardC (g : Option Nat) (c : List Int) : List Int :=
  match g with
  | some q => -(poolLit q) :: c
  | none => c

/-- The two clauses "at least `k`" and "at most `k`" on the outputs of the counter. -/
def exactExtra (g : Option Nat) (m B k t : Nat) : List (List Int) :=
  (if k = 0 then [] else if k ≤ m then [guardC g [geVar m B t k]] else [guardC g []]) ++
    (if k + 1 ≤ m then [guardC g [-(geVar m B t (k + 1))]] else [])

/-- **Exactly `k`**: if `g ∈ X` (no `g`: always), exactly `k` of the pool vectors `idx` lie in `X`. -/
def exactGadget (g : Option Nat) (idx : Array Nat) (k : Nat) : Gadget where
  size := idx.size * min (k + 1) idx.size
  cls t := counterClauses idx (min (k + 1) idx.size) t ++ exactExtra g idx.size (min (k + 1) idx.size) k t

/-! ### Pairs and units -/

/-- No two vectors of `al` whose inner product is not 1 or 2. -/
def pairClauses (al : Array Nat) (ip : Nat → Nat → Int) : List (List Int) :=
  (List.range al.size).flatMap fun a => (List.range a).filterMap fun b =>
    if ip al[b]! al[a]! = 1 ∨ ip al[b]! al[a]! = 2 then none else some [-(poolLit al[b]!), -(poolLit al[a]!)]

/-- A gadget without fresh variables. -/
def plainGadget (cs : List (List Int)) : Gadget where
  size := 0
  cls _ := cs

/-! ### Count profiles of a test vector -/

/-- A test vector `y`: its values `val i = ⟨y, p_i⟩` on the pool and the two moment sums `F1 = Σ_{i ∈ X} val i`,
`F2 = Σ_{i ∈ X} (val i)²` of every configuration `X`. -/
structure Test where
  val : Nat → Int
  F1 : Int
  F2 : Int

/-- The distinct entries of a list. -/
def dedupInts (l : List Int) : List Int :=
  l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

/-- The values tried for the count of the first class: only the remaining number for the last class. -/
def enumCandidates (last : Bool) (s : Nat) (N : Int) : List Nat :=
  if last then [N.toNat] else List.range (s + 1)

/-- **All count profiles**: the lists `(n_c)` with `n_c ≤ s_c`, `Σ n_c = N`, `Σ c n_c = F1`, `Σ c² n_c = F2` for the
classes `(c, s_c)` (`PoolSound.mem_enumProfiles`). -/
def enumProfiles : List (Int × Nat) → Int → Int → Int → List (List Nat)
  | [], N, F1, F2 => if N = 0 ∧ F1 = 0 ∧ F2 = 0 then [[]] else []
  | (c, s) :: cs, N, F1, F2 =>
    (enumCandidates cs.isEmpty s N).flatMap fun k =>
      if k ≤ s ∧ (k : Int) ≤ N ∧ c * c * k ≤ F2 then
        (enumProfiles cs (N - k) (F1 - c * k) (F2 - c * c * k)).map (k :: ·)
      else []

/-- A class of a test vector: its value, its pool vectors, the number of columns of its counter (0: no counter)
and the offset of its registers in the gadget. -/
structure Cls where
  val : Int
  mem : Array Nat
  cb : Nat
  off : Nat

/-- The variable "at least `v` of the class" (`1 ≤ v ≤ cb`). -/
def Cls.ge (c : Cls) (t v : Nat) : Int := geVar c.mem.size c.cb (t + c.off) v

/-- The clauses "if the selector `sel` is true, the class has exactly `v` vectors in `X`". -/
def Cls.eqClauses (c : Cls) (t : Nat) (sel : Int) (v : Nat) : List (List Int) :=
  if c.cb = 0 then []
  else if v ≤ c.cb then
    (if v = 0 then [] else [[-sel, c.ge t v]]) ++ (if v + 1 ≤ c.cb then [[-sel, -(c.ge t (v + 1))]] else [])
  else [[-sel]]

/-- The selector variable of profile `q`, after the `total` registers of the counters. -/
def selVar (total t q : Nat) : Int := ((t + total + 1 + q : Nat) : Int)

/-- The data of the profile gadget of a test vector: the classes `(value, pool vectors)`, the profiles, and the
number of columns of the counter of each class (0: no counter). -/
structure ProfData where
  pairs : List (Int × Array Nat)
  profs : List (List Nat)
  cbs : List Nat

/-- The pool vectors of class `k`. -/
def ProfData.mem (D : ProfData) (k : Nat) : Array Nat := (D.pairs.getD k (0, #[])).2

/-- The number of registers of the counter of class `k`, for each class. -/
def ProfData.sizes (D : ProfData) : List Nat :=
  (List.range D.pairs.length).map fun k => (D.mem k).size * D.cbs.getD k 0

/-- The number of registers of all counters. -/
def ProfData.total (D : ProfData) : Nat := D.sizes.sum

/-- The classes with their counters, placed one after the other. -/
def ProfData.cls (D : ProfData) : List Cls :=
  (List.range D.pairs.length).map fun k =>
    ⟨(D.pairs.getD k (0, #[])).1, D.mem k, D.cbs.getD k 0, (D.sizes.take k).sum⟩

/-- The shift of the values of a test vector: `F1 / N`, near the mean value on a configuration. -/
def profShift (N : Nat) (τ : Test) : Int := τ.F1 / (N : Int)

/-- The distinct values of a test vector on the pool vectors `al`, sorted by distance from the shift (the nearest
last). -/
def profVals (al : Array Nat) (N : Nat) (τ : Test) : List Int :=
  (dedupInts (al.toList.map τ.val)).mergeSort fun a b =>
    (b - profShift N τ).natAbs ≤ (a - profShift N τ).natAbs

/-- The classes `(value, pool vectors with this value)`. -/
def profPairs (al : Array Nat) (N : Nat) (τ : Test) : List (Int × Array Nat) :=
  (profVals al N τ).map fun v => (v, al.filter fun i => τ.val i == v)

/-- The classes of a test vector over the pool vectors `al`, for graphs on `N` vertices: values sorted by distance
from `s = F1 / N` (the nearest last, which makes the enumeration short), the profiles (of the counts, with the
values shifted by `s`, which does not change the solutions), counters up to the largest count of the class in a
profile plus one, and no counter for the class with the most registers. -/
def mkProf (al : Array Nat) (N : Nat) (τ : Test) : ProfData :=
  let s := profShift N τ
  let pairs := profPairs al N τ
  let profs := enumProfiles (pairs.map fun vm => (vm.1 - s, vm.2.size)) N (τ.F1 - s * N)
    (τ.F2 - 2 * s * τ.F1 + s * s * N)
  let bnd := fun k => profs.foldl (fun b p => max b (p.getD k 0)) 0
  let mem := fun k => (pairs.getD k (0, #[])).2
  let cost := fun k => (mem k).size * min (bnd k + 1) (mem k).size
  let drop := (List.range pairs.length).foldl (fun d k => if cost d < cost k then k else d) 0
  { pairs := pairs, profs := profs
    cbs := (List.range pairs.length).map fun k => if k = drop then 0 else min (bnd k + 1) (mem k).size }

/-- The clauses of the profile gadget: the counters of the classes, for each profile `q` "selector `q` implies the
counts of `q`", and "some selector".  No profile: the empty clause. -/
def profClauses (D : ProfData) (t : Nat) : List (List Int) :=
  if D.profs.isEmpty then [[]]
  else
    let cls := D.cls
    let total := D.total
    cls.flatMap (fun c => counterClauses c.mem c.cb (t + c.off)) ++
      (D.profs.zipIdx.flatMap fun (p, q) =>
        cls.zipIdx.flatMap fun (c, k) => c.eqClauses t (selVar total t q) (p.getD k 0)) ++
      [(List.range D.profs.length).map (selVar total t)]

/-- **The count profile of a test vector** over the pool vectors `al`. -/
def profileGadget (al : Array Nat) (N : Nat) (τ : Test) : Gadget :=
  let D := mkProf al N τ
  { size := D.total + D.profs.length
    cls := profClauses D }

/-! ### The formula -/

/-- The constraints of one formula: the parameters `(N, K, λ, μ)` of the graph, the `n` pool vectors with their
inner products `ip`, the test vectors, a pinned vector (orbit case) with the conditions `λ`, `μ` around it, the
excluded vectors (earlier orbits), and whether the degree condition is written out (it follows from the profile of
each pool vector, so Kovaľ's engine 2 leaves it out). -/
structure Spec where
  N : Nat
  K : Nat
  lam : Nat
  mu : Nat
  n : Nat
  ip : Nat → Nat → Int
  tests : List Test
  pin : Option Nat
  zero : List Nat
  degree : Bool

/-- The pool vectors which are not excluded. -/
def Spec.alive (S : Spec) : List Nat := (List.range S.n).filter fun i => !S.zero.contains i

/-- `j` is a neighbour of `i`: `j ≠ i`, inner product 2. -/
def Spec.nbr (S : Spec) (i j : Nat) : Bool := j != i && S.ip i j == 2

/-- `j` is a common neighbour of `p` and `q`. -/
def Spec.common (S : Spec) (p q j : Nat) : Bool := j != p && j != q && S.ip p j == 2 && S.ip q j == 2

/-- `q ≠ p` with inner product 1 or 2: the vectors around a pinned `p` with a `λ` or `μ` condition. -/
def Spec.around (S : Spec) (p q : Nat) : Bool := q != p && (S.ip p q == 1 || S.ip p q == 2)

/-- `λ` for a neighbour of `p`, `μ` otherwise. -/
def Spec.lmTarget (S : Spec) (p q : Nat) : Nat := if S.ip p q = 2 then S.lam else S.mu

/-- The unit clauses: the excluded vectors are not in `X`, the pinned one is. -/
def Spec.units (S : Spec) : List (List Int) :=
  ((S.zero.filter (· < S.n)).map fun q => [-(poolLit q)]) ++
    match S.pin with
    | some p => if p < S.n then [[poolLit p]] else [[]]
    | none => []

/-- The gadgets of the formula. -/
def Spec.gadgets (S : Spec) : List Gadget :=
  let al := S.alive.toArray
  [plainGadget S.units, plainGadget (pairClauses al S.ip), exactGadget none al S.N] ++
    (if S.degree then S.alive.map fun i => exactGadget (some i) (al.filter (S.nbr i)) S.K else []) ++
    (match S.pin with
      | some p => (S.alive.filter (S.around p)).map fun q =>
          exactGadget (some q) (al.filter (S.common p q)) (S.lmTarget p q)
      | none => []) ++
    S.tests.map (profileGadget al S.N)

/-- The clauses of the formula. -/
def Spec.clauses (S : Spec) : List (List Int) := placeClauses S.n S.gadgets

/-- **The formula** of the constraints `S`. -/
def Spec.cnf (S : Spec) : CNF Nat := toCnf S.clauses

/-! ### The DIMACS text -/

/-- Writes the clauses of the gadgets placed after `t`, one line `clauseToLine` each, in the order of
`placeClauses`. -/
def writeGadgets (h : IO.FS.Handle) : Nat → List Gadget → IO Unit
  | _, [] => pure ()
  | t, g :: gs => do
    for c in g.cls t do
      h.putStrLn (Dimacs.clauseToLine (c.map Dimacs.litOfInt))
    writeGadgets h (t + g.size) gs

/-- The number of clauses of the gadgets placed after `t` (the length of `placeClauses t gs`). -/
def countGadgets : Nat → List Gadget → Nat
  | _, [] => 0
  | t, g :: gs => (g.cls t).length + countGadgets (t + g.size) gs

/-- **Writes the DIMACS text of the formula**: `Dimacs.serializeDimacs V C S.cnf` with `V` the number of variables and
`C` the number of clauses, gadget after gadget.  Returns the two numbers of the header. -/
def Spec.writeDimacs (S : Spec) (path : System.FilePath) : IO (Nat × Nat) := do
  let gs := S.gadgets
  let V := placeTop S.n gs
  let C := countGadgets S.n gs
  IO.FS.withFile path .write fun h => do
    h.putStr s!"p cnf {V} {C}\n"
    writeGadgets h S.n gs
  return (V, C)

/-! ### Pools in coordinates -/

/-- The dot product of two integer vectors (of the length of the first). -/
def dotA (x y : Array Int) : Int := (List.range x.size).foldl (fun s i => s + x[i]! * y[i]!) 0

/-- A matrix (list of rows) times a vector. -/
def mulVecA (G : Array (Array Int)) (x : Array Int) : Array Int := G.map fun row => dotA row x

/-- A pool in coordinates: the Gram matrix `gram` of a basis of the host (`d × d`), the coordinates of `u`, and the
coordinates of the pool vectors. -/
structure PoolData where
  d : Nat
  gram : Array (Array Int)
  u : Array Int
  vecs : Array (Array Int)

/-- The inner products of the pool vectors, as a table. -/
def PoolData.ipTable (P : PoolData) : Array (Array Int) :=
  let gv := P.vecs.map (mulVecA P.gram)
  P.vecs.map fun x => gv.map (dotA x)

/-- The inner products `⟨p_i, u⟩`. -/
def PoolData.hTable (P : PoolData) : Array Int :=
  let gu := mulVecA P.gram P.u
  P.vecs.map fun x => dotA x gu

/-- The constants of the model: the graph parameters, `s = J u` and `Σ_v v vᵀ = th2 · I + CQ · u uᵀ` on the span.
For `srg(69, 20, 7, 5)`: `J = 23`, `th2 = 8`, `CQ = 7` (Kovaľ, Lemma 3.1). -/
structure Shape where
  N : Nat
  K : Nat
  lam : Nat
  mu : Nat
  J : Int
  th2 : Int
  CQ : Int

/-- The shape of `srg(69, 20, 7, 5)`. -/
def srg69 : Shape := ⟨69, 20, 7, 5, 23, 8, 7⟩

/-- The test vector `p_i` of a pool with inner products `ip` and `h i = ⟨p_i, u⟩`: values `ip i j`, moments
`J h_i` and `th2 |p_i|² + CQ h_i²`. -/
def poolTest (sh : Shape) (ip : Nat → Nat → Int) (h : Nat → Int) (i : Nat) : Test :=
  { val := ip i, F1 := sh.J * h i, F2 := sh.th2 * ip i i + sh.CQ * h i * h i }

/-- **The constraints of a pool**: inner products from the table, one test vector per pool vector, plus `extra`
test vectors (for example dual vectors of the host). -/
def specOfTables (sh : Shape) (ipT : Array (Array Int)) (hT : Array Int) (extra : List Test)
    (pin : Option Nat) (zero : List Nat) (degree : Bool) : Spec :=
  let ip := fun i j => (ipT[i]!)[j]!
  let h := fun i => hT[i]!
  { N := sh.N, K := sh.K, lam := sh.lam, mu := sh.mu, n := ipT.size, ip := ip
    tests := (List.range ipT.size).map (poolTest sh ip h) ++ extra
    pin := pin, zero := zero, degree := degree }

/-- The constraints of a pool in coordinates. -/
def specOfPool (sh : Shape) (P : PoolData) (extra : List Test) (pin : Option Nat) (zero : List Nat)
    (degree : Bool) : Spec :=
  specOfTables sh P.ipTable P.hTable extra pin zero degree

/-! ### Reading a pool -/

/-- The whitespace-separated words of a text. -/
def words (s : String) : List String :=
  let rec go : List Char → List Char → List String → List String
    | [], cur, acc => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | c :: cs, cur, acc =>
      if c.isWhitespace then go cs [] (if cur.isEmpty then acc else String.ofList cur.reverse :: acc)
      else go cs (c :: cur) acc
  go s.toList [] []

/-- Cuts a list into rows of length `d`. -/
def rows (d : Nat) : Nat → List Int → List (Array Int)
  | 0, _ => []
  | k + 1, l => (l.take d).toArray :: rows d k (l.drop d)

end KovalSRG69.Det8.PoolCNF
