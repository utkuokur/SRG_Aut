import SRG88K.InstK

/-!
# The configuration search: the computational core (no Mathlib)

Everything the emitter evaluates, in core Lean only, so that it compiles to native code without
Mathlib: the Fincke–Pohst enumeration (`FPI.enum`, proofs in `ShortVectorsI`), list linear algebra
(`dot`, `vm`, `bil`, proofs in `ConfSearchLin`), and the instances of the search (`ConfSearch.inst`, documented in
`ConfSearchSound`).
-/

namespace SRG88O5O11.FPI

/-! ### Fincke–Pohst enumeration with integers

`Σ_i a_i (L x_i + Σ_{j<i} K_ij x_j)² ≤ R` with integers `a_i > 0`, `L > 0`, `K_ij`: the centres
`c_k = Σ_{j<i} K_kj x_j` of the later levels are updated when `x_i` is fixed (`cols` holds the
columns of `K` below the diagonal), and `x_i` runs over `⌊(−s − c)/L⌋ … ⌊(s − c)/L⌋` with
`s = ⌊√⌊R/a_i⌋⌋`.  Completeness: `FPI.mem_enum` (`ShortVectorsI`). -/

/-- Newton's iteration for `⌊√n⌋`, from `x` above. -/
def isqrtN (n : Nat) (x : Nat) : Nat :=
  if 0 < x ∧ (x + n / x) / 2 < x then isqrtN n ((x + n / x) / 2) else x
termination_by x
decreasing_by omega

/-- `⌊√n⌋` (an upper bound suffices for the enumeration). -/
def isqrt (n : Nat) : Nat := isqrtN n (2 ^ (n.log2 / 2 + 1))

/-- The integers `t` with `|L t + c| ≤ s` (and a few more). -/
def window (c : Int) (L s : Nat) : List Int :=
  (List.range ((((s : Int) - c) / (L : Int)) - ((-(s : Int) - c) / (L : Int)) + 1).toNat).map
    fun (k : Nat) => (-(s : Int) - c) / (L : Int) + (k : Int)

/-- The enumeration below the reversed prefix `pre`. -/
def enumAux (L : Nat) : List Nat → List (List Int) → List Int → Int → List Int → List (List Int)
  | [], _, _, _, pre => [pre.reverse]
  | a :: as, col :: cols, c :: cs, R, pre =>
      (window c L (isqrt (R.toNat / a))).flatMap fun t =>
        if (a : Int) * ((L : Int) * t + c) * ((L : Int) * t + c) ≤ R then
          enumAux L as cols (List.zipWith (fun c' k => c' + k * t) cs col)
            (R - (a : Int) * ((L : Int) * t + c) * ((L : Int) * t + c)) (t :: pre)
        else []
  | _ :: _, _, _, _, _ => []

/-- All integer vectors with `Σ a_i (L x_i + Σ_{j<i} K_ij x_j)² ≤ R`. -/
def enum (L : Nat) (as : List Nat) (cols : List (List Int)) (R : Int) : List (List Int) :=
  enumAux L as cols (as.map fun _ => 0) R []

end SRG88O5O11.FPI

namespace SRG88O5O11.ConfSearch

open SRG88K (PBC)

/-- The dot product of two lists. -/
def dot (x y : List Int) : Int := (List.zipWith (· * ·) x y).sum

/-- The dot product as a loop: what the compiled code runs (`dot_eq_dotTR`). -/
def dotTR : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => dotTR xs ys (acc + x * y)
  | _, _, acc => acc

theorem dotTR_eq : ∀ (x y : List Int) (acc : Int), dotTR x y acc = acc + dot x y
  | [], _, acc => by simp [dotTR, dot]
  | _ :: _, [], acc => by simp [dotTR, dot]
  | x :: xs, y :: ys, acc => by
    rw [dotTR, dotTR_eq xs ys]
    simp [dot, Int.add_assoc]

/-- The dot product by the loop. -/
def dotFast (x y : List Int) : Int := dotTR x y 0

@[csimp] theorem dot_eq_dotTR : @dot = @dotFast := by
  funext x y
  rw [dotFast, dotTR_eq]
  simp

/-- `x A` for the columns `A` of a matrix. -/
def vm (x : List Int) (A : List (List Int)) : List Int := A.map (dot x)

/-- `x G yᵀ`. -/
def bil (G : List (List Int)) (x y : List Int) : Int := dot (vm x G) y

/-- A class lattice with its data.  `A d` (`d < 5`) are the columns of `G (Zᵀ)^d`, so that
`b(x, ζ^d y) = x (A d) yᵀ` (checked once per class). -/
structure Cls where
  G : List (List Int)
  Z : List (List Int)
  A : List (List (List Int))
  gens : List (List (List Int))
  /-- Triangular data: `b L² · x G xᵀ = Σ a_i (L x_i + Σ_{j<i} K_ij x_j)²`, `R8 = 8 b L²`. -/
  Lsc : Nat
  as : List Nat
  cols : List (List Int)
  R8 : Int

/-- `ζ^d y`. -/
def zpow (C : Cls) (y : List Int) : Nat → List Int
  | 0 => y
  | d + 1 => vm (zpow C y d) C.Z

/-- `x (A d)` for `d < 5`, computed once per vector. -/
def xAof (C : Cls) (x : List Int) : List (List Int) := (List.range 5).map fun d => vm x (C.A.getD d [])

/-- The pattern from a precomputed `xAof`. -/
def patWith (xA : List (List Int)) (y : List Int) : List Int := xA.map fun u => dot u y

/-- `(b(x, ζ^d y))_{d < 5}`. -/
def pat5 (C : Cls) (x y : List Int) : List Int := patWith (xAof C x) y

/-- `(b(x, x), b(x, ζx), b(x, ζ²x))`. -/
def selfPat (C : Cls) (x : List Int) : List Int := (pat5 C x x).take 3

/-- `b(v, ζ^k v)` for `h(v, v) = 1`: `2, 0, −1, −1, 0`. -/
def tval (k : Nat) : Int := [2, 0, -1, -1, 0].getD (k % 5) 0

/-- The pattern of the block `D`: `h(v_s, v_t) = −Σ_{e ∈ D} ζ^e`. -/
def patD (D : List Nat) : List Int := (List.range 5).map fun d => -(D.map fun e => tval (e + 5 - d)).sum

/-- The blocks of size `q` (subsets of `{0, …, 4}`, from bitmasks). -/
def blocks (q : Nat) : List (List Nat) :=
  (List.range 32).filterMap fun mask =>
    let D := (List.range 5).filter fun e => mask.testBit e
    if D.length = q then some D else none

/-- The pair patterns allowed for `Q_st = q`. -/
def allowed (q : Nat) : List (List Int) := (blocks q).map patD

/-- An integer key of a block (for the rotation normal form). -/
def bkey (D : List Nat) : Nat := (D.map fun e => 2 ^ e).sum

/-- The rotation of a block. -/
def brot (D : List Nat) (r : Nat) : List Nat := D.map fun e => (e + r) % 5

/-- The blocks least among their rotations. -/
def blocksMin (q : Nat) : List (List Nat) :=
  (blocks q).filter fun D => (List.range 5).all fun r => bkey D ≤ bkey (brot D r)

/-- The patterns of `D_{0t}` in rotation normal form. -/
def allowedMin (q : Nat) : List (List Int) := (blocksMin q).map patD

/-- The self-patterns: a coclique orbit (`q = 0`), a 5-cycle orbit (`q = 2`, both kinds). -/
def allowedSelf (q : Nat) : List (List Int) :=
  if q = 0 then [[6, 0, -3]] else if q = 2 then [[6, -1, -2], [8, 1, -5]] else []

/-- **A configuration** of the 17 orbit vectors. -/
def IsConf (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (v : Fin 17 → List Int) : Prop :=
  (∀ t, (v t).length = 24 ∧ selfPat C (v t) ∈ allowedSelf (Q t t)) ∧
    ∀ s t, s ≠ t → pat5 C (v s) (v t) ∈ allowed (Q s t)

/-! ### Candidates -/

/-- All vectors of norm at most 8. -/
def all8 (C : Cls) : List (List Int) := FPI.enum C.Lsc C.as C.cols C.R8

/-- The vectors of an orbit type. -/
def typeList (C : Cls) (q : Nat) : List (List Int) := (all8 C).filter fun x => selfPat C x ∈ allowedSelf q

/-- The integer key of a vector (base 1000). -/
def key (x : List Int) : Int := x.foldr (fun a acc => a + 1000 * acc) 0

/-- The unit vector `e_i`. -/
def unit (i : Nat) : List Int := (List.range 24).map fun j => if j = i then 1 else 0

/-- `g` preserves `b`: `b(e_i g, e_j g) = b(e_i, e_j)`. -/
def gramB (C : Cls) (g : List (List Int)) : Bool :=
  (List.range 24).all fun i => (List.range 24).all fun j =>
    bil C.G (vm (unit i) g) (vm (unit j) g) == bil C.G (unit i) (unit j)

/-- `g` commutes with `ζ`: `e_i g Z = e_i Z g`. -/
def commB (C : Cls) (g : List (List Int)) : Bool :=
  (List.range 24).all fun i => vm (vm (unit i) g) C.Z == vm (vm (unit i) C.Z) g

/-- 24 columns of length 24. -/
def wfB (g : List (List Int)) : Bool := g.length == 24 && g.all (·.length == 24)

/-- A checked automorphism. -/
def autB (C : Cls) (g : List (List Int)) : Bool := wfB g && gramB C g && commB C g

/-- The generators, `ζ` included last. -/
def gensAll (C : Cls) : List (List (List Int)) := C.gens ++ [C.Z]

/-- Precomputed data: the type lists, the checked generators, the witness tables. -/
structure Pre where
  tl : Nat → List (List Int)
  aut : List Bool
  wit0 : List Int → List (List Nat)
  wit1 : List Int → List Int → List (List Nat × Nat)

/-- A word in the generators applied to `x`. -/
def applyW (C : Cls) (x : List Int) (w : List Nat) : List Int :=
  w.foldl (fun y k => vm y ((gensAll C).getD k [])) x

/-- All letters of the word are checked automorphisms. -/
def autW (P : Pre) (w : List Nat) : Bool := w.all fun k => P.aut.getD k false

/-- The first orbit (`v₀`): a coclique orbit with the most blocks of size 1 to 4. -/
def r0 (Q : Fin 17 → Fin 17 → Nat) : Fin 17 :=
  let score := fun t : Fin 17 =>
    (if Q t t = 0 then 1000 else 0) + ((List.finRange 17).filter fun s => 0 < Q t s ∧ Q t s < 5).length
  (List.finRange 17).foldl (fun a t => if score a < score t then t else a) 0

/-- `R0`: the candidates of `v₀` not excluded by a witness word. -/
def R0 (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (P : Pre) : List (List Int) :=
  (P.tl (Q (r0 Q) (r0 Q))).filter fun c =>
    !((P.wit0 c).any fun w => autW P w && decide (key (applyW C c w) < key c))

/-- The merged orbits (`Q_{0t} ∈ {0, 5}`): one representative per rotation class. -/
def merged (Q : Fin 17 → Fin 17 → Nat) (t : Fin 17) : Bool := Q (r0 Q) t == 0 || Q (r0 Q) t == 5

/-- The candidates of orbit `t ≠ r0` for `v₀ = m` (with `mA = xAof m`). -/
def candT (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (P : Pre) (mA : List (List Int)) (t : Fin 17) :
    List (List Int) :=
  let am := allowedMin (Q (r0 Q) t)
  let mg := merged Q t
  (P.tl (Q t t)).filter fun c =>
    decide (patWith mA c ∈ am) &&
      (!mg || (List.range 5).all fun k => decide (key c ≤ key (zpow C c k)))

/-- The orbits other than `r0`. -/
def others (Q : Fin 17 → Fin 17 → Nat) : List (Fin 17) := (List.finRange 17).filter (· ≠ r0 Q)

/-- The candidate lists of all orbits other than `r0`, for `v₀ = m`. -/
def cTof (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (P : Pre) (m : List Int) :
    List (Fin 17 × List (List Int)) :=
  let mA := xAof C m
  (others Q).map fun t => (t, candT C Q P mA t)

/-- The second orbit: the fewest candidates. -/
def t1Of (cT : List (Fin 17 × List (List Int))) : Fin 17 :=
  (cT.foldl (fun a p => if p.2.length < a.2.length then p else a) (cT.headD (0, []))).1

/-- The candidates of an orbit in `cT`. -/
def candOf (cT : List (Fin 17 × List (List Int))) (t : Fin 17) : List (List Int) :=
  ((cT.find? fun p => p.1 == t).map (·.2)).getD []

/-- `R1`: the candidates of `v_{t1}` not excluded by a witness (a word fixing `m`, and a rotation
of `v_{t1}` alone if its orbit is merged). -/
def R1From (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (P : Pre) (m : List Int)
    (cT : List (Fin 17 × List (List Int))) : List (List Int) :=
  (candOf cT (t1Of cT)).filter fun c =>
    !((P.wit1 m c).any fun ⟨w, r⟩ => autW P w && (r == 0 || merged Q (t1Of cT)) &&
      applyW C m w == m && decide (key (zpow C (applyW C c w) r) < key c))

def R1 (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (P : Pre) (m : List Int) : List (List Int) :=
  R1From C Q P m (cTof C Q P m)

/-- The free orbits with their offsets and candidates (and `x (A d)` of every candidate). -/
def freeLists (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (cT : List (Fin 17 × List (List Int))) (m1 : List Int) :
    List (Fin 17 × List (List Int)) :=
  let t := t1Of cT
  let m1A := xAof C m1
  (cT.filter fun p => p.1 ≠ t).map fun p =>
    let al := allowed (Q t p.1)
    (p.1, p.2.filter fun c => decide (patWith m1A c ∈ al))

/-- Offsets: the running sums of the lengths. -/
def withOffs : List (Fin 17 × List (List Int)) → Nat → List (Fin 17 × Nat × List (List Int))
  | [], _ => []
  | (t, cs) :: l, o => (t, o, cs) :: withOffs l (o + cs.length)

/-- "Exactly one candidate". -/
def exactlyOne (o n : Nat) : PBC :=
  { terms := (List.range n).map fun i => ((1 : Int), o + i), eq := true, rhs := 1 }

/-- The support clauses of `a` towards `b`. -/
def support (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (a : Fin 17 × Nat × List (List Int))
    (b : Fin 17 × Nat × List (List Int)) : List PBC :=
  let al := allowed (Q a.1 b.1)
  a.2.2.zipIdx.map fun ⟨x, i⟩ =>
    let xA := xAof C x
    { terms := ((-1 : Int), a.2.1 + i) ::
        ((b.2.2.zipIdx.filter fun ⟨y, _⟩ => decide (patWith xA y ∈ al)).map
          fun ⟨_, j⟩ => ((1 : Int), b.2.1 + j))
      eq := false, rhs := 0 }

/-- The instance of free orbits with their candidate lists. -/
def instL (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (L : List (Fin 17 × List (List Int))) : List PBC :=
  let F := withOffs L 0
  (F.map fun a => exactlyOne a.2.1 a.2.2.length) ++
    F.flatMap fun a => (F.filter fun b => b.1 ≠ a.1).flatMap fun b => support C Q a b

/-- The instance from the candidate lists `cT` (for `v₀ = m`) and `v_{t1} = m1`. -/
def instFrom (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (cT : List (Fin 17 × List (List Int))) (m1 : List Int) :
    List PBC :=
  instL C Q (freeLists C Q cT m1)

/-- **The instance** for `v₀ = m`, `v_{t1} = m1`. -/
def inst (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (P : Pre) (m m1 : List Int) : List PBC :=
  instFrom C Q (cTof C Q P m) m1

end SRG88O5O11.ConfSearch
