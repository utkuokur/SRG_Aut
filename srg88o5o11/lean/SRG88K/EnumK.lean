/-!
# Integer vectors with a given sum of squares, for the kernel

`enumI keep par n s2 pre` lists the integer lists `pre ++ [x₁, …, x_n]` with all `x_i ≡ par (mod 2)`
and `x₁² + … + x_n² = s2` for which `keep` holds on every prefix `pre ++ [x₁, …, x_i]`, `i ≥ 1`
(a depth-first search with the remaining sum of squares as budget).  Completeness is
`SRG88O5O11.mem_enumI`.  Lists only, so that `decide +kernel` can evaluate it.

Vectors of the lattice `E₈` are written in doubled coordinates (eight integers of one parity whose
sum is divisible by 4), so that half-integers do not occur.
-/

namespace SRG88K

/-- The dot product of two lists of integers (over the shorter one). -/
def dotI : List Int → List Int → Int
  | x :: xs, y :: ys => Int.add (Int.mul x y) (dotI xs ys)
  | _, _ => 0

/-- The sum of a list of integers. -/
def sumI : List Int → Int
  | [] => 0
  | x :: xs => Int.add x (sumI xs)

/-- The sum of the squares. -/
def sqI : List Int → Nat
  | [] => 0
  | x :: xs => Nat.add (Nat.mul (Int.natAbs x) (Int.natAbs x)) (sqI xs)

/-- `x` and `−x` for `x = x0, x0 + 2, …` as long as `x² ≤ s2` (at most `fuel` values of `x`). -/
def sqRange (s2 : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | fuel + 1, x =>
    bif Nat.ble (Nat.mul x x) s2 then
      (bif Nat.beq x 0 then [Int.ofNat 0] else [Int.ofNat x, Int.neg (Int.ofNat x)]) ++
        sqRange s2 fuel (Nat.add x 2)
    else []

/-- The lists `pre ++ [x₁, …, x_n]` with `x_i ≡ par (mod 2)`, `Σ x_i² = s2`, and `keep` on every
prefix that is longer than `pre`. -/
def enumI (keep : List Int → Bool) (par : Nat) : Nat → Nat → List Int → List (List Int)
  | 0, s2, pre => bif Nat.beq s2 0 then [pre] else []
  | n + 1, s2, pre =>
    (sqRange s2 (Nat.add s2 1) par).flatMap fun x =>
      bif keep (pre ++ [x]) then
        enumI keep par n (Nat.sub s2 (Nat.mul (Int.natAbs x) (Int.natAbs x))) (pre ++ [x])
      else []

/-- A test of the lists of length `d` only. -/
def keepAt (d : Nat) (test : List Int → Bool) (p : List Int) : Bool :=
  bif Nat.beq p.length d then test p else true

/-- `0 ≤ ⟨p, r⟩` for all `r` of the list. -/
def nonnegAll (R : List (List Int)) (p : List Int) : Bool :=
  R.all fun r => decide (0 ≤ dotI p r)

/-- `⟨p, f⟩ = 0` for all `f` of the list. -/
def orthAll (F : List (List Int)) (p : List Int) : Bool :=
  F.all fun f => decide (dotI p f = 0)

/-- Eight integers of one parity with sum divisible by 4: a vector of `E₈` in doubled
coordinates. -/
def isLatL (l : List Int) : Bool :=
  Nat.beq l.length 8 &&
    (l.all (fun x => Nat.beq (Int.natAbs x % 2) (Int.natAbs (l.headD 0) % 2)) &&
      decide (sumI l % 4 = 0))

/-- A root of `E₈` in doubled coordinates. -/
def isRootL (l : List Int) : Bool := isLatL l && decide (dotI l l = 8)

/-- The list with `c` at position `p` and `d` at position `q` (of eight entries). -/
def twoL (p q : Nat) (c d : Int) : List Int :=
  (List.range 8).map fun i => if i = p then c else if i = q then d else 0

/-- The roots `e_p − e_q` and `e_p + e_q`, `1 ≤ p < q ≤ 7`, in doubled coordinates: the positive
roots of the stabiliser `W(D₇)` of `e₀`. -/
def rootsD7 : List (List Int) :=
  (List.range 8).flatMap fun p => (List.range 8).flatMap fun q =>
    if 1 ≤ p ∧ p < q then [twoL p q 2 (-2), twoL p q 2 2] else []

/-- The tests for an orbit vector: `⟨p, c.2⟩ ∈ {0, 20}` for the prefixes `p` of length `c.1` (the
vector `c.2` vanishes after position `c.1`), and the sum of a complete list is divisible by 4. -/
def keepC (cs : List (Nat × List Int)) (p : List Int) : Bool :=
  (cs.all fun c =>
      bif Nat.beq p.length c.1 then decide (dotI p c.2 = 0) || decide (dotI p c.2 = 20) else true) &&
    (bif Nat.beq p.length 8 then decide (sumI p % 4 = 0) else true)

/-- The six families of orbit vectors `(k v₆, y)` for `m = (v₆, 4e₀)`: `k`, the norm, the parity of
the doubled coordinates of `y`, the sum of the squares of the last seven, and the first one. -/
def candTab : List (Nat × Nat × Nat × Nat × Int) :=
  [(0, 40, 0, 60, 10), (0, 30, 0, 20, 10), (1, 40, 1, 87, 7), (1, 30, 1, 47, 7), (2, 40, 0, 48, 4),
    (2, 30, 0, 8, 4)]

/-- The candidates `(k, norm, doubled coordinates of y)` for the orbit vectors, for the tests
`cs` given by the three fixed-vertex vectors. -/
def candList (cs : List (Nat × List Int)) : List (Nat × Nat × List Int) :=
  candTab.flatMap fun e =>
    (enumI (keepC cs) e.2.2.1 7 e.2.2.2.1 [e.2.2.2.2]).map fun L => (e.1, e.2.1, L)

/-- The roots of a list that are orthogonal to all vectors of `F`. -/
def rootsFix (R F : List (List Int)) : List (List Int) := R.filter (orthAll F)

end SRG88K
