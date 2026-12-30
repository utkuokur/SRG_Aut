/-!
# The search for a graph in standard form: its building blocks

No Mathlib.  This file only defines; it proves nothing.  The kernel runs the search in a packed form
(`SRG88K`) built from these definitions; `SearchSound` and `KSound` (in `SRG88O5O11`) prove what the
search needs about them.

Subsets of `Z_11` are bit masks below `2048` (bit `d` set iff `d` is in the set); elements of
`F_67` are natural numbers below `67`; `64` is the 11th root of unity.

A graph in standard form is a family of blocks `D x y ⊆ Z_11` (`x, y` orbits; `d ∈ D x y` iff
`(x, 0) ~ (y, d)`).  For a character `k = 1, …, 10` the matrix `M(k)` has the entries

  `M(k)_xx = 3 − tr (D x x) k`,   `M(k)_xy = − tr (D x y) k`,   `M(k)_yx = − tr (D x y) (11 − k)`,

where `tr D k = Σ_{d ∈ D} 64^(k d)`.  The search uses one fact: all `4 × 4` minors of `M(k)` vanish.
-/

namespace SRG88Check

/-! ### Tables -/

/-- `Σ_{d ∈ mask} 64^(k d) mod 67`. -/
def trSlow (mask k : Nat) : Nat :=
  ((List.range 11).map fun d => if mask.testBit d then 64 ^ (k * d % 11) % 67 else 0).sum % 67

/-- The table of `trSlow`, entry `mask * 11 + k`. -/
def trTab : Array Nat := (List.range (2048 * 11)).toArray.map fun i => trSlow (i / 11) (i % 11)

@[inline] def tr (mask k : Nat) : Nat := trTab[mask * 11 + k]!

/-- `−x` in `F_67`. -/
@[inline] def neg (x : Nat) : Nat := (67 - x % 67) % 67

/-- The diagonal entry `3 − tr S k`. -/
@[inline] def dg (S k : Nat) : Nat := (3 + neg (tr S k)) % 67

/-- The number of elements of a mask. -/
def popcount (m : Nat) : Nat := ((List.range 11).filter fun d => m.testBit d).length

/-- The mask of `D + c`. -/
def rot (m c : Nat) : Nat := ((m <<< c) ||| (m >>> (11 - c))) % 2048

/-- `D` is the least of its translates. -/
def isRotMin (m : Nat) : Bool := (List.range 11).all fun c => m ≤ rot m c

/-- `D = −D` and `0 ∉ D`. -/
def isSym (m : Nat) : Bool :=
  !m.testBit 0 && (List.range 11).all fun d => m.testBit d == m.testBit ((11 - d) % 11)

def setsOfSize (q : Nat) : List Nat := (List.range 2048).filter fun m => popcount m == q

def symSetsOfSize (q : Nat) : List Nat :=
  (List.range 2048).filter fun m => isSym m && popcount m == q

def rotMinSetsOfSize (q : Nat) : List Nat :=
  (List.range 2048).filter fun m => isRotMin m && popcount m == q

/-! ### The specification of a search -/

/-- An orbit matrix with its first orbit, the two base orbits and the order of the others. -/
structure Spec where
  /-- the orbit matrix: `Q[x][y]` is the size of the block `D x y` -/
  Q : Array (Array Nat)
  /-- `twin[t]`: the orbits `t − 1` and `t` (both at least 1) may be interchanged -/
  twin : Array Bool
  u : Nat
  v : Nat
  others : List Nat

@[inline] def Spec.q (sp : Spec) (x y : Nat) : Nat := sp.Q[x]![y]!

/-! ### One base -/

@[inline] def sub67 (x y : Nat) : Nat := (x + neg y) % 67

/-- The determinant of a `3 × 3` matrix over `F_67` and its adjugate. -/
structure Adj3 where
  det : Nat
  a00 : Nat
  a01 : Nat
  a02 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat

/-- Determinant and adjugate of the matrix with the rows `(a, b, c)`, `(d, e, f)`, `(g, h, i)`. -/
def mkAdj3 (a b c d e f g h i : Nat) : Adj3 :=
  let a00 := sub67 (e * i) (f * h)
  let a10 := sub67 (f * g) (d * i)
  let a20 := sub67 (d * h) (e * g)
  { det := (a * a00 + b * a10 + c * a20) % 67
    a00 := a00
    a01 := sub67 (c * h) (b * i)
    a02 := sub67 (b * f) (c * e)
    a10 := a10
    a11 := sub67 (a * i) (c * g)
    a12 := sub67 (c * d) (a * f)
    a20 := a20
    a21 := sub67 (b * g) (a * h)
    a22 := sub67 (a * e) (b * d) }

/-- `M(k)` on the orbits `0, u, v`: determinant and adjugate.  `S0 = D 0 0`, `D0u = D 0 u`,
`D0v = D 0 v`, `Su = D u u`, `Sv = D v v`, `Duv = D u v`. -/
def adjAt (S0 D0u D0v Su Sv Duv k : Nat) : Adj3 :=
  let k' := (11 - k) % 11
  mkAdj3 (dg S0 k) (neg (tr D0u k)) (neg (tr D0v k)) (neg (tr D0u k')) (dg Su k) (neg (tr Duv k))
    (neg (tr D0v k')) (neg (tr Duv k')) (dg Sv k)

/-- `(r0, r1, r2) · adj · (c0, c1, c2)ᵀ`. -/
@[inline] def quad (A : Adj3) (r0 r1 r2 c0 c1 c2 : Nat) : Nat :=
  (r0 * (A.a00 * c0 + A.a01 * c1 + A.a02 * c2) + r1 * (A.a10 * c0 + A.a11 * c1 + A.a12 * c2) +
    r2 * (A.a20 * c0 + A.a21 * c1 + A.a22 * c2)) % 67

def ks : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- A block `B` with the entries it contributes at the characters 1 and 2: `c_k = − tr B k` (in
the column) and `r_k = − tr B (11 − k)` (in the row). -/
structure BEntry where
  B : Nat
  c1 : Nat
  r1 : Nat
  c2 : Nat
  r2 : Nat

/-- With the first two rows and columns fixed, `quad = α + β c + r (γ + δ c)` in the last ones. -/
@[inline] def coefα (A : Adj3) (r0 ra c0 ca : Nat) : Nat :=
  (r0 * (A.a00 * c0 + A.a01 * ca) + ra * (A.a10 * c0 + A.a11 * ca)) % 67

@[inline] def coefβ (A : Adj3) (r0 ra : Nat) : Nat := (r0 * A.a02 + ra * A.a12) % 67

@[inline] def coefγ (A : Adj3) (c0 ca : Nat) : Nat := (A.a20 * c0 + A.a21 * ca) % 67

@[inline] def quadVal (α β γ δ c r : Nat) : Nat := (α + β * c + r * (γ + δ * c)) % 67

/-! ### The two orbit matrices -/

def spec1 : Spec where
  Q := #[#[6, 3, 3, 3, 3, 3, 3, 3], #[3, 6, 3, 3, 3, 3, 3, 3], #[3, 3, 6, 3, 3, 3, 3, 3],
    #[3, 3, 3, 6, 3, 3, 3, 3], #[3, 3, 3, 3, 6, 3, 3, 3], #[3, 3, 3, 3, 3, 0, 6, 6],
    #[3, 3, 3, 3, 3, 6, 0, 6], #[3, 3, 3, 3, 3, 6, 6, 0]]
  twin := #[false, false, true, true, true, false, true, true]
  u := 5
  v := 6
  others := [1, 2, 3, 4, 7]

def spec3 : Spec where
  Q := #[#[6, 3, 3, 3, 3, 3, 3, 3], #[3, 4, 6, 4, 4, 2, 2, 2], #[3, 6, 0, 3, 3, 6, 3, 3],
    #[3, 4, 3, 4, 1, 2, 5, 5], #[3, 4, 3, 1, 4, 2, 5, 5], #[3, 2, 6, 2, 2, 4, 4, 4],
    #[3, 2, 3, 5, 5, 4, 4, 1], #[3, 2, 3, 5, 5, 4, 1, 4]]
  twin := #[false, false, false, false, true, false, false, true]
  u := 3
  v := 4
  others := [5, 2, 1, 6, 7]

end SRG88Check
