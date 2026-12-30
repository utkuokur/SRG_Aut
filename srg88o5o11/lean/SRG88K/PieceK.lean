import SRG88K.EnumK

/-!
# The pieces of the census modulo 5, for the kernel

Vectors of `E₈ × E₈` are lists of 16 integers (doubled coordinates).  Modulo 5 the orbit vectors of
a configuration lie in `⟨p⟩ ⊕ H`, `p = m − a₀ − a₁ − a₂`, `H` a hyperbolic 4-space with the pairs
`(e1, f1)`, `(e2, f2)`, and their coordinates `ptL` lie on one of the 12 lines of the two rulings of
the quadric `x₁ y₁ + x₂ y₂ = 0` (`SRG88O5O11.Census.ruling`, `SRG88O5O11.Census.lines_cover`).

`hypOK` checks the hyperbolic pairs; `onLine` tests whether a vector is on a line.
-/

namespace SRG88K

/-- The dot product modulo 5. -/
def dot5L (a b : List Int) : Int := Int.emod (dotI a b) 5

/-- The difference of two lists. -/
def subL : List Int → List Int → List Int
  | x :: a, y :: b => Int.sub x y :: subL a b
  | _, _ => []

/-- The seven standard roots in doubled coordinates. -/
def prL (second : Bool) : List (List Int) :=
  [[-1, -1, -1, -1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    bif second then [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0]
    else [0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `p = m − a₀ − a₁ − a₂`. -/
def pL (m a0 a1 a2 : List Int) : List Int := subL (subL (subL m a0) a1) a2

/-- The coordinates `(⟨c, f1⟩, ⟨c, f2⟩, ⟨c, e1⟩, ⟨c, e2⟩)` modulo 5. -/
def ptL (e1 e2 f1 f2 c : List Int) : Int × Int × Int × Int :=
  (dot5L c f1, dot5L c f2, dot5L c e1, dot5L c e2)

/-- The six points of the projective line over `F₅`. -/
def dirL : List (Int × Int) := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)]

/-- `k` is in the left kernel of `[[x₁, x₂], [−y₂, y₁]]` modulo 5. -/
def leftL (k : Int × Int) (v : Int × Int × Int × Int) : Bool :=
  decide (Int.emod (k.1 * v.1 - k.2 * v.2.2.2) 5 = 0) &&
    decide (Int.emod (k.1 * v.2.1 + k.2 * v.2.2.1) 5 = 0)

/-- `k` is in the right kernel of `[[x₁, x₂], [−y₂, y₁]]` modulo 5. -/
def rightL (k : Int × Int) (v : Int × Int × Int × Int) : Bool :=
  decide (Int.emod (v.1 * k.1 + v.2.1 * k.2) 5 = 0) &&
    decide (Int.emod (-v.2.2.2 * k.1 + v.2.2.1 * k.2) 5 = 0)

/-- The 12 lines: the ruling (`false` left, `true` right) and the direction. -/
def lines : List (Bool × (Int × Int)) :=
  dirL.map (fun k => (false, k)) ++ dirL.map (fun k => (true, k))

/-- The point `v` is on the line. -/
def onLine (ln : Bool × (Int × Int)) (v : Int × Int × Int × Int) : Bool :=
  bif ln.1 then rightL ln.2 v else leftL ln.2 v

/-- A vector of 16 entries that is orthogonal modulo 5 to `p` and to the vectors of `gs`. -/
def orthOK (p : List Int) (gs : List (List Int)) (v : List Int) : Bool :=
  Nat.beq v.length 16 && (decide (dot5L p v = 0) && gs.all fun g => decide (dot5L g v = 0))

/-- **The check of the hyperbolic pairs** `(e1, f1)`, `(e2, f2)` for `m` and the fixed-vertex
vectors `a0, a1, a2`. -/
def hypOK (second : Bool) (m a0 a1 a2 e1 e2 f1 f2 : List Int) : Bool :=
  let p := pL m a0 a1 a2
  let gs := [a0, a1, a2] ++ prL second
  orthOK p gs e1 && (orthOK p gs e2 && (orthOK p gs f1 && (orthOK p gs f2 &&
    (decide (dot5L e1 e1 = 0) && (decide (dot5L e1 e2 = 0) && (decide (dot5L e2 e2 = 0) &&
    (decide (dot5L f1 f1 = 0) && (decide (dot5L f1 f2 = 0) && (decide (dot5L f2 f2 = 0) &&
    (decide (dot5L e1 f1 = 1) && (decide (dot5L e1 f2 = 0) && (decide (dot5L e2 f1 = 0) &&
      decide (dot5L e2 f2 = 1)))))))))))))

/-- The 16 doubled coordinates of the orbit vector `(k v₆, y)`. -/
def cand16 (c : Nat × Nat × List Int) : List Int :=
  [0, 0, 0, 0, 0, Int.ofNat (2 * c.1), Int.ofNat (2 * c.1), Int.neg (Int.ofNat (4 * c.1))] ++ c.2.2

end SRG88K
