import SRG88K.PieceK
import GraphCert.PB.Syntax

/-!
# The pseudo-Boolean instance of a piece of the census

A piece is a list `pc` of candidates `(norm, vector)` (16 doubled coordinates).  A census
configuration selects 17 of them (variables `x_j ∈ {0, 1}`, `j` the position in `pc`).
`mkInst m as tests pc` is the list of linear constraints over these variables:

* six selected candidates have norm 30 and eleven have norm 40;
* the frame identity for every test vector `b`:
  `Σ x_j ⟨c_j, b⟩² = 45 ⟨b, b⟩ + 50 (⟨m, b⟩/2)² − 5 Σ ⟨a_i, b⟩²`;
* the sum: `Σ x_j c_j = 16 m − a₀ − a₁ − a₂`, coordinate by coordinate;
* two candidates whose inner product is not one of `0, 5, …, 25` are not both selected.

Soundness: `SRG88O5O11.Census.mkInst_sound`.  `toPB` gives an instance in the shared form of the repository
(`GraphCert/PB/Syntax.lean`), in which the certificates are stated, and `opb` prints it with the shared
printer, for the certified solver and the verified checker.
-/

namespace SRG88K

/-- A linear constraint over 0/1 variables: `Σ coefficient · x_variable = rhs` (or `≥ rhs`). -/
structure PBC where
  terms : List (Int × Nat)
  eq : Bool
  rhs : Int

/-- The left side of a constraint for an assignment (variables beyond the list are 0). -/
def lhsPB : List (Int × Nat) → List Bool → Int
  | [], _ => 0
  | (c, v) :: l, x => Int.add (bif x.getD v false then c else 0) (lhsPB l x)

/-- The constraint holds for the assignment. -/
def PBC.holds (c : PBC) (x : List Bool) : Bool :=
  bif c.eq then decide (lhsPB c.terms x = c.rhs) else decide (c.rhs ≤ lhsPB c.terms x)

/-- The inner product of two lattice vectors (a quarter of the dot product of the doubled
coordinates). -/
def ipL (a b : List Int) : Int := Int.ediv (dotI a b) 4

/-- The terms `f (pc_j) · x_j`. -/
def termsOf (pc : List (Nat × List Int)) (f : Nat × List Int → Int) : List (Int × Nat) :=
  (List.range pc.length).map fun j => (f (pc.getD j (0, [])), j)

/-- The right side of the frame identity for the test vector `b`. -/
def frameRhs (m : List Int) (as : List (List Int)) (b : List Int) : Int :=
  45 * ipL b b + 50 * (Int.ediv (ipL m b) 2 * Int.ediv (ipL m b) 2) -
    5 * sumI (as.map fun a => ipL a b * ipL a b)

/-- The right side of the sum, coordinate `j`. -/
def sumRhs (m : List Int) (as : List (List Int)) (j : Nat) : Int :=
  16 * m.getD j 0 - sumI (as.map fun a => a.getD j 0)

/-- The inner products allowed between two different orbit vectors. -/
def allowedIP (d : Int) : Bool :=
  decide (d = 0) || decide (d = 5) || decide (d = 10) || decide (d = 15) || decide (d = 20) ||
    decide (d = 25)

/-- The pairs of positions `i < j` of candidates that cannot both be selected. -/
def conflicts (pc : List (Nat × List Int)) : List (Nat × Nat) :=
  (List.range pc.length).flatMap fun i => ((List.range pc.length).filter fun j =>
    decide (i < j) && !allowedIP (ipL (pc.getD i (0, [])).2 (pc.getD j (0, [])).2)).map fun j =>
      (i, j)

/-- **The instance of a piece.** -/
def mkInst (m : List Int) (as : List (List Int)) (tests : List (List Int))
    (pc : List (Nat × List Int)) : List PBC :=
  [⟨termsOf pc fun c => bif Nat.beq c.1 30 then 1 else 0, true, 6⟩,
    ⟨termsOf pc fun c => bif Nat.beq c.1 40 then 1 else 0, true, 11⟩] ++
  (tests.map fun b => ⟨termsOf pc fun c => ipL c.2 b * ipL c.2 b, true, frameRhs m as b⟩) ++
  ((List.range 16).map fun j => ⟨termsOf pc fun c => c.2.getD j 0, true, sumRhs m as j⟩) ++
  ((conflicts pc).map fun p => ⟨[(-1, p.1), (-1, p.2)], false, -1⟩)

/-- A test vector: a lattice vector orthogonal to the seven standard roots. -/
def testOK (second : Bool) (b : List Int) : Bool :=
  Nat.beq b.length 16 && (isLatL (b.take 8) && (isLatL (b.drop 8) &&
    (prL second).all fun r => decide (dotI b r = 0)))

/-- The clause that excludes the solution given by the positions `s`. -/
def exclude (s : List Nat) : PBC := ⟨s.map fun j => (-1, j), false, 1 - Int.ofNat s.length⟩

/-- The sum of the positive coefficients: the largest value of the left side. -/
def sumPos : List (Int × Nat) → Int
  | [] => 0
  | (c, _) :: l => Int.add (bif decide (0 < c) then c else 0) (sumPos l)

/-- The sum of the negative coefficients: the smallest value of the left side. -/
def sumNeg : List (Int × Nat) → Int
  | [] => 0
  | (c, _) :: l => Int.add (bif decide (c < 0) then c else 0) (sumNeg l)

/-- The constraint cannot hold: its right side is larger than the largest value of the left side
(or, for an equation, smaller than the smallest). -/
def boundsBad (c : PBC) : Bool :=
  decide (sumPos c.terms < c.rhs) || (c.eq && decide (c.rhs < sumNeg c.terms))

/-! ### In the shared form, and the text -/

/-- The constraint in the shared form of the repository (`GraphCert.PB.PBConstraint`): the variable number `v`
(counted from 0) is the literal `v + 1`, and terms with the coefficient 0 are left out. -/
def PBC.toPB (c : PBC) : GraphCert.PB.PBConstraint :=
  ⟨(c.terms.filter fun t => t.1 != 0).map fun t => ⟨Int.ofNat (t.2 + 1), t.1⟩, c.eq, c.rhs⟩

/-- An instance in the shared form.  The certificates of this project are `GraphCert.PB.PBUnsat (toPB cs)`. -/
def toPB (cs : List PBC) : List GraphCert.PB.PBConstraint := cs.map PBC.toPB

/-- An instance with `n` variables in the OPB format: the shared printer applied to the shared form. -/
def opb (n : Nat) (cs : List PBC) : String := GraphCert.PB.serializeWith n (toPB cs)

end SRG88K
