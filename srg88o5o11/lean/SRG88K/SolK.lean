import SRG88K.InstK

/-!
# The instance of a piece with the listed solutions excluded

`fullInst inst sols` is the instance `inst` with one clause per listed solution (a list of 17
positions) that excludes it.  It is printed with `opb` and refuted by the certified solver; the
refutation is checked by CakePB.  What follows from the
unsatisfiability: `SRG88O5O11.Census.config_sol`.
-/

namespace SRG88K

/-- The instance with one clause per listed solution that excludes it. -/
def fullInst (inst : List PBC) (sols : List (List Nat)) : List PBC := inst ++ sols.map exclude

/-- The list is strictly increasing. -/
def incL : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.blt a b && incL (b :: l)

/-- A listed solution: 17 positions, strictly increasing. -/
def solOK (s : List Nat) : Bool := Nat.beq s.length 17 && incL s

end SRG88K
