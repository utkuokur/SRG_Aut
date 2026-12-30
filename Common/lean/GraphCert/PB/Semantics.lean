import GraphCert.PB.Syntax

/-!
# Pseudo-Boolean constraints: what "unsatisfiable" means

`PBUnsat L`: no assignment `a : ℕ → Bool` of the variables `x_1, x_2, …` satisfies every constraint of the list
`L`.  This is the one definition behind every CakePB certificate of the two projects: a hypothesis of a main
theorem is `PBUnsat L` for a list `L` that Lean defines, and CakePB verified "unsatisfiable" for the text
`serialize L` (`GraphCert/PB/Syntax.lean`) that Lean prints.

Only the five definitions are here; agreement with a definition not ours: `OpbSpec.lean`.
-/

namespace GraphCert
namespace PB

/-- The value of the literal `l` for the assignment `a`: `v > 0` is the variable `x_v`, `-v` its negation. -/
def litSat (a : Nat → Bool) (l : Int) : Bool := if l < 0 then !a l.natAbs else a l.natAbs

/-- The value of the left side `Σ w·[lit]` for the assignment `a`. -/
def literalSum (a : Nat → Bool) : List SignedTerm → Int
  | [] => 0
  | t :: ts => (if litSat a t.literal then t.weight else 0) + literalSum a ts

/-- The assignment satisfies the constraint. -/
def pbSat (a : Nat → Bool) (c : PBConstraint) : Prop :=
  if c.equal then literalSum a c.terms = c.bound else c.bound ≤ literalSum a c.terms

/-- The assignment satisfies every constraint of the list. -/
def PBSat (a : Nat → Bool) (L : List PBConstraint) : Prop := ∀ c ∈ L, pbSat a c

/-- **The formula is unsatisfiable**: no assignment satisfies every constraint. -/
def PBUnsat (L : List PBConstraint) : Prop := ∀ a, ¬ PBSat a L

end PB
end GraphCert
