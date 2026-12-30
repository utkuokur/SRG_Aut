import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The root span, and dual membership by generators

* `rootSpan B L`: the rational span of the vectors of norm 2 of `L`.
* `mem_dual_of_generators`: a vector with integral pairings with a generating set lies in the dual
  of the span.
-/

namespace IntegralLattices.RootSaturation

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
variable (B : BilinForm ℚ E) (L : Submodule ℤ E)

/-- The rational span of ALL squared-length-two lattice vectors. -/
def rootSpan : Submodule ℚ E :=
  Submodule.span ℚ {r | r ∈ L ∧ B r r = 2}

/-- Integer pairings with a generating set suffice for membership in
mathlib's dual submodule. -/
theorem mem_dual_of_generators (S : Set E) (x : E)
    (hpair : ∀ y ∈ S, ∃ n : ℤ, B x y = n) :
    x ∈ B.dualSubmodule (Submodule.span ℤ S) := by
  let N : Submodule ℤ E := (1 : Submodule ℤ ℚ).comap ((B x).restrictScalars ℤ)
  have hle : Submodule.span ℤ S ≤ N := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨n, hn⟩ := hpair y hy
    exact Submodule.mem_one.mpr ⟨n, hn.symm⟩
  exact fun y hy => hle hy

end IntegralLattices.RootSaturation
