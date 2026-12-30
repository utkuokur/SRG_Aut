import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-!
# The discriminant group of a lattice

For a bilinear form `B` on a rational vector space and a `ℤ`-submodule `M`, the dual is `M# =
B.dualSubmodule M`.  `Disc B M` is the quotient of `M#` by the part of `M` in it (`latticeInDual`;
this is all of `M` when `M` is integral), with the class map `classOf`.

* `classOf_zero_iff`, `classOf_eq_iff`: when two dual vectors have the same class.
* `quotient_killed`: if `k • M# ⊆ M`, then `k` kills `Disc B M`.
-/

namespace IntegralLattices.DiscriminantGroup

open LinearMap (BilinForm)

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (M : Submodule ℤ E)

/-- The copy of M inside its dual. When M is integral this is all of M,
not a smaller intersection. -/
def latticeInDual : Submodule ℤ (B.dualSubmodule M) :=
  M.comap (B.dualSubmodule M).subtype

abbrev Disc := (B.dualSubmodule M) ⧸ latticeInDual B M

def classOf : (B.dualSubmodule M) →ₗ[ℤ] Disc B M := (latticeInDual B M).mkQ

theorem classOf_zero_iff (x : B.dualSubmodule M) : classOf B M x = 0 ↔ x.val ∈ M :=
  Submodule.Quotient.mk_eq_zero _

theorem classOf_eq_iff (x y : B.dualSubmodule M) :
    classOf B M x = classOf B M y ↔ x.val-y.val ∈ M :=
  Submodule.Quotient.eq _

theorem quotient_killed (k : ℤ)
    (h : ∀ x ∈ B.dualSubmodule M, k • x ∈ M) (q : Disc B M) : k • q = 0 := by
  obtain ⟨x, rfl⟩ := (latticeInDual B M).mkQ_surjective q
  rw [← map_smul]
  exact (classOf_zero_iff B M (k • x)).mpr (h x.val x.property)

end General

end IntegralLattices.DiscriminantGroup
