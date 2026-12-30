import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The dual of the dual of a lattice

* `exists_rational_basis`: a finitely generated `ℤ`-submodule of a rational vector space which spans
  the space is the `ℤ`-span of a basis of the space.
* `dual_dual_eq`: for such a lattice `M` and a nondegenerate symmetric form, `M## = M`.
* `nondegenerate_of_posDef`: a positive definite form is nondegenerate.
-/

namespace IntegralLattices.LatticeDoubleDual

open LinearMap (BilinForm)

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- A positive definite form is nondegenerate. -/
theorem nondegenerate_of_posDef (B : BilinForm ℚ E) (hpos : B.toQuadraticMap.PosDef) :
    B.Nondegenerate := by
  constructor
  · intro x hx; by_contra hn; exact (ne_of_gt (hpos x hn)) (hx x)
  · intro x hx; by_contra hn; exact (ne_of_gt (hpos x hn)) (hx x)

/-- A finite full integer lattice is the integer span of a rational
basis. No topological lattice or discreteness hypothesis is needed. -/
theorem exists_rational_basis (M : Submodule ℤ E) (hfg : M.FG)
    (hspan : Submodule.span ℚ (M : Set E) = ⊤) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ E),
      Submodule.span ℤ (Set.range b) = M := by
  classical
  let : Module.Finite ℤ M := Module.Finite.of_fg hfg
  let : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℚ
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  let v : Fin n → E := fun i => (b i).val
  have hz : Submodule.span ℤ (Set.range v) = M := by
    change Submodule.span ℤ (Set.range (M.subtype ∘ b)) = M
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact M.range_subtype
  have hli : LinearIndependent ℚ v :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' M.subtype (Submodule.ker_subtype M))
  have hq : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [← Submodule.span_span_of_tower ℤ ℚ, hz, hspan]
  refine ⟨n, Module.Basis.mk hli (by rw [hq]), ?_⟩
  simpa only [Module.Basis.coe_mk] using hz

/-- The double-dual theorem for an arbitrary finitely generated full
integer lattice, via mathlib's basis theorem. -/
theorem dual_dual_eq (B : BilinForm ℚ E) (hsym : B.IsSymm)
    (hB : B.Nondegenerate) (M : Submodule ℤ E) (hfg : M.FG)
    (hspan : Submodule.span ℚ (M : Set E) = ⊤) :
    B.dualSubmodule (B.dualSubmodule M) = M := by
  obtain ⟨n, b, hb⟩ := exists_rational_basis M hfg hspan
  rw [← hb]
  exact B.dualSubmodule_dualSubmodule_of_basis hB hsym b

end General

end IntegralLattices.LatticeDoubleDual
