import IntegralLattices.DiscriminantGroup
import IntegralLattices.LatticeDoubleDual
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finiteness for lattices which span the space

For a `ℤ`-submodule `M` of a rational vector space which spans it: every vector has a nonzero
integral multiple in `M` (`exists_integer_multiple_mem`), and a finitely generated submodule has
finite index over its intersection with `M` (`quotient_finite_of_full_span`).  If `M` is finitely
generated and the form is nondegenerate, the dual of `M` is finitely generated (`dual_fg`) and the
discriminant group is finite (`discriminant_finite`).
-/

namespace IntegralLattices.RationalLatticeFinite

open LinearMap (BilinForm)
open LatticeDoubleDual DiscriminantGroup

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Every rational vector has a nonzero integral multiple in a full lattice. -/
theorem exists_integer_multiple_mem (M : Submodule ℤ E)
    (hspan : Submodule.span ℚ (M : Set E) = ⊤) (x : E) :
    ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ M := by
  have hx : x ∈ Submodule.span ℚ (M : Set E) := hspan ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hx⟩ :=
    (IsLocalization.mem_span_iff (nonZeroDivisors ℤ) (S := ℚ)).mp hx
  have hyM : y ∈ M := by simpa only [Submodule.span_eq] using hy
  refine ⟨z.val, nonZeroDivisors.coe_ne_zero z, ?_⟩
  rw [hx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  have hz : (z.val : ℚ) * IsLocalization.mk' ℚ 1 z = 1 := by
    exact IsLocalization.mk'_spec' ℚ (1 : ℤ) z
  rw [hz, one_smul]
  exact hyM

/-- A finitely generated integer submodule has finite quotient by its
intersection with any full rational lattice. -/
theorem quotient_finite_of_full_span (M N : Submodule ℤ E)
    (hspan : Submodule.span ℚ (M : Set E) = ⊤) (hfg : N.FG) :
    Finite (N ⧸ M.comap N.subtype) := by
  let : Module.Finite ℤ N := Module.Finite.of_fg hfg
  let K := M.comap N.subtype
  let : Module.Finite ℤ (N ⧸ K) :=
    Module.Finite.of_surjective K.mkQ K.mkQ_surjective
  apply Module.finite_of_fg_torsion
  intro q
  obtain ⟨x, rfl⟩ := K.mkQ_surjective q
  obtain ⟨z, hz, hm⟩ := exists_integer_multiple_mem M hspan x.val
  refine ⟨⟨z, mem_nonZeroDivisors_iff_ne_zero.mpr hz⟩, ?_⟩
  change z • K.mkQ x = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero K).mpr hm

theorem dual_fg (B : BilinForm ℚ E) (hB : B.Nondegenerate)
    (M : Submodule ℤ E) (hfg : M.FG) (hspan : Submodule.span ℚ (M : Set E) = ⊤) :
    (B.dualSubmodule M).FG := by
  obtain ⟨n, b, hb⟩ := exists_rational_basis M hfg hspan
  rw [← hb, B.dualSubmodule_span_of_basis hB b]
  exact Submodule.fg_span (Set.finite_range _)

/-- The discriminant group of a finitely generated lattice which spans the space is finite, for a
nondegenerate form. -/
theorem discriminant_finite (B : BilinForm ℚ E) (hB : B.Nondegenerate)
    (M : Submodule ℤ E) (hfg : M.FG) (hspan : Submodule.span ℚ (M : Set E) = ⊤) :
    Finite (Disc B M) :=
  quotient_finite_of_full_span M (B.dualSubmodule M) hspan (dual_fg B hB M hfg hspan)

end IntegralLattices.RationalLatticeFinite
