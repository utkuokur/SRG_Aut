import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The roots of an integral lattice

`roots B L` is the set of vectors of norm 2 of `L`, and `Root B L` its type.  The reflection in a
root, `x ↦ x − B(r, x) r`, is an isometry which preserves an integral lattice and its roots
(`rootReflection_pairing`, `rootReflection_mem`, `rootReflection_root`; as a permutation of the
roots: `rootPermutation`).  For a positive definite form, the pairing of two roots is `−2, −1, 0, 1`
or `2` (`root_pairing_values`), with `2` only for equal and `−2` only for opposite roots
(`root_pairing_two_iff`, `root_pairing_neg_two_iff`).
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E)

def roots : Set E := {r | r ∈ L ∧ B r r = 2}
abbrev Root := ↥(roots B L)

theorem root_ne_zero (r : Root B L) : r.val ≠ 0 := by
  intro h
  have hn := r.property.2
  rw [h] at hn
  simp at hn

/-- Mathlib's reflection, with the norm-two normalization. -/
noncomputable def rootReflection (r : Root B L) : E ≃ₗ[ℚ] E :=
  Module.reflection (f := B r.val) r.property.2

theorem rootReflection_apply (r : Root B L) (x : E) :
    rootReflection B L r x = x - B r.val x • r.val := Module.reflection_apply _ _

theorem rootReflection_involutive (r : Root B L) :
    Function.Involutive (rootReflection B L r) := Module.involutive_reflection _

theorem rootReflection_pairing (hsym : B.IsSymm) (r : Root B L) (x y : E) :
    B (rootReflection B L r x) (rootReflection B L r y) = B x y := by
  rw [rootReflection_apply, rootReflection_apply]
  simp only [BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left,
    BilinForm.smul_right]
  rw [hsym.eq x r.val, r.property.2]
  ring

theorem rootReflection_mem (hint : L ≤ B.dualSubmodule L)
    (r : Root B L) (x : E) (hx : x ∈ L) : rootReflection B L r x ∈ L := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hint r.property.1 x hx)
  change (k : ℚ) = B r.val x at hk
  rw [rootReflection_apply, ← hk, Int.cast_smul_eq_zsmul]
  exact L.sub_mem hx (L.smul_mem k r.property.1)

theorem rootReflection_root (hsym : B.IsSymm) (hint : L ≤ B.dualSubmodule L)
    (r s : Root B L) : rootReflection B L r s.val ∈ roots B L :=
  ⟨rootReflection_mem B L hint r s.val s.property.1,
    (rootReflection_pairing B L hsym r s.val s.val).trans s.property.2⟩

noncomputable def rootPermutation (hsym : B.IsSymm) (hint : L ≤ B.dualSubmodule L)
    (r : Root B L) : Equiv.Perm (Root B L) :=
  (show Function.Involutive (fun s : Root B L =>
    (⟨rootReflection B L r s.val, rootReflection_root B L hsym hint r s⟩ : Root B L)) from
      fun s => Subtype.ext (rootReflection_involutive B L r s.val)).toPerm

theorem rootPermutation_apply (hsym : B.IsSymm) (hint : L ≤ B.dualSubmodule L)
    (r s : Root B L) : (rootPermutation B L hsym hint r s).val =
      s.val - B r.val s.val • r.val := rootReflection_apply B L r s.val

theorem root_pairing_integral (hint : L ≤ B.dualSubmodule L) (r s : Root B L) :
    ∃ k : ℤ, B r.val s.val = k := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hint r.property.1 s.val s.property.1)
  exact ⟨k, hk.symm⟩

theorem root_pairing_bounds (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (r s : Root B L) : -2 ≤ B r.val s.val ∧ B r.val s.val ≤ 2 := by
  have hp := hpos.nonneg (r.val+s.val)
  have hm := hpos.nonneg (r.val-s.val)
  change 0 ≤ B (r.val+s.val) (r.val+s.val) at hp
  change 0 ≤ B (r.val-s.val) (r.val-s.val) at hm
  simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.sub_left,
    BilinForm.sub_right, r.property.2, s.property.2, hsym.eq s.val r.val] at hp hm
  constructor <;> linarith

theorem root_pairing_values (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (hint : L ≤ B.dualSubmodule L) (r s : Root B L) :
    B r.val s.val = -2 ∨ B r.val s.val = -1 ∨ B r.val s.val = 0 ∨
      B r.val s.val = 1 ∨ B r.val s.val = 2 := by
  obtain ⟨k, hk⟩ := root_pairing_integral B L hint r s
  obtain ⟨hlo, hhi⟩ := root_pairing_bounds B L hsym hpos r s
  rw [hk] at hlo hhi ⊢
  have hklo : (-2 : ℤ) ≤ k := by exact_mod_cast hlo
  have hkhi : k ≤ (2 : ℤ) := by exact_mod_cast hhi
  interval_cases k <;> norm_num

theorem root_pairing_two_iff (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (r s : Root B L) : B r.val s.val = 2 ↔ r = s := by
  constructor
  · intro h
    have he : B (r.val-s.val) (r.val-s.val) = 0 := by
      simp only [BilinForm.sub_left, BilinForm.sub_right, r.property.2,
        s.property.2, hsym.eq s.val r.val, h]
      norm_num
    exact Subtype.ext (sub_eq_zero.mp (hpos.anisotropic _ he))
  · rintro rfl; exact r.property.2

theorem root_pairing_neg_two_iff (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (r s : Root B L) : B r.val s.val = -2 ↔ r.val = -s.val := by
  constructor
  · intro h
    have he : B (r.val+s.val) (r.val+s.val) = 0 := by
      simp only [BilinForm.add_left, BilinForm.add_right, r.property.2,
        s.property.2, hsym.eq s.val r.val, h]
      norm_num
    exact eq_neg_of_add_eq_zero_left (hpos.anisotropic _ he)
  · intro h; rw [h]; simpa using congrArg Neg.neg s.property.2

end IntegralLattices.IntegralLatticeRoots
