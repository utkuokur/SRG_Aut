import IntegralLattices.OrthogonalEvenSublattice
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Data.ZMod.Basic

/-!
# The discriminant group of a lattice with an orthogonal basis

For a lattice `L` with an orthogonal basis of norms `2 w₁, …, 2 w_n`
(`OrthogonalEvenSublattice.OrthogonalModel`): a dual vector has the coordinates `aᵢ / 2wᵢ` with
integers `aᵢ` (`numerator`), and `x ↦ (aᵢ mod 2wᵢ)ᵢ` is a surjection of the dual onto `∏ ℤ/2wᵢ` with
kernel `L` (`residueMap_surjective`, `residueMap_ker`).  So the discriminant group is `∏ ℤ/2wᵢ`
(`discriminantEquiv`).
-/

namespace IntegralLattices.OrthogonalDiscriminant

open LinearMap (BilinForm)
open OrthogonalEvenSublattice DiscriminantGroup
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (M : Submodule ℤ E) {n : ℕ} (d : OrthogonalModel B M n)

abbrev Residues := (i : Fin n) → ZMod (2*d.weight i)

instance modulus_neZero (i : Fin n) : NeZero (2*d.weight i) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (d.positive i))⟩

local notation "L" => basisLattice d.basis
local notation "U" => B.dualSubmodule L

theorem weight_ne_zero (i : Fin n) : (d.weight i : ℚ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (d.positive i)

theorem lattice_coordinate_iff (x : E) :
    x ∈ L ↔ ∀ i, ∃ k : ℤ, (k : ℚ) = d.basis.repr x i := by
  exact d.basis.mem_span_iff_repr_mem ℤ x

noncomputable def numerator (x : U) (i : Fin n) : ℤ :=
  Classical.choose ((model_dual_coordinate_iff B M d x.val).mp x.property i)

theorem numerator_cast (x : U) (i : Fin n) :
    (numerator B M d x i : ℚ) = 2*(d.weight i : ℚ)*d.basis.repr x.val i :=
  (Classical.choose_spec ((model_dual_coordinate_iff B M d x.val).mp x.property i)).symm

noncomputable def numeratorLinear (i : Fin n) : U →ₗ[ℤ] ℤ where
  toFun x := numerator B M d x i
  map_add' x y := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [numerator_cast, numerator_cast, numerator_cast]
    simp only [Submodule.coe_add, map_add, Finsupp.add_apply]
    ring
  map_smul' k x := by
    apply Int.cast_injective (α := ℚ)
    change (numerator B M d (k • x) i : ℚ) = ((k * numerator B M d x i : ℤ) : ℚ)
    push_cast
    rw [numerator_cast, numerator_cast]
    simp only [Submodule.coe_smul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
    ring

noncomputable def residueMap : U →ₗ[ℤ] Residues B M d :=
  LinearMap.pi fun i => ((Int.castAddHom (ZMod (2*d.weight i))).toIntLinearMap).comp
    (numeratorLinear B M d i)

theorem residueMap_apply (x : U) (i : Fin n) :
    residueMap B M d x i = (numerator B M d x i : ZMod (2*d.weight i)) := rfl

/-- A canonical dual representative for a tuple of residues. This is a
set-theoretic section, not an additive lift into the rational space. -/
noncomputable def sectionVector (a : Residues B M d) : E :=
  ∑ i, (((a i).val : ℚ) / (2*(d.weight i : ℚ))) • d.basis i

theorem sectionVector_repr (a : Residues B M d) (i : Fin n) :
    d.basis.repr (sectionVector B M d a) i = ((a i).val : ℚ)/(2*(d.weight i : ℚ)) := by
  simp [sectionVector, map_sum, map_smul, d.basis.repr_self, Finsupp.single_apply]

theorem sectionVector_mem_dual (a : Residues B M d) : sectionVector B M d a ∈ U := by
  rw [model_dual_coordinate_iff B M d]
  intro i
  refine ⟨(a i).val, ?_⟩
  rw [sectionVector_repr]
  push_cast
  field_simp [weight_ne_zero B M d i]

noncomputable def sectionDual (a : Residues B M d) : U :=
  ⟨sectionVector B M d a, sectionVector_mem_dual B M d a⟩

theorem numerator_section (a : Residues B M d) (i : Fin n) :
    numerator B M d (sectionDual B M d a) i = (a i).val := by
  apply Int.cast_injective (α := ℚ)
  rw [numerator_cast]
  change 2*(d.weight i : ℚ)*d.basis.repr (sectionVector B M d a) i = _
  rw [sectionVector_repr]
  push_cast
  field_simp [weight_ne_zero B M d i]

theorem residueMap_section (a : Residues B M d) :
    residueMap B M d (sectionDual B M d a) = a := by
  funext i
  rw [residueMap_apply, numerator_section]
  simp

theorem residueMap_surjective : Function.Surjective (residueMap B M d) :=
  fun a => ⟨sectionDual B M d a, residueMap_section B M d a⟩

theorem residueMap_zero_iff (x : U) : residueMap B M d x = 0 ↔ x.val ∈ L := by
  rw [lattice_coordinate_iff B M d]
  constructor
  · intro hx i
    have hz : (numerator B M d x i : ZMod (2*d.weight i)) = 0 := congrFun hx i
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, ?_⟩
    have hc : (numerator B M d x i : ℚ) = 2*(d.weight i : ℚ)*(k : ℚ) := by
      exact_mod_cast hk
    rw [numerator_cast] at hc
    exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) (weight_ne_zero B M d i)) hc).symm
  · intro hx
    funext i
    rw [residueMap_apply]
    obtain ⟨k, hk⟩ := hx i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨k, ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [numerator_cast]
    push_cast
    rw [hk]

theorem residueMap_ker : (residueMap B M d).ker = latticeInDual B L := by
  ext x
  exact residueMap_zero_iff B M d x

noncomputable def discriminantEquiv : Disc B L ≃ₗ[ℤ] Residues B M d :=
  (Submodule.quotEquivOfEq (latticeInDual B L) (residueMap B M d).ker
    (residueMap_ker B M d).symm).trans
      ((residueMap B M d).quotKerEquivOfSurjective (residueMap_surjective B M d))

theorem discriminantEquiv_classOf (x : U) :
    discriminantEquiv B M d (classOf B L x) = residueMap B M d x := rfl

theorem discriminantEquiv_symm_apply (a : Residues B M d) :
    (discriminantEquiv B M d).symm a = classOf B L (sectionDual B M d a) := by
  apply (discriminantEquiv B M d).injective
  rw [LinearEquiv.apply_symm_apply, discriminantEquiv_classOf, residueMap_section]

end IntegralLattices.OrthogonalDiscriminant
