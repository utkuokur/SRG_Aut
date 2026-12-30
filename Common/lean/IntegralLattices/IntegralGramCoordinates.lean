import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Integer coordinates on the span of a rationally independent family.
These statements describe its integer span, not an ambient lattice. -/

namespace IntegralLattices.IntegralGramCoordinates

open LinearMap (BilinForm)
open scoped BigOperators

variable {E ι : Type*} [AddCommGroup E] [Module ℚ E] [Fintype ι]

/-- The integral coordinate pairing associated to a rational Gram matrix. -/
def pairing (C : Matrix ι ι ℚ) (x y : ι → ℤ) : ℚ :=
  ∑ i, ∑ j, (x i : ℚ) * (y j : ℚ) * C i j

/-- Coordinates give the entire integer span, with no saturation assumption. -/
noncomputable def coordinates (v : ι → E) (hi : LinearIndependent ℚ v) :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range v) :=
  (Module.Basis.span (hi.restrict_scalars' ℤ)).equivFun.symm

theorem coordinates_apply (v : ι → E) (hi : LinearIndependent ℚ v) (x : ι → ℤ) :
    (coordinates v hi x : E) = ∑ i, x i • v i := by
  classical
  simp [coordinates, Module.Basis.equivFun_symm_apply]

theorem pairing_sum (B : BilinForm ℚ E) (v : ι → E) (x y : ι → ℤ) :
    B (∑ i, x i • v i) (∑ j, y j • v j) =
      pairing (fun i j => B (v i) (v j)) x y := by
  classical
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    zsmul_eq_mul, pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  ring

theorem coordinates_pairing (B : BilinForm ℚ E) (v : ι → E)
    (hi : LinearIndependent ℚ v) (x y : ι → ℤ) :
    B (coordinates v hi x : E) (coordinates v hi y : E) =
      pairing (fun i j => B (v i) (v j)) x y := by
  rw [coordinates_apply, coordinates_apply]
  exact pairing_sum B v x y

/-- A coordinate model with an exact Gram pairing and surjective integer coordinates. -/
def HasModel (B : BilinForm ℚ E) (L : Submodule ℤ E) (C : Matrix ι ι ℚ) : Prop :=
  ∃ e : (ι → ℤ) ≃ₗ[ℤ] L, ∀ x y, B (e x : E) (e y : E) = pairing C x y

theorem span_hasModel (B : BilinForm ℚ E) (v : ι → E)
    (hi : LinearIndependent ℚ v) :
    HasModel B (Submodule.span ℤ (Set.range v)) (fun i j => B (v i) (v j)) :=
  ⟨coordinates v hi, coordinates_pairing B v hi⟩

end IntegralLattices.IntegralGramCoordinates
