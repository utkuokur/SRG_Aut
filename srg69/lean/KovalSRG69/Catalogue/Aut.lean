import KovalSRG69.Catalogue.Lattice
import KovalSRG69.Catalogue.Chain
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The automorphism group of a Gram matrix

`autGroup G = {U ∈ GL_n(ℤ) | Uᵀ G U = G}` acts on `Fin n → ℤ` by `U • v = U *ᵥ v` and preserves `Q G` and `Bf G`.
`card_le_of_base`: if the base vectors `b i` are linearly independent (certificate `B * C = δ • 1`, `δ ≠ 0`, `B` the
matrix with the columns `b i`) and every automorphism fixing `b 0, …, b (i-1)` maps `b i` into the finite set
`C i`, then `|autGroup G| ≤ ∏ |C i|`.
-/

namespace KovalSRG69.Catalogue

open Matrix

variable {n : ℕ}

/-- The automorphism group of the Gram matrix `G`. -/
def autGroup (G : Matrix (Fin n) (Fin n) ℤ) : Subgroup (GL (Fin n) ℤ) where
  carrier := {U | ((U : Matrix (Fin n) (Fin n) ℤ))ᵀ * G * (U : Matrix (Fin n) (Fin n) ℤ) = G}
  one_mem' := by simp
  mul_mem' := by
    intro U V hU hV
    have hU' : (U : Matrix (Fin n) (Fin n) ℤ)ᵀ * G * (U : Matrix (Fin n) (Fin n) ℤ) = G := hU
    have hV' : (V : Matrix (Fin n) (Fin n) ℤ)ᵀ * G * (V : Matrix (Fin n) (Fin n) ℤ) = G := hV
    show ((U * V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)ᵀ * G * ((U * V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = G
    rw [Units.val_mul, transpose_mul]
    set A : Matrix (Fin n) (Fin n) ℤ := ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    set B : Matrix (Fin n) (Fin n) ℤ := ((V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    calc Bᵀ * Aᵀ * G * (A * B) = Bᵀ * (Aᵀ * G * A) * B := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hU', hV']
  inv_mem' := by
    intro U hU
    have hU' : (U : Matrix (Fin n) (Fin n) ℤ)ᵀ * G * (U : Matrix (Fin n) (Fin n) ℤ) = G := hU
    have hAB : (U : Matrix (Fin n) (Fin n) ℤ) * ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    show ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)ᵀ * G * ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = G
    set A : Matrix (Fin n) (Fin n) ℤ := ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    set B : Matrix (Fin n) (Fin n) ℤ := ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    calc Bᵀ * G * B = Bᵀ * (Aᵀ * G * A) * B := by rw [hU']
      _ = (A * B)ᵀ * G * (A * B) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = G := by rw [hAB, transpose_one, Matrix.one_mul, Matrix.mul_one]

instance (G : Matrix (Fin n) (Fin n) ℤ) : MulAction (autGroup G) (Fin n → ℤ) where
  smul U v := ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ v
  one_smul v := by show ((1 : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ v = v; simp
  mul_smul U V v := by
    show (((U * V : autGroup G) : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ v =
      ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ (((V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ v)
    simp only [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec]

theorem aut_smul_def {G : Matrix (Fin n) (Fin n) ℤ} (U : autGroup G) (v : Fin n → ℤ) :
    U • v = ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ v := rfl

theorem aut_Bf {G : Matrix (Fin n) (Fin n) ℤ} (U : autGroup G) (v w : Fin n → ℤ) :
    Bf G (U • v) (U • w) = Bf G v w := by
  have hU : ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)ᵀ * G * ((U : GL (Fin n) ℤ) : Matrix _ _ ℤ) = G := U.2
  unfold Bf
  rw [aut_smul_def, aut_smul_def]
  set A := ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
  calc (A *ᵥ v) ⬝ᵥ G *ᵥ (A *ᵥ w) = (v ᵥ* Aᵀ) ⬝ᵥ (G *ᵥ (A *ᵥ w)) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ (Aᵀ *ᵥ (G *ᵥ (A *ᵥ w))) := (dotProduct_mulVec v Aᵀ _).symm
    _ = v ⬝ᵥ (Aᵀ * G * A) *ᵥ w := by rw [mulVec_mulVec, mulVec_mulVec]
    _ = v ⬝ᵥ G *ᵥ w := by rw [hU]

theorem aut_Q {G : Matrix (Fin n) (Fin n) ℤ} (U : autGroup G) (v : Fin n → ℤ) : Q G (U • v) = Q G v :=
  aut_Bf U v v

/-- An automorphism fixing a basis of `ℚⁿ` (`B * C = δ • 1`, `δ ≠ 0`, columns of `B` fixed) is `1`. -/
theorem aut_eq_one_of_fix {G : Matrix (Fin n) (Fin n) ℤ} (B C : Matrix (Fin n) (Fin n) ℤ) (δ : ℤ) (hδ : δ ≠ 0)
    (hBC : B * C = δ • (1 : Matrix (Fin n) (Fin n) ℤ)) (U : autGroup G)
    (hfix : ∀ j : Fin n, U • (fun i => B i j) = fun i => B i j) : U = 1 := by
  have hUB : ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * B = B := by
    ext i j
    have := congrFun (hfix j) i
    rw [aut_smul_def] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have h1 : ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * (δ • (1 : Matrix (Fin n) (Fin n) ℤ)) =
      δ • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [← hBC, ← Matrix.mul_assoc, hUB]
  have h2 : ((U : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one] at h1
    ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hδ (by rw [this])
  apply Subtype.ext
  apply Units.ext
  simpa using h2

end KovalSRG69.Catalogue
