import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# A joint Cauchy–Schwarz bound from a projection certificate

Let `F` be an integer `K × n` matrix, `M` a `K × K` matrix and `D > 0` such that
`E = D · 1 − Fᵀ M F` satisfies `Eᵀ E = D · E` (so `E / D` is the orthogonal projection on the kernel
of `F`).  Then for every integer vector `y`

  `(F y)ᵀ M (F y) ≤ D |y|²`,

because `D (D |y|² − (F y)ᵀ M (F y)) = |E y|²` (`joint_matrix`).
-/

namespace SRG88O5O11

open Matrix

theorem joint_matrix {K n : ℕ} (F : Matrix (Fin K) (Fin n) ℤ) (M : Matrix (Fin K) (Fin K) ℤ)
    (D : ℤ) (hD : 0 < D) (E : Matrix (Fin n) (Fin n) ℤ)
    (hE : E = D • (1 : Matrix (Fin n) (Fin n) ℤ) - Fᵀ * M * F) (hEE : Eᵀ * E = D • E)
    (y : Fin n → ℤ) : (F *ᵥ y) ⬝ᵥ (M *ᵥ (F *ᵥ y)) ≤ D * (y ⬝ᵥ y) := by
  have h1 : y ⬝ᵥ (E *ᵥ y) = D * (y ⬝ᵥ y) - (F *ᵥ y) ⬝ᵥ (M *ᵥ (F *ᵥ y)) := by
    rw [hE, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have h2 : D * (y ⬝ᵥ (E *ᵥ y)) = (E *ᵥ y) ⬝ᵥ (E *ᵥ y) := by
    have h : y ⬝ᵥ ((Eᵀ * E) *ᵥ y) = (E *ᵥ y) ⬝ᵥ (E *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Eᵀ (E *ᵥ y), Matrix.vecMul_transpose]
    rw [← h, hEE, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : 0 ≤ (E *ᵥ y) ⬝ᵥ (E *ᵥ y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith

end SRG88O5O11
