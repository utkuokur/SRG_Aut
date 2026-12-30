import KovalSRG69.Venkov.Jacobi
import IntegralLattices.LatticeThetaModular
import IntegralLattices.LatticeThetaAnalytic

/-!
# The transformation law of `φ_{w₁} − φ_{w₂}`

For an integer Gram matrix `Mz` (positive definite, determinant 1) with integer inverse `P`
(`Mz P = 1`, `P` symmetric) and two directions `w₁, w₂` with `w₁ᵀPw₁ = w₂ᵀPw₂`, the series

  `dTheta τ = Σ_x ((w₁·x)² − (w₂·x)²) exp(πiτ xᵀMz x)`

satisfies `dTheta(−1/τ) = τ¹⁴ dTheta(τ)` in rank 24 (`dTheta_S`).  It is `poisson_second_diff` with
`c = −iτ`, after the substitution `y ↦ x = P y`, which carries the dual form `yᵀPy` to `xᵀMz x` and the
linear term `B_y = 2 w·(Py)` to `2 w·x`.
-/

open Complex Matrix UpperHalfPlane IntegralLattices.GaussianPoisson IntegralLattices.LatticeThetaAnalytic
  IntegralLattices.LatticeThetaModular
open scoped Real

namespace KovalSRG69.Venkov

variable {n : ℕ}

/-- The theta series weighted by `(w₁·x)² − (w₂·x)²`. -/
noncomputable def dTheta (Mz : Matrix (Fin n) (Fin n) ℤ) (w₁ w₂ : Fin n → ℝ) (τ : ℂ) : ℂ :=
  ∑' x : Fin n → ℤ, (lin w₁ x ^ 2 - lin w₂ x ^ 2) * cexp (π * Complex.I * τ * (normZ Mz x : ℂ))

theorem quad_intMat (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    quad (A.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℂ)) = (normZ A x : ℂ) := by
  simp only [quad, normZ, Matrix.map_apply]
  push_cast
  rfl

/-- `B_y = 2 w·(Py)` for the symmetric integer matrix `P`. -/
theorem blin_intMat (P : Matrix (Fin n) (Fin n) ℤ) (hPs : P.IsSymm) (w : Fin n → ℝ) (y : Fin n → ℤ) :
    blin (P.map (Int.cast : ℤ → ℝ)) w y = 2 * lin w (P *ᵥ y) := by
  have hs : ∀ i j, P i j = P j i := fun i j => hPs.apply j i
  simp only [blin, lin, Matrix.map_apply, mulVec, dotProduct, Finset.sum_add_distrib]
  push_cast
  have e1 : ∑ i, ∑ j, (y i : ℂ) * (P i j : ℂ) * w j = ∑ i, ∑ j, (w i : ℂ) * (P i j : ℂ) * y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs b a]; ring
  rw [e1, ← two_mul, Finset.mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The dual form: `yᵀPy = (Py)ᵀ Mz (Py)` when `Mz P = 1`. -/
theorem quad_dual (Mz P : Matrix (Fin n) (Fin n) ℤ) (hMP : Mz * P = 1) (y : Fin n → ℤ) :
    quad (P.map (Int.cast : ℤ → ℝ)) (fun i => (y i : ℂ)) = (normZ Mz (P *ᵥ y) : ℂ) := by
  rw [quad_intMat]
  congr 1
  rw [normZ, normZ, ← dotProduct_mulVec_eq, ← dotProduct_mulVec_eq, mulVec_mulVec, hMP, one_mulVec]
  exact dotProduct_comm _ _

theorem neg_I_pow_fourteen : (-Complex.I) ^ 14 = -1 := by
  have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, h2]
  norm_num

/-- **The transformation law** `dTheta(−1/τ) = τ¹⁴ dTheta(τ)`, for rank 24 and two directions of equal
dual norm. -/
theorem dTheta_S (Mz P : Matrix (Fin n) (Fin n) ℤ) (hM : (Mz.map (Int.cast : ℤ → ℚ)).PosDef)
    (hdet : Mz.det = 1) (hMP : Mz * P = 1) (hPs : P.IsSymm) (w₁ w₂ : Fin n → ℝ)
    (hw : quad (P.map (Int.cast : ℤ → ℝ)) (wC w₁) = quad (P.map (Int.cast : ℤ → ℝ)) (wC w₂))
    (hn : n = 2 * 12) (τ : ℍ) :
    dTheta Mz w₁ w₂ ((ModularGroup.S • τ : ℍ) : ℂ) = (τ : ℂ) ^ 14 * dTheta Mz w₁ w₂ τ := by
  set MR := Mz.map (Int.cast : ℤ → ℝ)
  have hpos : MR.PosDef := posDef_real Mz hM
  have hmul : (Mz * P).map (Int.cast : ℤ → ℝ) = MR * P.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have hinv : MR⁻¹ = P.map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← hmul, hMP]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have hdetR : MR.det = 1 := by rw [det_map_real, hdet, Int.cast_one]
  have hPu : IsUnit P.det := by
    have h := congrArg Matrix.det hMP
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_one] at h
    rw [h]
    exact isUnit_one
  set c : ℂ := -Complex.I * (τ : ℂ) with hc_def
  have hc0 : c ≠ 0 := neg_I_mul_ne_zero τ
  have h := poisson_second_diff hpos (c := c) (re_neg_I_mul τ) w₁ w₂ (by rw [hinv]; exact hw)
  -- the left side is `dTheta τ`
  have eL : ∑' x : Fin n → ℤ, (lin w₁ x ^ 2 - lin w₂ x ^ 2) * cexp (-π * c * quad MR (fun i => (x i : ℂ))) =
      dTheta Mz w₁ w₂ τ := by
    refine tsum_congr fun x => ?_
    rw [quad_intMat, hc_def]
    congr 2
    ring
  -- the right side is `4 dTheta(S τ)`, after `y ↦ P y`
  have eR : ∑' y : Fin n → ℤ, (blin MR⁻¹ w₁ y ^ 2 - blin MR⁻¹ w₂ y ^ 2) *
      cexp (-π / c * quad MR⁻¹ (fun i => (y i : ℂ))) =
      4 * dTheta Mz w₁ w₂ ((ModularGroup.S • τ : ℍ) : ℂ) := by
    rw [dTheta, ← tsum_mul_left]
    conv_rhs => rw [← (mulVecEquiv P hPu).tsum_eq]
    refine tsum_congr fun y => ?_
    rw [mulVecEquiv_apply, hinv, blin_intMat P hPs, blin_intMat P hPs, quad_dual Mz P hMP, hc_def,
      neg_pi_div_eq, coe_S_smul]
    ring
  rw [eL, eR, hdetR, Real.sqrt_one, Complex.ofReal_one, div_one, prefactor_eq hn] at h
  -- solve for `dTheta (S τ)`
  have hc14 : c ^ 14 = -(τ : ℂ) ^ 14 := by
    rw [hc_def, mul_pow, neg_I_pow_fourteen]
    ring
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (2 * π * Complex.I) ^ 2 = -(4 * (π : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hI] at h
  have e : (1 / c) ^ 12 * (π / c) ^ 2 = (π : ℂ) ^ 2 / c ^ 14 := by
    field_simp
  rw [e] at h
  field_simp at h
  rw [hc14] at h
  linear_combination -h

end KovalSRG69.Venkov
