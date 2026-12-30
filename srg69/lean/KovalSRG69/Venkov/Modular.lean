import KovalSRG69.Venkov.Transform
import KovalSRG69.Venkov.Weighted
import IntegralLattices.LatticeThetaExp
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# `φ_{w₁} − φ_{w₂}` is a cusp form of weight 14, hence zero

For an even unimodular integer Gram matrix `Mz` of rank 24 with integer inverse `P`, and two
directions `w₁, w₂` of equal dual norm, the series `dSeries = Σ_x ((w₁·x)² − (w₂·x)²) q^{xᵀMz x/2}`
is holomorphic on `ℍ`, bounded at `i∞`, invariant under `T` and, by `dTheta_S`, under `S` in weight
14: a modular form of weight 14 for `SL₂(ℤ)` (`dForm`).  Its constant coefficient is the weight of
`x = 0`, which is 0, so it is a cusp form, `Δ` times a modular form of weight 2, which is 0.  Hence
all its `q`-expansion coefficients vanish; the first one is `Σ_{xᵀMz x = 2} ((w₁·x)² − (w₂·x)²)`
(`coeff_one_eq_zero`).
-/

open Complex Matrix UpperHalfPlane ModularForm IntegralLattices.GaussianPoisson
  IntegralLattices.LatticeThetaAnalytic IntegralLattices.LatticeThetaModular
open scoped Real Manifold MatrixGroups

namespace KovalSRG69.Venkov

variable {n : ℕ}

/-- The weights `(w₁·x)² − (w₂·x)²`. -/
noncomputable def dWeight (w₁ w₂ : Fin n → ℝ) (x : Fin n → ℤ) : ℂ := lin w₁ x ^ 2 - lin w₂ x ^ 2

/-- `φ_{w₁} − φ_{w₂}` on `ℍ`, as a weighted theta series. -/
noncomputable def dSeries (Mz : Matrix (Fin n) (Fin n) ℤ) (w₁ w₂ : Fin n → ℝ) : ℍ → ℂ :=
  wSeries (halfNorm Mz) (dWeight w₁ w₂)

/-- Its extension to `ℂ`. -/
noncomputable def dSeriesC (Mz : Matrix (Fin n) (Fin n) ℤ) (w₁ w₂ : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑' x : Fin n → ℤ, dWeight w₁ w₂ x * Function.Periodic.qParam 1 z ^ halfNorm Mz x

variable {Mz : Matrix (Fin n) (Fin n) ℤ} (hM : (Mz.map (Int.cast : ℤ → ℚ)).PosDef)
  (heven : ∀ i, Even (Mz i i)) (w₁ w₂ : Fin n → ℝ)

include hM heven in
theorem dSeries_eq (τ : ℍ) : dSeries Mz w₁ w₂ τ = dTheta Mz w₁ w₂ τ := by
  refine tsum_congr fun x => ?_
  rw [qParam_pow_halfNorm Mz hM heven x τ]
  rfl

theorem norm_lin_sq_le (w : Fin n → ℝ) (x : Fin n → ℤ) :
    ‖lin w x ^ 2‖ ≤ Real.exp (2 * |∑ i, w i * (x i : ℝ)|) := by
  rw [norm_pow, lin_eq, Complex.norm_real, Real.norm_eq_abs]
  have h := sq_le_exp |∑ i, w i * (x i : ℝ)| (abs_nonneg _)
  nlinarith [abs_nonneg (∑ i, w i * (x i : ℝ))]

theorem quadR_intMat (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    quadR (A.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℝ)) = (normZ A x : ℝ) := by
  simp only [quadR, normZ, Matrix.map_apply]
  push_cast
  rfl

include hM heven in
/-- A summable majorant of the terms, uniform on `{z | δ ≤ im z}`. -/
theorem exists_dMajorant {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧ ∀ (x : Fin n → ℤ) (z : ℂ), δ ≤ z.im →
      ‖dWeight w₁ w₂ x * Function.Periodic.qParam 1 z ^ halfNorm Mz x‖ ≤ u x := by
  have hpos := posDef_real Mz hM
  refine ⟨fun x => Real.exp (-π * δ * quadR (Mz.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℝ)) +
      2 * |∑ i, w₁ i * (x i : ℝ)|) +
      Real.exp (-π * δ * quadR (Mz.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℝ)) +
        2 * |∑ i, w₂ i * (x i : ℝ)|),
    (summable_exp_abs hpos hδ w₁ 2).add (summable_exp_abs hpos hδ w₂ 2), fun x z hz => ?_⟩
  dsimp only
  rw [norm_mul, norm_theta_term Mz hM heven x z, quadR_intMat]
  have hN : (0 : ℝ) ≤ normZ Mz x := by exact_mod_cast normZ_nonneg Mz hM x
  have hq : Real.exp (-(π * z.im) * normZ Mz x) ≤ Real.exp (-π * δ * normZ Mz x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hN) (sub_nonneg.2 hz)]
  have ha : ‖dWeight w₁ w₂ x‖ ≤
      Real.exp (2 * |∑ i, w₁ i * (x i : ℝ)|) + Real.exp (2 * |∑ i, w₂ i * (x i : ℝ)|) :=
    (norm_sub_le _ _).trans (add_le_add (norm_lin_sq_le w₁ x) (norm_lin_sq_le w₂ x))
  calc ‖dWeight w₁ w₂ x‖ * Real.exp (-(π * z.im) * normZ Mz x)
      ≤ (Real.exp (2 * |∑ i, w₁ i * (x i : ℝ)|) + Real.exp (2 * |∑ i, w₂ i * (x i : ℝ)|)) *
          Real.exp (-π * δ * normZ Mz x) := mul_le_mul ha hq (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        ring_nf

include hM heven in
theorem dSeriesC_differentiableOn {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (dSeriesC Mz w₁ w₂) {z : ℂ | δ < z.im} := by
  obtain ⟨u, hu, hle⟩ := exists_dMajorant hM heven w₁ w₂ hδ
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun x z => dWeight w₁ w₂ x * Function.Periodic.qParam 1 z ^ halfNorm Mz x) hu (fun x => ?_)
    (isOpen_lt continuous_const Complex.continuous_im) fun x z hz => hle x z (le_of_lt hz)
  exact ((Function.Periodic.differentiable_qParam.pow _).const_mul _).differentiableOn

theorem dSeries_comp_ofComplex_eq {z : ℂ} (hz : 0 < z.im) :
    (dSeries Mz w₁ w₂ ∘ ofComplex) z = dSeriesC Mz w₁ w₂ z := by
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, dSeries, wSeries, dSeriesC, coe_mk]

include hM heven in
/-- Holomorphy on `ℍ`. -/
theorem dSeries_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (dSeries Mz w₁ w₂) := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hδ : 0 < τ.im / 2 := by
    have := τ.im_pos
    positivity
  have hU : IsOpen {z : ℂ | τ.im / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ {z : ℂ | τ.im / 2 < z.im} := by
    show τ.im / 2 < (τ : ℂ).im
    rw [coe_im]
    linarith [τ.im_pos]
  refine ((dSeriesC_differentiableOn hM heven w₁ w₂ hδ).congr fun z hz => ?_).differentiableAt
    (hU.mem_nhds hτ)
  exact dSeries_comp_ofComplex_eq w₁ w₂ (lt_trans hδ hz)

include hM heven in
/-- Boundedness at `i∞`. -/
theorem dSeries_bounded : IsBoundedAtImInfty (dSeries Mz w₁ w₂) := by
  obtain ⟨u, hu, hle⟩ := exists_dMajorant hM heven w₁ w₂ one_pos
  rw [isBoundedAtImInfty_iff]
  exact ⟨∑' x, u x, 1, fun τ hτ => tsum_of_norm_bounded hu.hasSum fun x => hle x τ hτ⟩

theorem dSeries_periodic : Function.Periodic (dSeries Mz w₁ w₂ ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw,
      dSeries, wSeries, coe_mk, IntegralLattices.ThetaRegrouping.qParam_one_add_one]
  · have hw' : w.im ≤ 0 := not_lt.1 hw
    have hw1 : (w + 1).im ≤ 0 := by simpa using hw'
    simp only [Function.comp_apply, ofComplex_apply_eq_of_im_nonpos hw1 hw']

theorem dSeries_slash_T (k : ℤ) : (dSeries Mz w₁ w₂) ∣[k] ModularGroup.T = dSeries Mz w₁ w₂ := by
  ext τ
  rw [SL_slash_apply, modular_T_smul, denom_T, _root_.one_zpow, mul_one]
  simp only [dSeries, wSeries, coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ),
    IntegralLattices.ThetaRegrouping.qParam_one_add_one]

include hM heven in
theorem dSeries_slash_S (P : Matrix (Fin n) (Fin n) ℤ) (hdet : Mz.det = 1) (hMP : Mz * P = 1)
    (hPs : P.IsSymm)
    (hw : quad (P.map (Int.cast : ℤ → ℝ)) (wC w₁) = quad (P.map (Int.cast : ℤ → ℝ)) (wC w₂))
    (hn : n = 2 * 12) : (dSeries Mz w₁ w₂) ∣[(14 : ℤ)] ModularGroup.S = dSeries Mz w₁ w₂ := by
  ext τ
  rw [SL_slash_apply, dSeries_eq hM heven, dSeries_eq hM heven,
    dTheta_S Mz P hM hdet hMP hPs w₁ w₂ hw hn τ, ModularGroup.denom_S, _root_.zpow_neg]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [show ((14 : ℤ)) = ((14 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

include hM heven in
theorem summable_dTerm (τ : ℍ) :
    Summable fun x : Fin n → ℤ => dWeight w₁ w₂ x * Function.Periodic.qParam 1 τ ^ halfNorm Mz x := by
  obtain ⟨u, hu, hle⟩ := exists_dMajorant hM heven w₁ w₂ τ.im_pos
  exact Summable.of_norm_bounded hu fun x => hle x τ le_rfl

include hM heven in
theorem dSeries_coeff (m : ℕ) :
    (qExpansion 1 (dSeries Mz w₁ w₂)).coeff m = wCoeff (halfNorm Mz) (dWeight w₁ w₂) m :=
  IntegralLattices.ThetaRegrouping.qExpansion_coeff_eq
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (dSeries_periodic w₁ w₂)
      (dSeries_mdiff hM heven w₁ w₂) (dSeries_bounded hM heven w₁ w₂))
    (fun τ => hasSum_weighted _ _ τ (summable_dTerm hM heven w₁ w₂ τ)) m

include hM heven in
/-- **The `q`-coefficient of the roots vanishes**: `Σ_{xᵀMz x = 2} ((w₁·x)² − (w₂·x)²) = 0`. -/
theorem coeff_one_eq_zero (P : Matrix (Fin n) (Fin n) ℤ) (hdet : Mz.det = 1) (hMP : Mz * P = 1)
    (hPs : P.IsSymm)
    (hw : quad (P.map (Int.cast : ℤ → ℝ)) (wC w₁) = quad (P.map (Int.cast : ℤ → ℝ)) (wC w₂))
    (hn : n = 2 * 12) : wCoeff (halfNorm Mz) (dWeight w₁ w₂) 1 = 0 := by
  let F : ModularForm 𝒮ℒ 14 := levelOneForm 14 (dSeries Mz w₁ w₂) (dSeries_mdiff hM heven w₁ w₂)
    (dSeries_bounded hM heven w₁ w₂) (dSeries_slash_S hM heven w₁ w₂ P hdet hMP hPs hw hn)
    (dSeries_slash_T w₁ w₂ 14)
  have hF : (F : ℍ → ℂ) = dSeries Mz w₁ w₂ := rfl
  have h0 : (qExpansion 1 F).coeff 0 = 0 := by
    rw [hF, dSeries_coeff hM heven,
      wCoeff_of_unique _ _ 0 0 ((halfNorm_eq_zero_iff Mz hM heven 0).2 rfl)
        fun x hx => (halfNorm_eq_zero_iff Mz hM heven x).1 hx]
    simp [dWeight, lin]
  have hsub : Subsingleton (ModularForm 𝒮ℒ ((14 : ℤ) - 12)) := by
    rw [show (14 : ℤ) - 12 = 2 by norm_num]
    exact rank_zero_iff.mp levelOne_weight_two_rank_zero
  have hzero : dSeries Mz w₁ w₂ = 0 := by
    funext τ
    have h := discriminant_mul_discriminantEquiv_apply (toCuspForm F h0) τ
    rw [Subsingleton.elim (CuspForm.discriminantEquiv (toCuspForm F h0)) 0, toCuspForm_apply] at h
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero] at h
    rw [← hF]
    exact h.symm
  rw [← dSeries_coeff hM heven, hzero, qExpansion_zero]
  simp

end KovalSRG69.Venkov
