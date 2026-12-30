import IntegralLattices.ThetaRegrouping
import IntegralLattices.LatticeThetaAnalytic
import IntegralLattices.LatticeThetaModular
import SRG88O5O11.HarmonicTheta

/-!
# Theta series with a weight

For an index type `X`, an exponent `Q : X → ℕ` and a weight `P : X → ℂ`, the weighted theta series
`thetaW Q P τ = Σ_x P x · q^{Q x}` (`q = e^{2πiτ}`) regroups as the `q`-series `Σ_m coefW Q P m · q^m` with
`coefW Q P m = Σ_{Q x = m} P x`.  The weighted version of `ThetaRegrouping` in IntegralLattices (which is the case
`P = 1`).

Use: the theta series of an even unimodular lattice with the harmonic weight `(w·x)^d`
(`HarmonicTheta`) as a modular form; its `q`-coefficients are the sums of `(w·x)^d` over the shells.
-/

namespace SRG88O5O11.WeightedTheta

open UpperHalfPlane
open scoped Real

variable {X : Type*}

/-- The weighted theta series `Σ_x P x · q^{Q x}`. -/
noncomputable def thetaW (Q : X → ℕ) (P : X → ℂ) (τ : ℍ) : ℂ :=
  ∑' x : X, P x * Function.Periodic.qParam 1 τ ^ Q x

/-- The coefficient of `q^m`: the sum of the weights over the shell `Q x = m`. -/
noncomputable def coefW (Q : X → ℕ) (P : X → ℂ) (m : ℕ) : ℂ := ∑' c : {x : X // Q x = m}, P c

/-- **Regrouping.** -/
theorem hasSum_thetaW_qSeries (Q : X → ℕ) (P : X → ℂ) (τ : ℍ)
    (hs : Summable (fun x : X => P x * Function.Periodic.qParam 1 τ ^ Q x)) :
    HasSum (fun m : ℕ => coefW Q P m • Function.Periodic.qParam 1 τ ^ m) (thetaW Q P τ) := by
  unfold thetaW
  have hg : Summable ((fun x : X => P x * Function.Periodic.qParam 1 τ ^ Q x) ∘
      Equiv.sigmaFiberEquiv Q) := (Equiv.sigmaFiberEquiv Q).summable_iff.2 hs
  refine ((Equiv.sigmaFiberEquiv Q).hasSum_iff.2 hs.hasSum).sigma fun m => ?_
  have hfib : ∀ c : {x : X // Q x = m}, Q (Equiv.sigmaFiberEquiv Q ⟨m, c⟩) = m := fun c => c.2
  have h1 : Summable (fun c : {x : X // Q x = m} =>
      P (Equiv.sigmaFiberEquiv Q ⟨m, c⟩) * Function.Periodic.qParam 1 τ ^ Q (Equiv.sigmaFiberEquiv Q ⟨m, c⟩)) :=
    hg.sigma_factor m
  simp only [hfib] at h1
  have h2 : Summable (fun c : {x : X // Q x = m} => P c) :=
    (summable_mul_right_iff (pow_ne_zero m (Function.Periodic.qParam_ne_zero _))).1
      (by simpa using h1)
  show HasSum (fun c : {x : X // Q x = m} =>
    P (Equiv.sigmaFiberEquiv Q ⟨m, c⟩) * Function.Periodic.qParam 1 τ ^ Q (Equiv.sigmaFiberEquiv Q ⟨m, c⟩)) _
  simp only [hfib]
  simpa [coefW, smul_eq_mul] using h2.hasSum.mul_right (Function.Periodic.qParam 1 τ ^ m)

/-- The `q`-expansion of the weighted theta series has the coefficients `coefW`. -/
theorem qExpansion_coeff_thetaW (Q : X → ℕ) (P : X → ℂ)
    (hs : ∀ τ : ℍ, Summable (fun x : X => P x * Function.Periodic.qParam 1 τ ^ Q x))
    (hfanalytic : AnalyticAt ℂ (cuspFunction 1 (thetaW Q P)) 0) (m : ℕ) :
    (qExpansion 1 (thetaW Q P)).coeff m = coefW Q P m :=
  IntegralLattices.ThetaRegrouping.qExpansion_coeff_eq hfanalytic
    (fun τ => hasSum_thetaW_qSeries Q P τ (hs τ)) m

/-- Invariance under `τ ↦ τ + 1`. -/
theorem thetaW_vadd_one (Q : X → ℕ) (P : X → ℂ) (τ : ℍ) :
    thetaW Q P ((1 : ℝ) +ᵥ τ) = thetaW Q P τ := by
  simp only [thetaW, coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ),
    IntegralLattices.ThetaRegrouping.qParam_one_add_one]

theorem thetaW_periodic (Q : X → ℕ) (P : X → ℂ) :
    Function.Periodic (thetaW Q P ∘ UpperHalfPlane.ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw,
      thetaW, coe_mk, IntegralLattices.ThetaRegrouping.qParam_one_add_one]
  · have hw' : w.im ≤ 0 := not_lt.1 hw
    have hw1 : (w + 1).im ≤ 0 := by simpa using hw'
    simp only [Function.comp_apply, ofComplex_apply_eq_of_im_nonpos hw1 hw']

/-! ### The lattice theta series with the weight `(w·x)^d` -/

section Lattice

open Matrix IntegralLattices.LatticeThetaAnalytic IntegralLattices.GaussianPoisson
  SRG88O5O11.HarmonicTheta
open scoped Manifold ModularForm MatrixGroups

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)

/-- The weight `(w·x)^d`. -/
noncomputable def harmW (w : Fin n → ℂ) (d : ℕ) (x : Fin n → ℤ) : ℂ := (dotC w x) ^ d

/-- The theta series `Σ_x (w·x)^d q^{xᵀMx/2}`. -/
noncomputable def thetaH (w : Fin n → ℂ) (d : ℕ) : ℍ → ℂ := thetaW (halfNorm M) (harmW w d)

theorem quad_intCast (x : Fin n → ℤ) :
    quad (M.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℂ)) = (normZ M x : ℂ) := by
  simp only [quad, normZ, Matrix.map_apply]
  push_cast
  rfl

/-- A summable majorant, uniform on `{z | δ ≤ im z}`. -/
theorem exists_majorantH (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧ ∀ (x : Fin n → ℤ) (z : ℂ), δ ≤ z.im →
      ‖harmW w d x * Function.Periodic.qParam 1 z ^ halfNorm M x‖ ≤ u x := by
  have hMR := posDef_real M hM
  have hc : 0 < ((δ : ℂ)).re := by simpa using hδ
  refine ⟨fun x => d.factorial * (‖gfac (M.map (Int.cast : ℤ → ℝ)) δ x‖ * Real.exp (1 * ‖dotC w x‖)),
    (summable_gfac_exp hMR hc w zero_le_one).mul_left _, fun x z hz => ?_⟩
  rw [norm_mul, norm_theta_term M hM heven]
  have hP : ‖harmW w d x‖ ≤ d.factorial * Real.exp (1 * ‖dotC w x‖) := by
    rw [harmW, norm_pow, one_mul]
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg (dotC w x)) d
    rw [div_le_iff₀ (Nat.cast_pos.2 d.factorial_pos : (0 : ℝ) < d.factorial)] at this
    linarith
  have hG : Real.exp (-(π * z.im) * normZ M x) ≤ ‖gfac (M.map (Int.cast : ℤ → ℝ)) δ x‖ := by
    rw [gfac, Complex.norm_exp, quad_intCast]
    apply Real.exp_le_exp.2
    have hN : (0 : ℝ) ≤ normZ M x := by exact_mod_cast normZ_nonneg M hM x
    have hre : (-↑π * (δ : ℂ) * (normZ M x : ℂ)).re = -(π * δ) * normZ M x := by
      simp [Complex.mul_re]
    rw [hre]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz Real.pi_pos.le) hN
    linarith
  calc ‖harmW w d x‖ * Real.exp (-(π * z.im) * normZ M x)
      ≤ (d.factorial * Real.exp (1 * ‖dotC w x‖)) * ‖gfac (M.map (Int.cast : ℤ → ℝ)) δ x‖ :=
        mul_le_mul hP hG (Real.exp_pos _).le (by positivity)
    _ = d.factorial * (‖gfac (M.map (Int.cast : ℤ → ℝ)) δ x‖ * Real.exp (1 * ‖dotC w x‖)) := by ring

theorem thetaH_summable (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) (τ : ℍ) :
    Summable fun x : Fin n → ℤ => harmW w d x * Function.Periodic.qParam 1 τ ^ halfNorm M x := by
  obtain ⟨u, hu, hle⟩ := exists_majorantH M hM heven w d τ.im_pos
  exact Summable.of_norm_bounded hu fun x => hle x τ le_rfl

/-- The complex extension. -/
noncomputable def thetaHC (w : Fin n → ℂ) (d : ℕ) : ℂ → ℂ :=
  fun z => ∑' x : Fin n → ℤ, harmW w d x * Function.Periodic.qParam 1 z ^ halfNorm M x

theorem thetaHC_differentiableOn (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) (w : Fin n → ℂ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (thetaHC M w d) {z : ℂ | δ < z.im} := by
  obtain ⟨u, hu, hle⟩ := exists_majorantH M hM heven w d hδ
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun x z => harmW w d x * Function.Periodic.qParam 1 z ^ halfNorm M x) hu (fun x => ?_)
    (isOpen_lt continuous_const Complex.continuous_im) fun x z hz => hle x z (le_of_lt hz)
  exact ((Function.Periodic.differentiable_qParam.pow _).const_mul _).differentiableOn

theorem thetaH_comp_ofComplex_eq (w : Fin n → ℂ) (d : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (thetaH M w d ∘ ofComplex) z = thetaHC M w d z := by
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, thetaH, thetaW, thetaHC, coe_mk]

/-- Holomorphy on `ℍ`. -/
theorem thetaH_mdiff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaH M w d) := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hδ : 0 < τ.im / 2 := by have := τ.im_pos; positivity
  have hU : IsOpen {z : ℂ | τ.im / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ {z : ℂ | τ.im / 2 < z.im} := by
    show τ.im / 2 < (τ : ℂ).im
    rw [coe_im]; linarith [τ.im_pos]
  refine ((thetaHC_differentiableOn M hM heven w d hδ).congr fun z hz => ?_).differentiableAt
    (hU.mem_nhds hτ)
  exact thetaH_comp_ofComplex_eq M w d (lt_trans hδ hz)

/-- Boundedness at `i∞`. -/
theorem thetaH_bounded (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) : IsBoundedAtImInfty (thetaH M w d) := by
  obtain ⟨u, hu, hle⟩ := exists_majorantH M hM heven w d one_pos
  rw [isBoundedAtImInfty_iff]
  exact ⟨∑' x, u x, 1, fun τ hτ => tsum_of_norm_bounded hu.hasSum fun x => hle x τ hτ⟩

theorem thetaH_analytic_cusp (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) : AnalyticAt ℂ (cuspFunction 1 (thetaH M w d)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (thetaW_periodic _ _)
    (thetaH_mdiff M hM heven w d) (thetaH_bounded M hM heven w d)

/-- **The `q`-coefficients: sums of `(w·x)^d` over the shells.** -/
theorem thetaH_coeff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) (m : ℕ) :
    (qExpansion 1 (thetaH M w d)).coeff m = coefW (halfNorm M) (harmW w d) m :=
  qExpansion_coeff_thetaW _ _ (thetaH_summable M hM heven w d) (thetaH_analytic_cusp M hM heven w d) m

/-! ### The modular transformations -/

theorem qParam_pow_eq_gfac (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (x : Fin n → ℤ) (z : ℂ) :
    Function.Periodic.qParam 1 z ^ halfNorm M x =
      gfac (M.map (Int.cast : ℤ → ℝ)) (-Complex.I * z) x := by
  rw [gfac, quad_intCast, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have h := two_mul_halfNorm M hM heven x
  have h' : ((normZ M x : ℤ) : ℂ) = 2 * (halfNorm M x : ℂ) := by
    rw [← h]; push_cast; ring
  rw [h']
  simp only [Complex.ofReal_one, div_one]
  ring

theorem thetaH_eq_gauss (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) (d : ℕ) (τ : ℍ) :
    thetaH M w d τ = ∑' x : Fin n → ℤ,
      (dotC w x) ^ d * gfac (M.map (Int.cast : ℤ → ℝ)) (-Complex.I * τ) x := by
  simp only [thetaH, thetaW, harmW, qParam_pow_eq_gfac M hM heven]

theorem inv_map_intCast (hMu : IsUnit M.det) :
    (M.map (Int.cast : ℤ → ℝ))⁻¹ = M⁻¹.map Int.cast := by
  apply Matrix.inv_eq_right_inv
  have hmul : (M * M⁻¹).map (Int.cast : ℤ → ℝ) = M.map Int.cast * M⁻¹.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [← hmul, Matrix.mul_nonsing_inv M hMu]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem sum_sum_eq_dot (A : Matrix (Fin n) (Fin n) ℂ) (z u : Fin n → ℂ) :
    ∑ i, ∑ j, z i * A i j * u j = z ⬝ᵥ (A *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cast_mulVec (x : Fin n → ℤ) :
    (fun i => (((M *ᵥ x) i : ℤ) : ℂ)) = (M.map (Int.cast : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom ℂ) M x i

theorem invC_mul (hMu : IsUnit M.det) :
    (M⁻¹.map (Int.cast : ℤ → ℂ)) * M.map (Int.cast : ℤ → ℂ) = 1 := by
  have hmul : (M⁻¹ * M).map (Int.cast : ℤ → ℂ) = M⁻¹.map Int.cast * M.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  rw [← hmul, Matrix.nonsing_inv_mul M hMu]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem quad_inv_mulVec (hMu : IsUnit M.det) (x : Fin n → ℤ) :
    quad (M.map (Int.cast : ℤ → ℝ))⁻¹ (fun i => (((M *ᵥ x) i : ℤ) : ℂ)) =
      quad (M.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℂ)) := by
  rw [inv_map_intCast M hMu]
  have h1 : quad (M⁻¹.map (Int.cast : ℤ → ℝ)) (fun i => (((M *ᵥ x) i : ℤ) : ℂ)) =
      (fun i => (((M *ᵥ x) i : ℤ) : ℂ)) ⬝ᵥ ((M⁻¹.map (Int.cast : ℤ → ℂ)) *ᵥ
        (fun i => (((M *ᵥ x) i : ℤ) : ℂ))) := by
    rw [← sum_sum_eq_dot]; simp [quad, Matrix.map_apply]
  have h2 : quad (M.map (Int.cast : ℤ → ℝ)) (fun i => (x i : ℂ)) =
      (fun i => (x i : ℂ)) ⬝ᵥ ((M.map (Int.cast : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ))) := by
    rw [← sum_sum_eq_dot]; simp [quad, Matrix.map_apply]
  rw [h1, h2, cast_mulVec, Matrix.mulVec_mulVec, invC_mul M hMu, Matrix.one_mulVec, dotProduct_comm]

theorem bil_inv_mulVec (hMu : IsUnit M.det) (w : Fin n → ℂ) (x : Fin n → ℤ) :
    bil (M.map (Int.cast : ℤ → ℝ))⁻¹ w (fun i => (((M *ᵥ x) i : ℤ) : ℂ)) = dotC w x := by
  rw [inv_map_intCast M hMu]
  have h1 : bil (M⁻¹.map (Int.cast : ℤ → ℝ)) w (fun i => (((M *ᵥ x) i : ℤ) : ℂ)) =
      w ⬝ᵥ ((M⁻¹.map (Int.cast : ℤ → ℂ)) *ᵥ (fun i => (((M *ᵥ x) i : ℤ) : ℂ))) := by
    rw [← sum_sum_eq_dot]; simp [bil, Matrix.map_apply]
  rw [h1, cast_mulVec, Matrix.mulVec_mulVec, invC_mul M hMu, Matrix.one_mulVec]
  rfl

theorem one_div_neg_I_mul (τ : ℍ) :
    1 / (-Complex.I * (τ : ℂ)) = -Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ) := by
  rw [IntegralLattices.LatticeThetaModular.coe_S_smul]
  have hτ := τ.ne_zero
  field_simp
  rw [Complex.I_sq]

/-- **The `S`-transformation** (`n = 2k`, `det M = 1`, `w` isotropic for `M⁻¹`). -/
theorem thetaH_S (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (w : Fin n → ℂ) (hw : quad (M.map (Int.cast : ℤ → ℝ))⁻¹ w = 0) (d : ℕ)
    {k : ℕ} (hn : n = 2 * k) (τ : ℍ) :
    thetaH M w d (ModularGroup.S • τ) = (-Complex.I * τ) ^ k * (τ : ℂ) ^ d * thetaH M w d τ := by
  have hMu : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hp := harmonic_poisson (posDef_real M hM) (IntegralLattices.LatticeThetaModular.re_neg_I_mul τ) w hw d
  have hdual : ∑' y : Fin n → ℤ, (bil (M.map (Int.cast : ℤ → ℝ))⁻¹ w (fun i => (y i : ℂ))) ^ d *
      gfac (M.map (Int.cast : ℤ → ℝ))⁻¹ (1 / (-Complex.I * τ)) y = thetaH M w d (ModularGroup.S • τ) := by
    rw [thetaH_eq_gauss M hM heven, ← one_div_neg_I_mul]
    refine ((IntegralLattices.LatticeThetaModular.mulVecEquiv M hMu).tsum_eq _).symm.trans
      (tsum_congr fun x => ?_)
    rw [IntegralLattices.LatticeThetaModular.mulVecEquiv_apply, bil_inv_mulVec M hMu, gfac, gfac,
      quad_inv_mulVec M hMu]
  have hdetR : Real.sqrt (M.map (Int.cast : ℤ → ℝ)).det = 1 := by
    rw [det_map_real, hdet, Int.cast_one, Real.sqrt_one]
  rw [hdual, ← thetaH_eq_gauss M hM heven, hdetR, IntegralLattices.LatticeThetaModular.prefactor_eq hn,
    Complex.ofReal_one, div_one] at hp
  have hc := IntegralLattices.LatticeThetaModular.neg_I_mul_ne_zero τ
  have hτ := τ.ne_zero
  have hI : -Complex.I / (-Complex.I * τ) = 1 / (τ : ℂ) := by
    field_simp
  rw [hI] at hp
  calc thetaH M w d (ModularGroup.S • τ)
      = ((-Complex.I * τ) * (1 / (-Complex.I * τ))) ^ k * ((τ : ℂ) * (1 / (τ : ℂ))) ^ d *
          thetaH M w d (ModularGroup.S • τ) := by
        rw [mul_one_div_cancel hc, mul_one_div_cancel hτ, one_pow, one_pow, one_mul, one_mul]
    _ = (-Complex.I * τ) ^ k * (τ : ℂ) ^ d *
          ((1 / (-Complex.I * τ)) ^ k * (1 / (τ : ℂ)) ^ d * thetaH M w d (ModularGroup.S • τ)) := by
        have key : ∀ a b t : ℂ, (a * (1 / a)) ^ k * (b * (1 / b)) ^ d * t =
            a ^ k * b ^ d * ((1 / a) ^ k * (1 / b) ^ d * t) := by
          intro a b t; rw [mul_pow, mul_pow]; ring
        exact key _ _ _
    _ = _ := by rw [← hp]

/-- Slash invariance under `S` in weight `k + d` with `4 ∣ k`. -/
theorem thetaH_slash_S (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (w : Fin n → ℂ) (hw : quad (M.map (Int.cast : ℤ → ℝ))⁻¹ w = 0) (d : ℕ)
    {k : ℕ} (hn : n = 2 * k) (hk4 : 4 ∣ k) :
    (thetaH M w d) ∣[((k + d : ℕ) : ℤ)] ModularGroup.S = thetaH M w d := by
  ext τ
  rw [ModularForm.SL_slash_apply, thetaH_S M hM heven hdet w hw d hn τ, ModularGroup.denom_S,
    _root_.zpow_neg, zpow_natCast, mul_pow]
  obtain ⟨j, rfl⟩ := hk4
  rw [pow_mul, IntegralLattices.LatticeThetaModular.neg_I_pow_four, one_pow, one_mul, pow_add]
  have hτ := τ.ne_zero
  field_simp

theorem thetaH_slash_T (w : Fin n → ℂ) (d : ℕ) (K : ℤ) :
    (thetaH M w d) ∣[K] ModularGroup.T = thetaH M w d := by
  ext τ
  rw [ModularForm.SL_slash_apply, modular_T_smul, thetaH, thetaW_vadd_one,
    IntegralLattices.LatticeThetaModular.denom_T, _root_.one_zpow, mul_one]

/-- **The weighted theta series as a level-one modular form of weight `k + d`.** -/
noncomputable def thetaHForm (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (w : Fin n → ℂ) (hw : quad (M.map (Int.cast : ℤ → ℝ))⁻¹ w = 0) (d : ℕ)
    {k : ℕ} (hn : n = 2 * k) (hk4 : 4 ∣ k) : ModularForm 𝒮ℒ ((k + d : ℕ) : ℤ) :=
  IntegralLattices.LatticeThetaModular.levelOneForm _ (thetaH M w d) (thetaH_mdiff M hM heven w d)
    (thetaH_bounded M hM heven w d) (thetaH_slash_S M hM heven hdet w hw d hn hk4)
    (thetaH_slash_T M w d _)

theorem coe_thetaHForm (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (w : Fin n → ℂ) (hw : quad (M.map (Int.cast : ℤ → ℝ))⁻¹ w = 0) (d : ℕ)
    {k : ℕ} (hn : n = 2 * k) (hk4 : 4 ∣ k) :
    ⇑(thetaHForm M hM heven hdet w hw d hn hk4) = thetaH M w d := rfl

end Lattice

end SRG88O5O11.WeightedTheta
