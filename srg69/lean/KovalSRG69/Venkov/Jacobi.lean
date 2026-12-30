import KovalSRG69.Venkov.SecondDerivative
import IntegralLattices.GaussianPoisson

/-!
# Poisson summation differentiated twice in the characteristic

`gaussian_poisson` (library `IntegralLattices`) with the linear term `ℓ = i t w`:

  `Σ_x exp(−π c xᵀMx + 2πi t w·x) = K Σ_y exp(−(π/c) (y − t w)ᵀ M⁻¹ (y − t w))`,

for every `t`.  Both sides are series `Σ exp(a + b t + γ t²)`; their second derivatives at `t = 0`
(`deriv2_tsum_exp`) give `poisson_second`:

  `Σ_x (2πi w·x)² exp(−π c xᵀMx) = K Σ_y (−2(π/c) wᵀM⁻¹w + ((π/c) B_y)²) exp(−(π/c) yᵀM⁻¹y)`,

with `B_y = yᵀM⁻¹w + wᵀM⁻¹y`.  This is the transformation law of the theta series weighted by
`(w·x)²`, the input of Venkov's theorem.
-/

open Complex Matrix IntegralLattices.GaussianPoisson
open scoped Real

namespace KovalSRG69.Venkov

variable {n : ℕ}

/-- `w·x`, as a complex number. -/
noncomputable def lin (w : Fin n → ℝ) (x : Fin n → ℤ) : ℂ := ∑ i, (w i : ℂ) * x i

/-- `B_y = yᵀNw + wᵀNy`. -/
noncomputable def blin (N : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (y : Fin n → ℤ) : ℂ :=
  ∑ i, ∑ j, ((y i : ℂ) * (N i j : ℂ) * w j + (w i : ℂ) * (N i j : ℂ) * y j)

/-- `w` as a complex vector. -/
noncomputable def wC (w : Fin n → ℝ) : Fin n → ℂ := fun i => (w i : ℂ)

theorem dotC_shift (w : Fin n → ℝ) (x : Fin n → ℤ) (t : ℂ) :
    dotC (fun i => I * t * w i) x = I * t * lin w x := by
  simp only [dotC, lin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_shift (N : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (y : Fin n → ℤ) (t : ℂ) :
    quad N (fun i => (y i : ℂ) + I * (I * t * w i)) =
      quad N (fun i => (y i : ℂ)) - t * blin N w y + t ^ 2 * quad N (wC w) := by
  simp only [quad, blin, wC, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((N i j : ℂ) * t * ((y i : ℂ) * w j + w i * y j) +
    (I ^ 2 - 1) * t ^ 2 * (N i j : ℂ) * w i * w j) * I_sq

/-- A Gaussian times `exp(k |v·x|)` is summable on `ℤⁿ`. -/
theorem summable_exp_abs {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {cr : ℝ} (hc : 0 < cr)
    (v : Fin n → ℝ) (k : ℝ) :
    Summable fun x : Fin n → ℤ =>
      Real.exp (-π * cr * quadR M (fun i => (x i : ℝ)) + k * |∑ i, v i * x i|) := by
  have hpos : ∀ s : ℝ, Summable fun x : Fin n → ℤ =>
      Real.exp (-π * cr * quadR M (fun i => (x i : ℝ)) + 2 * π * ∑ i, s * v i * x i) := by
    intro s
    have h := (summable_gaussian hM (c := (cr : ℂ)) (by simpa using hc)
      (fun i => ((s * v i : ℝ) : ℂ))).norm
    refine h.congr fun x => ?_
    rw [norm_term]
    simp
  have hπ : (0 : ℝ) < 2 * π := by positivity
  refine Summable.of_nonneg_of_le (fun x => (Real.exp_pos _).le) (fun x => ?_)
    ((hpos (k / (2 * π))).add (hpos (-(k / (2 * π)))))
  have e1 : 2 * π * ∑ i, k / (2 * π) * v i * (x i : ℝ) = k * ∑ i, v i * x i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have e2 : 2 * π * ∑ i, -(k / (2 * π)) * v i * (x i : ℝ) = -(k * ∑ i, v i * x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  simp only [e1, e2]
  set A := -π * cr * quadR M (fun i => (x i : ℝ))
  set S := ∑ i, v i * (x i : ℝ)
  rcases abs_cases S with ⟨hS, -⟩ | ⟨hS, -⟩ <;> rw [hS]
  · linarith [Real.exp_pos (A + -(k * S))]
  · have : A + k * -S = A + -(k * S) := by ring
    rw [this]
    linarith [Real.exp_pos (A + k * S)]

theorem sq_le_exp (s : ℝ) (hs : 0 ≤ s) : (1 + s) ^ 2 ≤ Real.exp (2 * s) := by
  have h := Real.add_one_le_exp s
  have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- `B_y` is real: `B_y = Σ_i v_i y_i` with `v_i = Σ_j (N_ij w_j + w_j N_ji)`. -/
theorem blin_eq (N : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (y : Fin n → ℤ) :
    blin N w y = ((∑ i, (∑ j, (N i j * w j + w j * N j i)) * (y i : ℝ) : ℝ) : ℂ) := by
  push_cast
  simp only [blin, Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]

theorem lin_eq (w : Fin n → ℝ) (x : Fin n → ℤ) : lin w x = ((∑ i, w i * (x i : ℝ) : ℝ) : ℂ) := by
  push_cast
  rfl

theorem re_neg_mul_quad (M : Matrix (Fin n) (Fin n) ℝ) (d : ℂ) (x : Fin n → ℤ) :
    (-π * d * quad M (fun i => (x i : ℂ))).re = -π * d.re * quadR M (fun i => (x i : ℝ)) := by
  rw [quad_intCast]
  simp [Complex.mul_re]

/-! ### The exponents on both sides -/

/-- Left side: `exp(aL + bL t)`. -/
noncomputable def aL (M : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (x : Fin n → ℤ) : ℂ :=
  -π * c * quad M (fun i => (x i : ℂ))
noncomputable def bL (w : Fin n → ℝ) (x : Fin n → ℤ) : ℂ := 2 * π * I * lin w x
/-- Right side: `exp(aR + bR t + γR t²)`. -/
noncomputable def aR (M : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (y : Fin n → ℤ) : ℂ :=
  -π / c * quad M⁻¹ (fun i => (y i : ℂ))
noncomputable def bR (M : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (w : Fin n → ℝ) (y : Fin n → ℤ) : ℂ :=
  π / c * blin M⁻¹ w y
noncomputable def γR (M : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (w : Fin n → ℝ) : ℂ := -π / c * quad M⁻¹ (wC w)

theorem summable_major_L {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ} (hc : 0 < c.re)
    (w : Fin n → ℝ) : Summable (major (aL M c) (bL w) 0) := by
  refine Summable.of_nonneg_of_le (fun x => by unfold major; positivity) (fun x => ?_)
    (summable_exp_abs hM hc w (6 * π))
  have hb : ‖bL w x‖ = 2 * π * |∑ i, w i * (x i : ℝ)| := by
    simp only [bL, lin_eq, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, mul_one, abs_of_pos Real.pi_pos]
  have hs := sq_le_exp (‖bL w x‖) (norm_nonneg _)
  unfold major
  rw [norm_zero, mul_zero, add_zero, add_zero,
    show (aL M c x).re = -π * c.re * quadR M (fun i => (x i : ℝ)) from re_neg_mul_quad M c x]
  calc (1 + ‖bL w x‖) ^ 2 * Real.exp (-π * c.re * quadR M (fun i => (x i : ℝ)) + ‖bL w x‖)
      ≤ Real.exp (2 * ‖bL w x‖) * Real.exp (-π * c.re * quadR M (fun i => (x i : ℝ)) + ‖bL w x‖) :=
        mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = Real.exp (-π * c.re * quadR M (fun i => (x i : ℝ)) + 6 * π * |∑ i, w i * (x i : ℝ)|) := by
        rw [← Real.exp_add, hb]
        ring_nf

theorem summable_major_R {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ} (hc : 0 < c.re)
    (w : Fin n → ℝ) : Summable (major (aR M c) (bR M c w) (γR M c w)) := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hcr : 0 < (c⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hc (Complex.normSq_pos.mpr hc0)
  set v : Fin n → ℝ := fun i => ∑ j, (M⁻¹ i j * w j + w j * M⁻¹ j i)
  set C := 2 * ‖γR M c w‖
  refine Summable.of_nonneg_of_le (fun y => by unfold major; positivity) (fun y => ?_)
    ((summable_exp_abs hM.inv hcr v (3 * (π / ‖c‖))).mul_left (Real.exp (2 * C + ‖γR M c w‖)))
  have hb : ‖bR M c w y‖ = π / ‖c‖ * |∑ i, v i * (y i : ℝ)| := by
    simp only [bR, blin_eq, v, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have ha : (aR M c y).re = -π * (c⁻¹).re * quadR M⁻¹ (fun i => (y i : ℝ)) := by
    rw [← re_neg_mul_quad M⁻¹ c⁻¹ y]
    simp only [aR, div_eq_mul_inv]
  have hs := sq_le_exp (‖bR M c w y‖ + C) (by positivity)
  unfold major
  rw [ha]
  calc (1 + ‖bR M c w y‖ + C) ^ 2 *
        Real.exp (-π * (c⁻¹).re * quadR M⁻¹ (fun i => (y i : ℝ)) + ‖bR M c w y‖ + ‖γR M c w‖)
      ≤ Real.exp (2 * (‖bR M c w y‖ + C)) *
          Real.exp (-π * (c⁻¹).re * quadR M⁻¹ (fun i => (y i : ℝ)) + ‖bR M c w y‖ + ‖γR M c w‖) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [add_assoc]
        exact hs
    _ = Real.exp (2 * C + ‖γR M c w‖) *
          Real.exp (-π * (c⁻¹).re * quadR M⁻¹ (fun i => (y i : ℝ)) +
            3 * (π / ‖c‖) * |∑ i, v i * (y i : ℝ)|) := by
        rw [← Real.exp_add, ← Real.exp_add, hb]
        ring_nf

/-- The terms `(2γ + b²) exp(a)` of a second derivative are summable under the majorant. -/
theorem summable_second {ι : Type*} {a b : ι → ℂ} {γ : ℂ} (hs : Summable (major a b γ)) :
    Summable fun x => (2 * γ + b x ^ 2) * cexp (a x) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  refine Summable.of_norm_bounded hs fun x => ?_
  have h := norm_g2_le a b γ x h0
  simpa [g2, g0] using h

/-- **Poisson summation differentiated twice in the characteristic.** -/
theorem poisson_second {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ} (hc : 0 < c.re)
    (w : Fin n → ℝ) :
    ∑' x : Fin n → ℤ, (2 * π * I * lin w x) ^ 2 * cexp (-π * c * quad M (fun i => (x i : ℂ))) =
      (1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt M.det : ℂ) *
        ∑' y : Fin n → ℤ, (2 * (-π / c * quad M⁻¹ (wC w)) + (π / c * blin M⁻¹ w y) ^ 2) *
          cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ))) := by
  set K := (1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt M.det : ℂ)
  have hfun : (fun t : ℂ => ∑' x, cexp (aL M c x + bL w x * t + 0 * t ^ 2)) =
      fun t => K * ∑' y, cexp (aR M c y + bR M c w y * t + γR M c w * t ^ 2) := by
    funext t
    have h := gaussian_poisson hM hc (fun i => I * t * w i)
    have eL : ∀ x : Fin n → ℤ, -π * c * quad M (fun i => (x i : ℂ)) +
        2 * π * dotC (fun i => I * t * w i) x = aL M c x + bL w x * t + 0 * t ^ 2 := fun x => by
      rw [dotC_shift, aL, bL]
      ring
    have eR : ∀ y : Fin n → ℤ, -π / c * quad M⁻¹ (fun i => (y i : ℂ) + I * (I * t * w i)) =
        aR M c y + bR M c w y * t + γR M c w * t ^ 2 := fun y => by
      rw [quad_shift, aR, bR, γR]
      ring
    simp only [eL, eR] at h
    exact h
  have h2 := congrArg (fun F : ℂ → ℂ => deriv (deriv F) 0) hfun
  rw [deriv2_tsum_exp (summable_major_L hM hc w), deriv_const_mul_field', deriv_const_mul_field,
    deriv2_tsum_exp (summable_major_R hM hc w)] at h2
  simpa [aL, bL, aR, bR, γR] using h2

/-- **The difference of two directions of equal `M⁻¹`-norm**: the terms in `wᵀM⁻¹w` cancel. -/
theorem poisson_second_diff {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ} (hc : 0 < c.re)
    (w₁ w₂ : Fin n → ℝ) (hw : quad M⁻¹ (wC w₁) = quad M⁻¹ (wC w₂)) :
    (2 * π * I) ^ 2 * ∑' x : Fin n → ℤ, (lin w₁ x ^ 2 - lin w₂ x ^ 2) *
        cexp (-π * c * quad M (fun i => (x i : ℂ))) =
      (1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt M.det : ℂ) * (π / c) ^ 2 *
        ∑' y : Fin n → ℤ, (blin M⁻¹ w₁ y ^ 2 - blin M⁻¹ w₂ y ^ 2) *
          cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ))) := by
  have h1 := poisson_second hM hc w₁
  have h2 := poisson_second hM hc w₂
  have sL1 := summable_second (summable_major_L hM hc w₁)
  have sL2 := summable_second (summable_major_L hM hc w₂)
  have sR1 := summable_second (summable_major_R hM hc w₁)
  have sR2 := summable_second (summable_major_R hM hc w₂)
  simp only [aL, bL, aR, bR, γR, mul_zero, zero_add] at sL1 sL2 sR1 sR2
  have eL : (2 * π * I) ^ 2 * ∑' x : Fin n → ℤ, (lin w₁ x ^ 2 - lin w₂ x ^ 2) *
      cexp (-π * c * quad M (fun i => (x i : ℂ))) =
      ∑' x : Fin n → ℤ, (2 * π * I * lin w₁ x) ^ 2 * cexp (-π * c * quad M (fun i => (x i : ℂ))) -
        ∑' x : Fin n → ℤ, (2 * π * I * lin w₂ x) ^ 2 * cexp (-π * c * quad M (fun i => (x i : ℂ))) := by
    rw [← Summable.tsum_sub sL1 sL2, ← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have eR : (π / c) ^ 2 * ∑' y : Fin n → ℤ, (blin M⁻¹ w₁ y ^ 2 - blin M⁻¹ w₂ y ^ 2) *
      cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ))) =
      ∑' y : Fin n → ℤ, (2 * (-π / c * quad M⁻¹ (wC w₁)) + (π / c * blin M⁻¹ w₁ y) ^ 2) *
          cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ))) -
        ∑' y : Fin n → ℤ, (2 * (-π / c * quad M⁻¹ (wC w₂)) + (π / c * blin M⁻¹ w₂ y) ^ 2) *
          cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ))) := by
    rw [← Summable.tsum_sub sR1 sR2, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [hw]
    ring
  rw [eL, h1, h2, mul_assoc, eR, mul_sub]

end KovalSRG69.Venkov
