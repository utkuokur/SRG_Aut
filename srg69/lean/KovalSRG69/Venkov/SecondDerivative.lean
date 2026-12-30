import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The second derivative of a series of exponentials of quadratic polynomials

`deriv2_tsum_exp`: for `F t = Σ_x exp(a_x + b_x t + γ t²)` with a summable majorant,
`F''(0) = Σ_x (2γ + b_x²) exp(a_x)`.  The derivatives are taken term by term on the unit ball
(`hasDerivAt_tsum_of_isPreconnected`).  This is the analytic step of Venkov's theorem: the theta series
with a characteristic, differentiated twice in the characteristic.
-/

open Complex Metric

namespace KovalSRG69.Venkov

variable {ι : Type*} (a b : ι → ℂ) (γ : ℂ)

/-- The terms `exp(a_x + b_x t + γ t²)` and their first two derivatives. -/
noncomputable def g0 (x : ι) (t : ℂ) : ℂ := cexp (a x + b x * t + γ * t ^ 2)
noncomputable def g1 (x : ι) (t : ℂ) : ℂ := (b x + 2 * γ * t) * g0 a b γ x t
noncomputable def g2 (x : ι) (t : ℂ) : ℂ := (2 * γ + (b x + 2 * γ * t) ^ 2) * g0 a b γ x t

theorem hasDerivAt_g0 (x : ι) (t : ℂ) : HasDerivAt (g0 a b γ x) (g1 a b γ x t) t := by
  have h : HasDerivAt (fun t : ℂ => a x + b x * t + γ * t ^ 2) (b x + 2 * γ * t) t := by
    have h1 : HasDerivAt (fun t : ℂ => b x * t) (b x) t := by
      simpa using (hasDerivAt_id t).const_mul (b x)
    have h2 : HasDerivAt (fun t : ℂ => γ * t ^ 2) (γ * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul γ
    convert (h1.const_add (a x)).add h2 using 1
    ring
  unfold g1 g0
  convert h.cexp using 1
  ring

theorem hasDerivAt_g1 (x : ι) (t : ℂ) : HasDerivAt (g1 a b γ x) (g2 a b γ x t) t := by
  have h : HasDerivAt (fun t : ℂ => b x + 2 * γ * t) (2 * γ) t := by
    have h1 : HasDerivAt (fun t : ℂ => 2 * γ * t) (2 * γ) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * γ)
    exact h1.const_add (b x)
  have h0 := hasDerivAt_g0 a b γ x t
  unfold g1 at h0 ⊢
  unfold g2
  convert h.mul h0 using 1
  ring

/-- The common majorant on the unit ball. -/
noncomputable def major (x : ι) : ℝ := (1 + ‖b x‖ + 2 * ‖γ‖) ^ 2 * Real.exp ((a x).re + ‖b x‖ + ‖γ‖)

theorem norm_g0_le (x : ι) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    ‖g0 a b γ x t‖ ≤ Real.exp ((a x).re + ‖b x‖ + ‖γ‖) := by
  rw [mem_ball_zero_iff] at ht
  rw [g0, Complex.norm_exp, Real.exp_le_exp]
  have h1 : (b x * t).re ≤ ‖b x‖ := by
    calc (b x * t).re ≤ ‖b x * t‖ := Complex.re_le_norm _
      _ = ‖b x‖ * ‖t‖ := norm_mul _ _
      _ ≤ ‖b x‖ * 1 := mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)
      _ = ‖b x‖ := mul_one _
  have h2 : (γ * t ^ 2).re ≤ ‖γ‖ := by
    calc (γ * t ^ 2).re ≤ ‖γ * t ^ 2‖ := Complex.re_le_norm _
      _ = ‖γ‖ * ‖t‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ ‖γ‖ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          nlinarith [norm_nonneg t]
      _ = ‖γ‖ := mul_one _
  simp only [Complex.add_re]
  linarith

theorem norm_lin_le (x : ι) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    ‖b x + 2 * γ * t‖ ≤ ‖b x‖ + 2 * ‖γ‖ := by
  rw [mem_ball_zero_iff] at ht
  calc ‖b x + 2 * γ * t‖ ≤ ‖b x‖ + ‖2 * γ * t‖ := norm_add_le _ _
    _ = ‖b x‖ + 2 * ‖γ‖ * ‖t‖ := by rw [norm_mul, norm_mul, Complex.norm_two]
    _ ≤ ‖b x‖ + 2 * ‖γ‖ * 1 := by gcongr
    _ = ‖b x‖ + 2 * ‖γ‖ := by ring

theorem norm_g1_le (x : ι) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : ‖g1 a b γ x t‖ ≤ major a b γ x := by
  rw [g1, norm_mul, major]
  have hb := norm_lin_le b γ x ht
  have he := norm_g0_le a b γ x ht
  have hp : 0 ≤ ‖b x‖ + 2 * ‖γ‖ := by positivity
  calc ‖b x + 2 * γ * t‖ * ‖g0 a b γ x t‖
      ≤ (‖b x‖ + 2 * ‖γ‖) * Real.exp ((a x).re + ‖b x‖ + ‖γ‖) :=
        mul_le_mul hb he (norm_nonneg _) hp
    _ ≤ (1 + ‖b x‖ + 2 * ‖γ‖) ^ 2 * Real.exp ((a x).re + ‖b x‖ + ‖γ‖) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        nlinarith

theorem norm_g2_le (x : ι) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : ‖g2 a b γ x t‖ ≤ major a b γ x := by
  rw [g2, norm_mul, major]
  have hb := norm_lin_le b γ x ht
  have he := norm_g0_le a b γ x ht
  have hp : 0 ≤ ‖b x‖ + 2 * ‖γ‖ := by positivity
  have hc : ‖2 * γ + (b x + 2 * γ * t) ^ 2‖ ≤ 2 * ‖γ‖ + (‖b x‖ + 2 * ‖γ‖) ^ 2 := by
    calc ‖2 * γ + (b x + 2 * γ * t) ^ 2‖ ≤ ‖2 * γ‖ + ‖(b x + 2 * γ * t) ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖γ‖ + ‖b x + 2 * γ * t‖ ^ 2 := by rw [norm_mul, Complex.norm_two, norm_pow]
      _ ≤ 2 * ‖γ‖ + (‖b x‖ + 2 * ‖γ‖) ^ 2 := by gcongr
  calc ‖2 * γ + (b x + 2 * γ * t) ^ 2‖ * ‖g0 a b γ x t‖
      ≤ (2 * ‖γ‖ + (‖b x‖ + 2 * ‖γ‖) ^ 2) * Real.exp ((a x).re + ‖b x‖ + ‖γ‖) :=
        mul_le_mul hc he (norm_nonneg _) (by positivity)
    _ ≤ (1 + ‖b x‖ + 2 * ‖γ‖) ^ 2 * Real.exp ((a x).re + ‖b x‖ + ‖γ‖) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        nlinarith [norm_nonneg γ, norm_nonneg (b x)]

theorem norm_g0_le_major (x : ι) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : ‖g0 a b γ x t‖ ≤ major a b γ x := by
  refine (norm_g0_le a b γ x ht).trans ?_
  rw [major]
  apply le_mul_of_one_le_left (Real.exp_pos _).le
  nlinarith [norm_nonneg (b x), norm_nonneg γ]

variable {a b γ}

/-- **The second derivative at 0 of `Σ_x exp(a_x + b_x t + γ t²)` is `Σ_x (2γ + b_x²) exp(a_x)`.** -/
theorem deriv2_tsum_exp (hs : Summable (major a b γ)) :
    deriv (deriv fun t : ℂ => ∑' x, cexp (a x + b x * t + γ * t ^ 2)) 0 =
      ∑' x, (2 * γ + b x ^ 2) * cexp (a x) := by
  have hU : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hUc : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsum0 : Summable fun x => g0 a b γ x 0 :=
    Summable.of_norm_bounded hs fun x => norm_g0_le_major a b γ x h0
  have hsum1 : Summable fun x => g1 a b γ x 0 :=
    Summable.of_norm_bounded hs fun x => norm_g1_le a b γ x h0
  -- the first derivative on the ball
  have hd1 : ∀ t ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun t => ∑' x, g0 a b γ x t) (∑' x, g1 a b γ x t) t := fun t ht =>
    hasDerivAt_tsum_of_isPreconnected hs hU hUc (fun x y _ => hasDerivAt_g0 a b γ x y)
      (fun x y hy => norm_g1_le a b γ x hy) h0 hsum0 ht
  have hd2 : HasDerivAt (fun t => ∑' x, g1 a b γ x t) (∑' x, g2 a b γ x 0) 0 :=
    hasDerivAt_tsum_of_isPreconnected hs hU hUc (fun x y _ => hasDerivAt_g1 a b γ x y)
      (fun x y hy => norm_g2_le a b γ x hy) h0 hsum1 h0
  have heq : (deriv fun t : ℂ => ∑' x, cexp (a x + b x * t + γ * t ^ 2)) =ᶠ[nhds 0]
      fun t => ∑' x, g1 a b γ x t := by
    filter_upwards [hU.mem_nhds h0] with t ht
    exact (hd1 t ht).deriv
  rw [heq.deriv_eq, hd2.deriv]
  congr 1
  funext x
  simp [g2, g0]

end KovalSRG69.Venkov
