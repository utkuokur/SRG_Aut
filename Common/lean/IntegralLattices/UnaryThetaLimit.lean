import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits of theta functions and the shifted Gaussian sum

The Jacobi theta function tends to 1 when the imaginary part of `τ` tends to infinity, uniformly in
the real parameters (`tendsto_theta_real`, `tendsto_theta_vertical`, `tendsto_theta_imaginary`).
`shiftedGaussian a r = Σ_n exp(−π a (n + r)²)` is a value of the two-variable theta function
(`shiftedGaussian_eq_theta`), and Poisson summation gives `shiftedGaussian a r = a^(−1/2) θ₂(r,
i/a)` (`shiftedGaussian_poisson`).
-/

namespace IntegralLattices.UnaryThetaLimit

open Complex Filter Topology
open scoped Real

theorem norm_theta_term_real (n : ℤ) (r : ℝ) (τ : ℂ) :
    ‖jacobiTheta₂_term n r τ‖ = Real.exp (-Real.pi * (n : ℝ)^2 * τ.im) := by
  simp [norm_jacobiTheta₂_term]

theorem theta_bound_summable :
    Summable (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ)^2)) := by
  simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 (show (0 : ℝ) < 1 by norm_num) 0

theorem tendsto_theta_term_real {α : Type*} {l : Filter α}
    (r : α → ℝ) (τ : α → ℂ) (hτ : Tendsto (fun x => (τ x).im) l atTop) (n : ℤ) :
    Tendsto (fun x => jacobiTheta₂_term n (r x) (τ x)) l
      (𝓝 (if n = 0 then 1 else 0)) := by
  by_cases hn : n = 0
  · subst n
    simpa [jacobiTheta₂_term] using
      (tendsto_const_nhds : Tendsto (fun _ : α => (1 : ℂ)) l (𝓝 1))
  · simp only [hn, ite_false]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_theta_term_real]
    apply Real.tendsto_exp_atBot.comp
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    exact hτ.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (sq_pos_of_ne_zero hn'))

/-- Uniform in both real phases: no limit hypothesis on `r` or `re tau`.
This is proved by summable domination, not interchange of limits by fiat. -/
theorem tendsto_theta_real {α : Type*} {l : Filter α}
    (r : α → ℝ) (τ : α → ℂ) (hτ : Tendsto (fun x => (τ x).im) l atTop) :
    Tendsto (fun x => jacobiTheta₂ (r x) (τ x)) l (𝓝 1) := by
  have hb : ∀ᶠ x in l, ∀ n : ℤ,
      ‖jacobiTheta₂_term n (r x) (τ x)‖ ≤ Real.exp (-Real.pi * (n : ℝ)^2) := by
    filter_upwards [hτ.eventually (eventually_ge_atTop 1)] with x hx n
    rw [norm_theta_term_real, Real.exp_le_exp]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hx
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg (n : ℝ)))
  have h := tendsto_tsum_of_dominated_convergence theta_bound_summable
    (tendsto_theta_term_real r τ hτ) hb
  simpa only [jacobiTheta₂, tsum_ite_eq, ite_true] using h

theorem tendsto_theta_vertical (r s : ℝ) :
    Tendsto (fun t : ℝ => jacobiTheta₂ r ((s : ℂ) + t*I)) atTop (𝓝 1) := by
  apply tendsto_theta_real (fun _ => r)
  have h : (fun t : ℝ => ((s : ℂ) + t * I).im) = id := by ext t; simp
  rw [h]
  exact tendsto_id

theorem tendsto_theta_imaginary :
    Tendsto (fun t : ℝ => jacobiTheta ((t : ℂ)*I)) atTop (𝓝 1) := by
  simpa only [jacobiTheta_eq_jacobiTheta₂, ofReal_zero, zero_add]
    using tendsto_theta_vertical 0 0

noncomputable def shiftedGaussian (a : ℂ) (r : ℝ) : ℂ :=
  ∑' n : ℤ, Complex.exp (-Real.pi*a*((n : ℂ)+(r : ℂ))^2)

theorem shiftedGaussian_eq_theta (a : ℂ) (r : ℝ) :
    shiftedGaussian a r = Complex.exp (-Real.pi*a*(r : ℂ)^2) *
      jacobiTheta₂ (I*a*r) (I*a) := by
  rw [shiftedGaussian, jacobiTheta₂, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring_nf
  simp [I_sq]
  ring

/-- Poisson summation for a translated Gaussian, with the complex square
root branch inherited from Mathlib's theta transformation. -/
theorem shiftedGaussian_poisson (a : ℂ) (ha : a ≠ 0) (r : ℝ) :
    shiftedGaussian a r = 1 / a^(1/2 : ℂ) * jacobiTheta₂ r (I/a) := by
  rw [shiftedGaussian_eq_theta, jacobiTheta₂_functional_equation]
  have h1 : -I*(I*a) = a := by ring_nf; simp [I_sq]
  have h2 : I*a*(r : ℂ)/(I*a) = r := mul_div_cancel_left₀ _ (mul_ne_zero I_ne_zero ha)
  have h3 : -1/(I*a) = I/a := by field_simp; simp [I_sq]
  have h4 : -Real.pi*I*(I*a*(r : ℂ))^2/(I*a) = Real.pi*a*(r : ℂ)^2 := by
    field_simp
    ring_nf
    simp [I_sq]
  rw [h1, h2, h3, h4]
  calc
    _ = (Complex.exp (-Real.pi*a*(r : ℂ)^2) *
        Complex.exp (Real.pi*a*(r : ℂ)^2)) *
        (1 / a^(1/2 : ℂ) * jacobiTheta₂ r (I/a)) := by ring
    _ = _ := by rw [← Complex.exp_add]; simp

end IntegralLattices.UnaryThetaLimit
