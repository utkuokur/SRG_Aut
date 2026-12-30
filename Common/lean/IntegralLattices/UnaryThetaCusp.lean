import IntegralLattices.UnaryThetaDissection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A rational cusp approached along `1/(N-i/t)`. On this curve the
modular transform has exactly real part `-N`; no perturbation of the
oscillatory phase is discarded. -/

namespace IntegralLattices.UnaryThetaCusp

open Complex Filter Topology UnaryThetaLimit UnaryThetaDissection
open scoped Real BigOperators

noncomputable def cusp (N t : ℝ) : ℂ := 1 / ((N : ℂ)-I/t)

noncomputable def scale (N t : ℝ) : ℂ := (N : ℂ)*cusp N t/t

theorem denominator_ne_zero (N : ℝ) {t : ℝ} (ht : 0 < t) : (N : ℂ)-I/t ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, ofReal_im, div_ofReal_im, I_im, zero_im, zero_sub] at this
  exact (neg_ne_zero.mpr (one_div_ne_zero ht.ne')) this

theorem cusp_ne_zero (N : ℝ) {t : ℝ} (ht : 0 < t) : cusp N t ≠ 0 :=
  one_div_ne_zero (denominator_ne_zero N ht)

theorem cusp_im_pos (N : ℝ) {t : ℝ} (ht : 0 < t) : 0 < (cusp N t).im := by
  rw [cusp, one_div, inv_im]
  simp only [sub_im, ofReal_im, div_ofReal_im, I_im, zero_sub, neg_neg]
  exact div_pos (one_div_pos.mpr ht) (normSq_pos.mpr (denominator_ne_zero N ht))

theorem scale_ne_zero {N t : ℝ} (hN : 0 < N) (ht : 0 < t) : scale N t ≠ 0 :=
  div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hN.ne') (cusp_ne_zero N ht))
    (ofReal_ne_zero.mpr ht.ne')

theorem cusp_inverse (N t : ℝ) : -1 / cusp N t = -(N : ℂ)+I/t := by
  simp [cusp, div_eq_mul_inv, sub_eq_add_neg, add_comm]

theorem scale_eq_dissection {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    scale N t = -I*(N : ℂ)^2*(cusp N t-1/N) := by
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hd := denominator_ne_zero N ht
  have hdt : (N : ℂ)*t-I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  unfold scale cusp
  field_simp [hdt]
  ring_nf
  simp [I_sq]

theorem scale_inverse {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    I / scale N t = 1/(N : ℂ)+(t : ℂ)*I := by
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hd := denominator_ne_zero N ht
  unfold scale cusp
  field_simp
  ring_nf
  simp [I_sq]
  ring

theorem tendsto_cusp {N : ℝ} (hN : 0 < N) :
    Tendsto (cusp N) atTop (𝓝 (1/(N : ℂ))) := by
  have hi : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hd : Tendsto (fun t : ℝ => (N : ℂ)-I/t) atTop (𝓝 (N : ℂ)) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hi)
  show Tendsto (fun t : ℝ => (1 : ℂ) / ((N : ℂ) - I / t)) atTop (𝓝 (1 / (N : ℂ)))
  exact (tendsto_const_nhds (x := (1 : ℂ))).div hd (ofReal_ne_zero.mpr hN.ne')

/-- Branch-safe scaling: the real multiplier is strictly positive. -/
theorem real_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ)*z)^s = (r : ℂ)^s*z^s := by
  have hr' := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr' hz), log_ofReal_mul hr hz,
    add_mul, Complex.exp_add, cpow_def_of_ne_zero hr', cpow_def_of_ne_zero hz,
    ofReal_log hr.le]

theorem theta_imaginary_reciprocal {t : ℝ} (ht : 0 < t) :
    jacobiTheta (I/(t : ℂ)) = (t : ℂ)^(1/2 : ℂ) * jacobiTheta ((t : ℂ)*I) := by
  have h := jacobiTheta₂_functional_equation 0 ((t : ℂ)*I)
  have h1 : -I*((t : ℂ)*I) = t := by ring_nf; simp [I_sq]
  have h2 : -1/((t : ℂ)*I) = I/t := by field_simp; simp [I_sq, div_eq_mul_inv]
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    h1, h2, ← jacobiTheta_eq_jacobiTheta₂] at h
  have hp : (t : ℂ)^(1/2 : ℂ) ≠ 0 := by
    simp only [ne_eq, cpow_eq_zero_iff]
    exact fun h => (ofReal_ne_zero.mpr ht.ne') h.1
  rw [h, ← mul_assoc, mul_one_div, div_self hp, one_mul]

theorem theta_cusp_transform (w : ℕ) {t : ℝ} (ht : 0 < t) :
    jacobiTheta (cusp (2*w) t) = 1/(-I*cusp (2*w) t)^(1/2 : ℂ) *
      (t : ℂ)^(1/2 : ℂ) * jacobiTheta ((t : ℂ)*I) := by
  have h := jacobiTheta₂_functional_equation 0 (cusp (2*w) t)
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    ← jacobiTheta_eq_jacobiTheta₂, cusp_inverse] at h
  have he : -((2*(w : ℝ) : ℝ) : ℂ)+I/t = 2*((-(w : ℤ) : ℤ) : ℂ)+I/t := by push_cast; ring
  rw [he, theta_add_even_int, theta_imaginary_reciprocal ht] at h
  simpa only [mul_assoc] using h

theorem theta_cusp_dissection (w : ℕ) [NeZero w] {t : ℝ} (ht : 0 < t) :
    jacobiTheta (cusp (2*w) t) = 1/(scale (2*w) t)^(1/2 : ℂ) *
      ∑ j : Fin (2*w), UnaryEvenGauss.term w (j : ℕ) *
        jacobiTheta₂ ((j : ℝ)/(2*w)) (1/(2*w : ℂ)+(t : ℂ)*I) := by
  have hw : 0 < (2*(w : ℝ)) := by exact_mod_cast Nat.mul_pos (by norm_num) (NeZero.pos w)
  rw [theta_dissection w (cusp_im_pos (2*w) ht)]
  have he : -I*(2*w : ℂ)^2*(cusp (2*w) t-1/(2*w)) = scale (2*w) t := by
    simpa only [ofReal_mul, ofReal_ofNat, ofReal_natCast] using (scale_eq_dissection hw ht).symm
  simp only [he, shiftedGaussian_poisson _ (scale_ne_zero hw ht), scale_inverse hw ht]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

end IntegralLattices.UnaryThetaCusp
