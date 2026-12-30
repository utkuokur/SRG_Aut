import IntegralLattices.UnaryThetaCusp

/-! Signed unary Gauss evaluation by two exact expansions along a
rational cusp. The phase is fixed by the principal logarithm at -i.
The lattice signature theorem is not an input. -/

namespace IntegralLattices.UnaryEvenGaussSign

open Complex Filter Topology UnaryThetaLimit UnaryThetaDissection UnaryThetaCusp UnaryEvenGauss
  GaussCharacter
open scoped Real BigOperators

theorem cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z^(1/2 : ℂ) ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl hz)

theorem inverse_neg_I_half : 1/(-I)^(1/2 : ℂ) = zeta := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I,
    one_div, ← Complex.exp_neg, zeta, phase_integerClass]
  congr 1
  push_cast
  ring

theorem inverse_half_phase {N : ℝ} (hN : 0 < N) :
    1/(-I/(N : ℂ))^(1/2 : ℂ) = zeta*(Real.sqrt N : ℂ) := by
  have he : -I/(N : ℂ) = ((N⁻¹ : ℝ) : ℂ)*(-I) := by push_cast; ring
  have hr : ((N⁻¹ : ℝ) : ℂ)^(1/2 : ℂ) = (Real.sqrt N : ℂ)⁻¹ := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (inv_nonneg.mpr hN.le), ← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv]
  rw [he, real_mul_cpow (inv_pos.mpr hN) (neg_ne_zero.mpr I_ne_zero), hr,
    one_div, mul_inv_rev, inv_inv, ← one_div, inverse_neg_I_half]

noncomputable def residueTheta (w : ℕ) (t : ℝ) : ℂ :=
  ∑ j : Fin (2*w), term w (j : ℕ) *
    jacobiTheta₂ ((j : ℝ)/(2*w)) (1/(2*w : ℂ)+(t : ℂ)*I)

theorem tendsto_residueTheta (w : ℕ) [NeZero w] :
    Tendsto (residueTheta w) atTop (𝓝 (gauss (unaryNorm w))) := by
  rw [gauss_eq_fin_sum]
  unfold residueTheta
  apply tendsto_finsetSum
  intro j _
  have h := (tendsto_theta_vertical ((j : ℝ)/(2*w)) (1/(2*w))).const_mul (term w (j : ℕ))
  simpa only [ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_natCast, mul_one] using h

theorem residueTheta_exact (w : ℕ) [NeZero w] {t : ℝ} (ht : 0 < t) :
    residueTheta w t =
      ((2*w : ℂ)*cusp (2*w) t)^(1/2 : ℂ) /
        (-I*cusp (2*w) t)^(1/2 : ℂ) * jacobiTheta ((t : ℂ)*I) := by
  have hw : 0 < 2*(w : ℝ) := by exact_mod_cast Nat.mul_pos (by norm_num) (NeZero.pos w)
  have hs := scale_ne_zero hw ht
  have hc := cusp_ne_zero (2*w) ht
  have hsp := cpow_half_ne_zero hs
  have hcp := cpow_half_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hc)
  have h := (theta_cusp_dissection w ht).symm.trans (theta_cusp_transform w ht)
  change 1/(scale (2*w) t)^(1/2 : ℂ) * residueTheta w t = _ at h
  have he : ((t : ℂ)*scale (2*w) t)^(1/2 : ℂ) =
      (t : ℂ)^(1/2 : ℂ)*(scale (2*w) t)^(1/2 : ℂ) :=
    real_mul_cpow ht hs (1/2 : ℂ)
  have htScale : (t : ℂ)*scale (2*w) t = (2*w : ℂ)*cusp (2*w) t := by
    unfold scale
    push_cast
    field_simp [ofReal_ne_zero.mpr ht.ne']
  rw [htScale] at he
  rw [he]
  field_simp at h ⊢
  linear_combination h

theorem tendsto_cusp_factor {N : ℝ} (hN : 0 < N) :
    Tendsto (fun t : ℝ => ((N : ℂ)*cusp N t)^(1/2 : ℂ) /
      (-I*cusp N t)^(1/2 : ℂ)) atTop (𝓝 (zeta*(Real.sqrt N : ℂ))) := by
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  have hn : Tendsto (fun t : ℝ => (N : ℂ)*cusp N t) atTop (𝓝 1) := by
    simpa only [mul_one_div, div_self hNc] using (tendsto_cusp hN).const_mul (N : ℂ)
  have hd : Tendsto (fun t : ℝ => -I*cusp N t) atTop (𝓝 (-I/(N : ℂ))) := by
    simpa only [mul_one_div] using (tendsto_cusp hN).const_mul (-I)
  have hslit : -I/(N : ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simp only [div_ofReal_im, neg_im, I_im]
    exact div_ne_zero (by norm_num) hN.ne'
  have h := (hn.cpow (tendsto_const_nhds (x := (1/2 : ℂ)))
    (by simp : (1 : ℂ) ∈ slitPlane)).div
    (hd.cpow (tendsto_const_nhds (x := (1/2 : ℂ))) hslit)
    (cpow_half_ne_zero (div_ne_zero (neg_ne_zero.mpr I_ne_zero) hNc))
  simpa only [one_cpow, inverse_half_phase hN] using! h

/-- Every positive weight, with the positive eighth-root phase. -/
theorem signedEvaluation (w : ℕ) [NeZero w] : SignedEvaluation w := by
  have hw : 0 < 2*(w : ℝ) := by exact_mod_cast Nat.mul_pos (by norm_num) (NeZero.pos w)
  have h := (tendsto_cusp_factor hw).mul tendsto_theta_imaginary
  have h' : Tendsto (residueTheta w) atTop (𝓝 (zeta*(Real.sqrt (2*(w : ℝ)) : ℂ))) := by
    apply (show Tendsto (fun t : ℝ =>
      ((2*w : ℂ)*cusp (2*w) t)^(1/2 : ℂ) /
        (-I*cusp (2*w) t)^(1/2 : ℂ) * jacobiTheta ((t : ℂ)*I)) atTop
          (𝓝 (zeta*(Real.sqrt (2*(w : ℝ)) : ℂ))) from
            by simpa only [mul_one, ofReal_mul, ofReal_ofNat, ofReal_natCast] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (residueTheta_exact w ht).symm
  exact tendsto_nhds_unique (tendsto_residueTheta w) h'

end IntegralLattices.UnaryEvenGaussSign
