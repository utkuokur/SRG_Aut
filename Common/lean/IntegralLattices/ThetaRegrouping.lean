import Mathlib.NumberTheory.ModularForms.QExpansion

/-! Regrouping a theta series by the value of the exponent. For an arbitrary
index type `X` and `Q : X → ℕ` (half the norm on a lattice), the theta series
`∑ x, q ^ Q x` with `q = Function.Periodic.qParam 1 τ = exp (2 π i τ)` regroups as the `q`-series
`∑ m, r m q ^ m` whose coefficient `r m = repCoeff Q m` is the representation
number `#{x | Q x = m}`; the regrouping only needs summability of the
original series. When the `cuspFunction` of the theta series is analytic at
`0`, Mathlib's `UpperHalfPlane.qExpansion 1` has exactly these coefficients.
Everything is abstract in `Q`. -/

namespace IntegralLattices.ThetaRegrouping

open UpperHalfPlane
open scoped Real

variable {X : Type*}

/-- The theta series of the exponent function `Q` at `τ`: `∑ x, Function.Periodic.qParam 1 τ ^ Q x`. -/
noncomputable def thetaSeries (Q : X → ℕ) (τ : ℍ) : ℂ := ∑' x : X, Function.Periodic.qParam 1 τ ^ Q x

/-- The representation number of `m` as a (possibly infinite) sum of ones over
the fiber `Q x = m`. -/
noncomputable def repCoeff (Q : X → ℕ) (m : ℕ) : ℂ := ∑' _ : {x : X // Q x = m}, (1 : ℂ)

/-- The representation number is the cardinality of the fiber (`Nat.card`,
which is `0` for an infinite fiber, matching the non-summable `tsum`). -/
theorem repCoeff_eq_card (Q : X → ℕ) (m : ℕ) :
    repCoeff Q m = Nat.card {x : X // Q x = m} := by
  simp [repCoeff]

/-- If the fiber `Q x = 0` is a singleton then `repCoeff Q 0 = 1`. -/
theorem repCoeff_zero_of_unique (Q : X → ℕ) (h : ∀ x y, Q x = 0 → Q y = 0 → x = y) (x₀ : X)
    (h₀ : Q x₀ = 0) : repCoeff Q 0 = 1 := by
  have : Subsingleton {x : X // Q x = 0} := ⟨fun a b => Subtype.ext (h a b a.2 b.2)⟩
  have : Nonempty {x : X // Q x = 0} := ⟨⟨x₀, h₀⟩⟩
  rw [repCoeff_eq_card, Nat.card_unique, Nat.cast_one]

/-- Absolute summability of the theta series follows from summability of the
real series `∑ x, ‖Function.Periodic.qParam 1 τ‖ ^ Q x`. -/
theorem summable_of_summable_norm (Q : X → ℕ) (τ : ℍ)
    (hn : Summable (fun x : X => ‖Function.Periodic.qParam 1 τ‖ ^ Q x)) :
    Summable (fun x : X => Function.Periodic.qParam 1 τ ^ Q x) :=
  Summable.of_norm (by simpa [norm_pow] using hn)

/-- Regrouping: the theta series is the `q`-series with coefficients `repCoeff Q m`. -/
theorem hasSum_thetaSeries_qSeries (Q : X → ℕ) (τ : ℍ)
    (hs : Summable (fun x : X => Function.Periodic.qParam 1 τ ^ Q x)) :
    HasSum (fun m : ℕ => repCoeff Q m • Function.Periodic.qParam 1 τ ^ m) (thetaSeries Q τ) := by
  unfold thetaSeries
  have hg : Summable ((fun x : X => Function.Periodic.qParam 1 τ ^ Q x) ∘ Equiv.sigmaFiberEquiv Q) :=
    (Equiv.sigmaFiberEquiv Q).summable_iff.2 hs
  refine ((Equiv.sigmaFiberEquiv Q).hasSum_iff.2 hs.hasSum).sigma fun m => ?_
  have hfib : ∀ c : {x : X // Q x = m}, Q (Equiv.sigmaFiberEquiv Q ⟨m, c⟩) = m := fun c => c.2
  have h1 : Summable (fun c : {x : X // Q x = m} => Function.Periodic.qParam 1 τ ^ Q (Equiv.sigmaFiberEquiv Q ⟨m, c⟩)) :=
    hg.sigma_factor m
  simp only [hfib] at h1
  have h2 : Summable (fun _ : {x : X // Q x = m} => (1 : ℂ)) :=
    (summable_mul_right_iff (pow_ne_zero m (Function.Periodic.qParam_ne_zero _))).1
      (by simpa using h1)
  show HasSum (fun c : {x : X // Q x = m} => Function.Periodic.qParam 1 τ ^ Q (Equiv.sigmaFiberEquiv Q ⟨m, c⟩)) _
  simp only [hfib]
  simpa [repCoeff, smul_eq_mul] using h2.hasSum.mul_right (Function.Periodic.qParam 1 τ ^ m)

/-- Coefficient identification: if `f τ = ∑ m, c m q ^ m` on `ℍ` and the cusp
function of `f` is analytic at `0`, then the `q`-expansion of `f` has
coefficients `c`. -/
theorem qExpansion_coeff_eq {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hfanalytic : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ => c m • Function.Periodic.qParam 1 τ ^ m) (f τ)) (m : ℕ) :
    (qExpansion 1 f).coeff m = c m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos hfanalytic hf).hasFPowerSeriesAt
  have h2 := hfanalytic.hasFPowerSeriesAt
  have h3 := congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [qExpansion_coeff, h3, div_eq_inv_mul]

/-- The `q`-expansion of the theta series has the representation numbers as
coefficients. -/
theorem qExpansion_coeff_thetaSeries (Q : X → ℕ)
    (hs : ∀ τ : ℍ, Summable (fun x : X => Function.Periodic.qParam 1 τ ^ Q x))
    (hfanalytic : AnalyticAt ℂ (cuspFunction 1 (thetaSeries Q)) 0) (m : ℕ) :
    (qExpansion 1 (thetaSeries Q)).coeff m = repCoeff Q m :=
  qExpansion_coeff_eq hfanalytic (fun τ => hasSum_thetaSeries_qSeries Q τ (hs τ)) m

/-- `Function.Periodic.qParam 1` is `1`-periodic. -/
theorem qParam_one_add_one (w : ℂ) : Function.Periodic.qParam 1 (w + 1) = Function.Periodic.qParam 1 w := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one,
    Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- `1`-periodicity of the theta series in the form used by Mathlib's
`UpperHalfPlane.hasSum_qExpansion`. -/
theorem thetaSeries_periodic (Q : X → ℕ) :
    Function.Periodic (thetaSeries Q ∘ UpperHalfPlane.ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw,
      thetaSeries, coe_mk, qParam_one_add_one]
  · have hw' : w.im ≤ 0 := not_lt.1 hw
    have hw1 : (w + 1).im ≤ 0 := by simpa using hw'
    simp only [Function.comp_apply, ofComplex_apply_eq_of_im_nonpos hw1 hw']

end IntegralLattices.ThetaRegrouping
