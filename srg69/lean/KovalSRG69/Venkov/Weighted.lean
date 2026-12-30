import IntegralLattices.ThetaRegrouping

/-!
# Regrouping a weighted theta series

The weighted version of `ThetaRegrouping.hasSum_thetaSeries_qSeries`: for `Q : X → ℕ` and weights
`a : X → ℂ`, the series `Σ_x a_x q^{Q x}` is the `q`-series with coefficients `Σ_{Q x = m} a_x`
(`hasSum_weighted`), so these are its `q`-expansion coefficients when its cusp function is analytic
(`ThetaRegrouping.qExpansion_coeff_eq`).
-/

open UpperHalfPlane

namespace KovalSRG69.Venkov

variable {X : Type*}

/-- The weighted theta series `Σ_x a_x q^{Q x}`. -/
noncomputable def wSeries (Q : X → ℕ) (a : X → ℂ) (τ : ℍ) : ℂ :=
  ∑' x : X, a x * Function.Periodic.qParam 1 τ ^ Q x

/-- Its coefficients: `Σ_{Q x = m} a_x`. -/
noncomputable def wCoeff (Q : X → ℕ) (a : X → ℂ) (m : ℕ) : ℂ := ∑' c : {x : X // Q x = m}, a c

/-- **Regrouping by the exponent.** -/
theorem hasSum_weighted (Q : X → ℕ) (a : X → ℂ) (τ : ℍ)
    (hs : Summable fun x : X => a x * Function.Periodic.qParam 1 τ ^ Q x) :
    HasSum (fun m : ℕ => wCoeff Q a m • Function.Periodic.qParam 1 τ ^ m) (wSeries Q a τ) := by
  unfold wSeries
  set q := Function.Periodic.qParam 1 (τ : ℂ)
  have hg : Summable ((fun x : X => a x * q ^ Q x) ∘ Equiv.sigmaFiberEquiv Q) :=
    (Equiv.sigmaFiberEquiv Q).summable_iff.2 hs
  refine ((Equiv.sigmaFiberEquiv Q).hasSum_iff.2 hs.hasSum).sigma fun m => ?_
  have e : (fun c : {x : X // Q x = m} => ((fun x : X => a x * q ^ Q x) ∘ Equiv.sigmaFiberEquiv Q) ⟨m, c⟩) =
      fun c : {x : X // Q x = m} => a c * q ^ m := by
    funext c
    show a c * q ^ Q c = a c * q ^ m
    rw [c.2]
  have h1 : Summable fun c : {x : X // Q x = m} => a c * q ^ m := by
    rw [← e]
    exact hg.sigma_factor m
  have h2 : Summable fun c : {x : X // Q x = m} => a c :=
    (summable_mul_right_iff (pow_ne_zero m (Function.Periodic.qParam_ne_zero _))).1 h1
  rw [e]
  simpa [wCoeff, smul_eq_mul] using h2.hasSum.mul_right (q ^ m)

/-- The coefficient of an exponent whose fiber is a single point `x₀`. -/
theorem wCoeff_of_unique (Q : X → ℕ) (a : X → ℂ) (m : ℕ) (x₀ : X) (h₀ : Q x₀ = m)
    (h : ∀ x, Q x = m → x = x₀) : wCoeff Q a m = a x₀ := by
  have : Unique {x : X // Q x = m} := ⟨⟨⟨x₀, h₀⟩⟩, fun c => Subtype.ext (h c c.2)⟩
  rw [wCoeff, tsum_fintype, Fintype.sum_unique]
  exact congrArg a (h _ (default : {x : X // Q x = m}).2)

end KovalSRG69.Venkov
