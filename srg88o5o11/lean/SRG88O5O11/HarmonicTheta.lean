import IntegralLattices.GaussianPoisson
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Poisson summation with a polynomial weight (harmonic theta series)

For a real positive definite `M`, `c` with `Re c > 0` and a complex vector `w` isotropic for `M⁻¹`
(`wᵀ M⁻¹ w = 0`), `harmonic_poisson`:

  `Σ_x (w·x)^d e^{−π c xᵀMx} = c^{−n/2} / √det M · (−i/c)^d · Σ_y (wᵀ M⁻¹ y)^d e^{−π yᵀM⁻¹y / c}`.

Proof: `gaussian_poisson` of IntegralLattices with the linear term `ℓ = t w`; on the dual side
`(y + i t w)ᵀ M⁻¹ (y + i t w) = yᵀM⁻¹y + 2 i t wᵀM⁻¹y` (isotropy), so both sides are power series in `t`
(the exponential series, summed absolutely over the lattice), and the coefficients of `t^d` agree.

Use: with `M` unimodular this is the transformation law of weight `n/2 + d` of the theta
series with the harmonic weight `(w·x)^d` — Venkov's argument (`d = 2`) and the 4-design property of the minimal
shell of the Leech lattice (`d = 4`).
-/

namespace SRG88O5O11.HarmonicTheta

open Complex Matrix IntegralLattices.GaussianPoisson
open scoped Real

variable {n : ℕ}

/-- The bilinear form `wᵀ N z`. -/
noncomputable def bil (N : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℂ) : ℂ := ∑ i, ∑ j, w i * (N i j : ℂ) * z j

theorem bil_comm {N : Matrix (Fin n) (Fin n) ℝ} (hN : Nᵀ = N) (w z : Fin n → ℂ) :
    bil N w z = bil N z w := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : N i j = N j i := (congrFun (congrFun hN.symm i) j).trans (Matrix.transpose_apply N i j)
  rw [h]
  ring

/-- `(y + t w)ᵀ N (y + t w) = yᵀNy + 2 t wᵀNy + t² wᵀNw` for symmetric `N`. -/
theorem quad_add_smul {N : Matrix (Fin n) (Fin n) ℝ} (hN : Nᵀ = N) (y w : Fin n → ℂ) (t : ℂ) :
    quad N (fun i => y i + t * w i) = quad N y + 2 * t * bil N w y + t ^ 2 * quad N w := by
  have h1 : quad N (fun i => y i + t * w i) =
      quad N y + t * (bil N w y + bil N y w) + t ^ 2 * quad N w := by
    unfold quad bil
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, bil_comm hN y w]
  ring

/-- The exponential series of one term: `e^{a + b t} = Σ_k e^a b^k / k! · t^k`. -/
theorem hasSum_exp_linear (a b t : ℂ) :
    HasSum (fun k : ℕ => cexp a * (b ^ k / k.factorial) * t ^ k) (cexp (a + b * t)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (b * t)
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h2 := h.mul_left (cexp a)
  rw [← Complex.exp_add] at h2
  convert h2 using 1
  funext k
  rw [mul_pow]
  ring

/-! ### Absolute summability and the power series in the linear parameter -/

section Generic

variable {N : Matrix (Fin n) (Fin n) ℝ}

/-- The Gaussian factor `e^{−π c xᵀNx}`. -/
noncomputable def gfac (N : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (x : Fin n → ℤ) : ℂ :=
  cexp (-π * c * quad N (fun i => (x i : ℂ)))

/-- The coefficient of `t^k`: `Σ_x e^{−π c xᵀNx} (β v·x)^k / k!`. -/
noncomputable def coef (N : Matrix (Fin n) (Fin n) ℝ) (c β : ℂ) (v : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑' x : Fin n → ℤ, gfac N c x * ((β * dotC v x) ^ k / k.factorial)

theorem norm_dotC_le (v : Fin n → ℂ) (x : Fin n → ℤ) : ‖dotC v x‖ ≤ ∑ i, ‖v i‖ * |(x i : ℝ)| := by
  unfold dotC
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_intCast]

/-- `e^{r |a|} ≤ e^{r a} + e^{−r a}`. -/
theorem exp_abs_le (a : ℝ) : Real.exp |a| ≤ Real.exp a + Real.exp (-a) := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [Real.exp_pos (-a)]
  · rw [h]; linarith [Real.exp_pos a]

/-- **Absolute summability against an exponential of a linear form.** -/
theorem summable_gfac_exp (hN : N.PosDef) {c : ℂ} (hc : 0 < c.re) (v : Fin n → ℂ) {r : ℝ}
    (hr : 0 ≤ r) : Summable fun x : Fin n → ℤ => ‖gfac N c x‖ * Real.exp (r * ‖dotC v x‖) := by
  classical
  -- the bounding family: one Gaussian with a real linear term for each sign pattern
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let ℓ : (Fin n → Bool) → Fin n → ℂ := fun ε i => ((sgn (ε i) * r * ‖v i‖ / (2 * π) : ℝ) : ℂ)
  have hsum : ∀ ε, Summable fun x : Fin n → ℤ =>
      ‖cexp (-π * c * quad N (fun i => (x i : ℂ)) + 2 * π * dotC (ℓ ε) x)‖ :=
    fun ε => (summable_norm_iff).2 (summable_gaussian hN hc (ℓ ε))
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    (summable_sum (s := Finset.univ) fun ε _ => hsum ε)
  -- pointwise bound
  have h1 : Real.exp (r * ‖dotC v x‖) ≤ Real.exp (∑ i, r * ‖v i‖ * |(x i : ℝ)|) := by
    apply Real.exp_le_exp.2
    rw [show ∑ i, r * ‖v i‖ * |(x i : ℝ)| = r * ∑ i, ‖v i‖ * |(x i : ℝ)| by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    exact mul_le_mul_of_nonneg_left (norm_dotC_le v x) hr
  have h2 : Real.exp (∑ i, r * ‖v i‖ * |(x i : ℝ)|) ≤
      ∑ ε : Fin n → Bool, Real.exp (∑ i, sgn (ε i) * r * ‖v i‖ * (x i : ℝ)) := by
    rw [Real.exp_sum]
    have hprod : ∏ i, Real.exp (r * ‖v i‖ * |(x i : ℝ)|) ≤
        ∏ i, ∑ b : Bool, Real.exp (sgn b * r * ‖v i‖ * (x i : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      have hrv : 0 ≤ r * ‖v i‖ := by positivity
      have := exp_abs_le (r * ‖v i‖ * (x i : ℝ))
      rw [abs_mul, abs_of_nonneg hrv] at this
      simpa [sgn, Fintype.sum_bool, add_comm, neg_mul] using this
    refine hprod.trans (le_of_eq ?_)
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Real.exp_sum]
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  unfold gfac
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.add_re, dotC, ℓ]
  congr 1
  rw [show (2 * (π : ℂ) * ∑ i, ((sgn (ε i) * r * ‖v i‖ / (2 * π) : ℝ) : ℂ) * (x i : ℂ)) =
      ((2 * π * ∑ i, (sgn (ε i) * r * ‖v i‖ / (2 * π)) * (x i : ℝ) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- **The power series in the linear parameter.**  For every `t`,
`Σ_x e^{−π c xᵀNx + β (v·x) t} = Σ_k coef_k t^k`. -/
theorem hasSum_coef (hN : N.PosDef) {c : ℂ} (hc : 0 < c.re) (β : ℂ) (v : Fin n → ℂ) (t : ℂ) :
    HasSum (fun k => coef N c β v k * t ^ k)
      (∑' x : Fin n → ℤ, cexp (-π * c * quad N (fun i => (x i : ℂ)) + β * dotC v x * t)) := by
  set F : (Fin n → ℤ) × ℕ → ℂ := fun p =>
    gfac N c p.1 * ((β * dotC v p.1) ^ p.2 / p.2.factorial) * t ^ p.2 with hFdef
  have hk : ∀ x, HasSum (fun k => F (x, k))
      (cexp (-π * c * quad N (fun i => (x i : ℂ)) + β * dotC v x * t)) := fun x => by
    simpa [F, gfac] using hasSum_exp_linear (-π * c * quad N (fun i => (x i : ℂ))) (β * dotC v x) t
  have hFn : ∀ x k, ‖F (x, k)‖ = ‖gfac N c x‖ * (‖β * dotC v x * t‖ ^ k / k.factorial) := by
    intro x k
    simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    ring_nf
  have hnorm : Summable fun p => ‖F p‖ := by
    rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
    refine ⟨fun x => ?_, ?_⟩
    · simp only [hFn]
      exact (Real.summable_pow_div_factorial _).mul_left _
    · have h : ∀ x, ∑' k, ‖F (x, k)‖ = ‖gfac N c x‖ * Real.exp (‖β‖ * ‖t‖ * ‖dotC v x‖) := by
        intro x
        simp only [hFn]
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        congr 2
        rw [norm_mul, norm_mul]
        ring_nf
      simp only [h]
      exact summable_gfac_exp hN hc v (by positivity)
  have hF : Summable F := hnorm.of_norm
  have h1 := hF.hasSum.prod_fiberwise hk
  have hx : ∀ k, HasSum (fun x => F (x, k)) (coef N c β v k * t ^ k) := by
    intro k
    have hs : Summable fun x => F (x, k) := hF.comp_injective (Prod.mk_left_injective k)
    have := hs.hasSum
    convert this using 1
    rw [coef, ← tsum_mul_right]
  have hS' : HasSum (fun q : ℕ × (Fin n → ℤ) => F q.swap) (∑' p, F p) :=
    (Equiv.prodComm ℕ (Fin n → ℤ)).hasSum_iff.2 hF.hasSum
  have h2 := hS'.prod_fiberwise hx
  rw [h1.tsum_eq]
  exact h2

end Generic

/-! ### Uniqueness of power-series coefficients -/

/-- If `Σ_k a_k t^k` and `Σ_k b_k t^k` have the same sum for every `t`, then `a = b`. -/
theorem coef_unique {a b : ℕ → ℂ} {f : ℂ → ℂ} (ha : ∀ t, HasSum (fun k => a k * t ^ k) (f t))
    (hb : ∀ t, HasSum (fun k => b k * t ^ k) (f t)) : a = b := by
  have hps : ∀ {a : ℕ → ℂ}, (∀ t, HasSum (fun k => a k * t ^ k) (f t)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    intro a ha
    refine ⟨1, ?_⟩
    refine ⟨?_, by norm_num, fun {y} _ => ?_⟩
    · have h1 : Filter.Tendsto (fun k => ‖FormalMultilinearSeries.ofScalars ℂ a k‖ * ((1 : NNReal) : ℝ) ^ k)
          Filter.atTop (nhds 0) := by
        have := (ha 1).summable.tendsto_atTop_zero
        simpa [FormalMultilinearSeries.ofScalars_norm] using this.norm
      have := FormalMultilinearSeries.le_radius_of_tendsto _ h1
      simpa using this
    · rw [zero_add]
      convert ha y using 1
      funext k
      simp [smul_eq_mul, mul_comm]
  have h := (hps ha).eq_formalMultilinearSeries (hps hb)
  funext k
  have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p k (fun _ => (1 : ℂ))) h
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using this

/-! ### The harmonic Poisson formula -/

/-- **Poisson summation with the harmonic weight `(w·x)^d`**, `w` isotropic for `M⁻¹`. -/
theorem harmonic_poisson {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ} (hc : 0 < c.re)
    (w : Fin n → ℂ) (hw : quad M⁻¹ w = 0) (d : ℕ) :
    ∑' x : Fin n → ℤ, (dotC w x) ^ d * gfac M c x =
      (1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt M.det : ℂ) * (-I / c) ^ d *
        ∑' y : Fin n → ℤ, (bil M⁻¹ w (fun i => (y i : ℂ))) ^ d * gfac M⁻¹ (1 / c) y := by
  classical
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hc' : 0 < (1 / c).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos hc (Complex.normSq_pos.2 hc0)
  have hMi : M⁻¹.PosDef := hM.inv
  have hsym : (M⁻¹)ᵀ = M⁻¹ := transpose_eq_of_posDef hMi
  set K : ℂ := (1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt M.det : ℂ) with hK
  -- the vector `v = M⁻¹ᵀ w` with `bil M⁻¹ w y = v · y`
  set v : Fin n → ℂ := fun j => ∑ i, w i * ((M⁻¹ i j : ℝ) : ℂ) with hv
  have hbil : ∀ y : Fin n → ℤ, bil M⁻¹ w (fun i => (y i : ℂ)) = dotC v y := by
    intro y
    unfold bil dotC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv, Finset.sum_mul]
  -- both sides as power series in `t`
  have hL : ∀ t, HasSum (fun k => coef M c (2 * π) w k * t ^ k)
      (∑' x : Fin n → ℤ, cexp (-π * c * quad M (fun i => (x i : ℂ)) + 2 * π * dotC (t • w) x)) := by
    intro t
    have := hasSum_coef hM hc (2 * π) w t
    convert this using 3 with x
    congr 1
    simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∀ t, HasSum (fun k => (K * coef M⁻¹ (1 / c) (-2 * π * I / c) v k) * t ^ k)
      (K * ∑' y : Fin n → ℤ, cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ) + I * (t • w) i))) := by
    intro t
    have := (hasSum_coef hMi hc' (-2 * π * I / c) v t).mul_left K
    convert this using 2 with k
    · ring
    · refine tsum_congr fun y => ?_
      congr 1
      have hq := quad_add_smul hsym (fun i => (y i : ℂ)) w (I * t)
      rw [hw, mul_zero, add_zero, hbil y] at hq
      have hfun : (fun i => (y i : ℂ) + I * (t • w) i) = fun i => (y i : ℂ) + I * t * w i := by
        funext i; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hfun, hq]
      field_simp
      ring
  have heq : ∀ t, HasSum (fun k => (K * coef M⁻¹ (1 / c) (-2 * π * I / c) v k) * t ^ k)
      (∑' x : Fin n → ℤ, cexp (-π * c * quad M (fun i => (x i : ℂ)) + 2 * π * dotC (t • w) x)) := by
    intro t
    rw [gaussian_poisson hM hc (t • w)]
    exact hR t
  have hcoef := congrFun (coef_unique hL heq) d
  -- unfold the coefficients
  simp only [coef] at hcoef
  have hL' : ∑' x : Fin n → ℤ, gfac M c x * ((2 * π * dotC w x) ^ d / d.factorial) =
      (2 * π) ^ d / d.factorial * ∑' x : Fin n → ℤ, (dotC w x) ^ d * gfac M c x := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [mul_pow]; ring
  have hR' : ∑' y : Fin n → ℤ, gfac M⁻¹ (1 / c) y * ((-2 * π * I / c * dotC v y) ^ d / d.factorial) =
      (2 * π) ^ d / d.factorial * (-I / c) ^ d *
        ∑' y : Fin n → ℤ, (bil M⁻¹ w (fun i => (y i : ℂ))) ^ d * gfac M⁻¹ (1 / c) y := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [hbil y, show -2 * π * I / c * dotC v y = (2 * π) * (-I / c) * dotC v y by ring, mul_pow, mul_pow]
    ring
  rw [hL', hR'] at hcoef
  have h2 : (2 * (π : ℂ)) ^ d / d.factorial ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hf : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    exact div_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) hf
  have h3 : (2 * (π : ℂ)) ^ d / d.factorial * ∑' x : Fin n → ℤ, (dotC w x) ^ d * gfac M c x =
      (2 * (π : ℂ)) ^ d / d.factorial * (K * (-I / c) ^ d *
        ∑' y : Fin n → ℤ, (bil M⁻¹ w (fun i => (y i : ℂ))) ^ d * gfac M⁻¹ (1 / c) y) := by
    rw [hcoef]; ring
  exact mul_left_cancel₀ h2 h3

end SRG88O5O11.HarmonicTheta
