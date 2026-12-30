import IntegralLattices.LatticeGramBasis
import IntegralLattices.ThetaRegrouping
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Algebra.Order.Archimedean

/-! The analytic side of the lattice theta series. For an integer matrix `M`
with even diagonal whose rational form is positive definite, the quadratic
form `normZ M x = xᵀ M x` takes even nonnegative integer values, vanishing
only at `0`; its real extension is positive definite (density of `ℚⁿ`, then
nondegeneracy) and hence coercive by compactness of the sphere. Coercivity
dominates the theta terms `q ^ (normZ M x / 2)` by a summable Gaussian, which
gives absolute convergence, holomorphy on `ℍ` (locally uniform limits of
holomorphic functions), boundedness at `i∞`, analyticity of the cusp function
at `0`, and so the `q`-expansion coefficients `1` and `#{x | normZ M x = 2}`.
Specialised to the Gram matrix of a positive even unimodular lattice, the
first coefficient is the root count. -/

namespace IntegralLattices.LatticeThetaAnalytic

open UpperHalfPlane
open scoped Real Manifold Matrix

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)

/-- The integer quadratic form `xᵀ M x`. -/
def normZ (x : Fin n → ℤ) : ℤ := ∑ i, ∑ j, x i * M i j * x j

theorem normZ_cast (R : Type*) [Ring R] (x : Fin n → ℤ) :
    (normZ M x : R) = ∑ i, ∑ j, (x i : R) * (M i j : R) * (x j : R) := by
  simp [normZ]

theorem normZ_zero : normZ M 0 = 0 := by
  simp [normZ]

theorem dotProduct_mulVec_eq {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (x y : Fin n → R) : x ⬝ᵥ (A *ᵥ y) = ∑ i, ∑ j, x i * A i j * y j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Positive definiteness of the rational form forces symmetry of `M`. -/
theorem isSymm_of_posDef (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) : M.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have h := hM.1.apply i j
  rw [star_trivial, Matrix.map_apply, Matrix.map_apply] at h
  exact_mod_cast h

/-- Even diagonal and symmetry make the quadratic form even. -/
theorem normZ_even (hsymm : M.IsSymm) (heven : ∀ i, Even (M i i)) (x : Fin n → ℤ) :
    Even (normZ M x) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have key : ((normZ M x : ℤ) : ZMod 2) = 0 := by
    rw [normZ_cast, ← Finset.sum_product' _ _ fun i j => (x i : ZMod 2) * M i j * x j]
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (fun p _ => Finset.mem_univ _) ?_
    · intro p _
      show (x p.1 : ZMod 2) * M p.1 p.2 * x p.2 + (x p.2 : ZMod 2) * M p.2 p.1 * x p.1 = 0
      rw [hsymm.apply p.1 p.2]
      linear_combination ((x p.1 : ZMod 2) * M p.1 p.2 * x p.2) * h2
    · intro p _ hne heq
      apply hne
      show (x p.1 : ZMod 2) * M p.1 p.2 * x p.2 = 0
      have h12 : p.2 = p.1 := congrArg Prod.fst heq
      obtain ⟨k, hk⟩ := heven p.1
      rw [h12, hk]
      push_cast
      linear_combination ((x p.1 : ZMod 2) * x p.1 * k) * h2
    · intro p _
      rfl
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (normZ M x) 2).mp key
  rw [even_iff_two_dvd]
  simpa using this

theorem normQ_nonneg (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (q : Fin n → ℚ) :
    0 ≤ ∑ i, ∑ j, q i * (M i j : ℚ) * q j := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hM.dotProduct_mulVec_pos hq
    rw [star_trivial, dotProduct_mulVec_eq] at h
    simpa only [Matrix.map_apply] using h.le

theorem normZ_pos (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) {x : Fin n → ℤ} (hx : x ≠ 0) :
    0 < normZ M x := by
  have hxq : (fun i => (x i : ℚ)) ≠ 0 := by
    intro h0
    apply hx
    funext i
    simpa using congrFun h0 i
  have h := hM.dotProduct_mulVec_pos hxq
  rw [star_trivial, dotProduct_mulVec_eq] at h
  simp only [Matrix.map_apply] at h
  rw [← normZ_cast] at h
  exact_mod_cast h

theorem normZ_nonneg (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (x : Fin n → ℤ) :
    0 ≤ normZ M x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [normZ_zero]
  · exact (normZ_pos M hM hx).le

theorem normZ_eq_zero_iff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (x : Fin n → ℤ) :
    normZ M x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, normZ_zero]⟩
  by_contra hx
  exact (normZ_pos M hM hx).ne' h

/-- Half the quadratic form, as a natural number. -/
def halfNorm (x : Fin n → ℤ) : ℕ := (normZ M x / 2).toNat

theorem two_mul_halfNorm (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (x : Fin n → ℤ) : 2 * (halfNorm M x : ℤ) = normZ M x := by
  have hev := normZ_even M (isSymm_of_posDef M hM) heven x
  have hnn := normZ_nonneg M hM x
  unfold halfNorm
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num)),
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp hev)]

theorem halfNorm_eq_zero_iff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) (x : Fin n → ℤ) : halfNorm M x = 0 ↔ x = 0 := by
  rw [← normZ_eq_zero_iff M hM]
  have h := two_mul_halfNorm M hM heven x
  omega

theorem halfNorm_eq_one_iff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) (x : Fin n → ℤ) : halfNorm M x = 1 ↔ normZ M x = 2 := by
  have h := two_mul_halfNorm M hM heven x
  omega

/-! ### The real form: positive definiteness and coercivity -/

/-- The real quadratic form. -/
def normR (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, x i * (M i j : ℝ) * x j

theorem normR_intCast (x : Fin n → ℤ) : normR M (fun i => (x i : ℝ)) = normZ M x := by
  rw [normZ_cast]
  rfl

theorem continuous_normR : Continuous (normR M) := by
  unfold normR
  fun_prop

theorem normR_smul (c : ℝ) (x : Fin n → ℝ) : normR M (c • x) = c ^ 2 * normR M x := by
  simp only [normR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Nonnegativity on `ℝⁿ` by density of `ℚⁿ`. -/
theorem normR_nonneg (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (x : Fin n → ℝ) :
    0 ≤ normR M x := by
  have hd : DenseRange (Pi.map fun _ : Fin n => (Rat.cast : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on x (isClosed_le continuous_const (continuous_normR M)) fun q => ?_
  have h : normR M (Pi.map (fun _ : Fin n => (Rat.cast : ℚ → ℝ)) q) =
      ((∑ i, ∑ j, q i * (M i j : ℚ) * q j : ℚ) : ℝ) := by
    simp [normR, Pi.map]
  rw [h]
  exact_mod_cast normQ_nonneg M hM q

theorem det_map_real : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) M).symm

theorem det_ne_zero (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) : M.det ≠ 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  rw [LatticeGramBasis.det_map_int] at h
  exact_mod_cast h.ne_zero

theorem isHermitian_real (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) :
    (M.map (Int.cast : ℤ → ℝ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial, Matrix.map_apply, Matrix.map_apply, (isSymm_of_posDef M hM).apply i j]

theorem posSemidef_real (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) :
    (M.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_real M hM) fun x => ?_
  rw [star_trivial, dotProduct_mulVec_eq]
  simpa only [Matrix.map_apply] using! normR_nonneg M hM x

/-- The real matrix is positive definite: semidefinite plus nondegenerate. -/
theorem posDef_real (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) :
    (M.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hpsd := posSemidef_real M hM
  have hdet : (M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_real]
    exact_mod_cast det_ne_zero M hM
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_real M hM) fun x hx => ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => hx ?_
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet (hpsd.dotProduct_mulVec_zero_iff.mp h0.symm)

theorem normR_pos (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < normR M x := by
  have h := (posDef_real M hM).dotProduct_mulVec_pos hx
  rw [star_trivial, dotProduct_mulVec_eq] at h
  simpa only [Matrix.map_apply] using! h

theorem sum_sq_pos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi'))⟩

/-- Coercivity: the real form dominates a positive multiple of the Euclidean norm squared. -/
theorem exists_coercive (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin n → ℝ, lam * ∑ i, x i ^ 2 ≤ normR M x := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [normR]⟩
  · let S : Set (Fin n → ℝ) := {y | ∑ i, y i ^ 2 = 1}
    have hcont : Continuous fun y : Fin n → ℝ => ∑ i, y i ^ 2 := by fun_prop
    have hclosed : IsClosed S := isClosed_eq hcont continuous_const
    have hbdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun y hy => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      calc y i ^ 2 ≤ ∑ j, y j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        _ = 1 := hy
    have hcompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    obtain ⟨i₀⟩ := hn
    have hne : S.Nonempty := ⟨Pi.single i₀ 1, by simp [S, Pi.single_apply]⟩
    obtain ⟨y₀, hy₀S, hy₀min⟩ := hcompact.exists_isMinOn hne (continuous_normR M).continuousOn
    have hy₀ne : y₀ ≠ 0 := by
      intro h0
      have h1 : ∑ i, y₀ i ^ 2 = 1 := hy₀S
      rw [h0] at h1
      simp at h1
    refine ⟨normR M y₀, normR_pos M hM hy₀ne, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [normR]
    · have hspos : 0 < ∑ i, x i ^ 2 := sum_sq_pos hx
      have hrpos : 0 < Real.sqrt (∑ i, x i ^ 2) := Real.sqrt_pos.mpr hspos
      have hr2 : Real.sqrt (∑ i, x i ^ 2) ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hspos.le
      have hyS : (Real.sqrt (∑ i, x i ^ 2))⁻¹ • x ∈ S := by
        show ∑ i, ((Real.sqrt (∑ i, x i ^ 2))⁻¹ • x) i ^ 2 = 1
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, hr2]
        exact inv_mul_cancel₀ hspos.ne'
      have hmin := isMinOn_iff.mp hy₀min _ hyS
      rw [normR_smul, inv_pow, hr2] at hmin
      have h := mul_le_mul_of_nonneg_right hmin hspos.le
      rwa [mul_comm (∑ i, x i ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ hspos.ne', mul_one] at h

theorem coercive_int (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin n → ℤ, lam * ∑ i, (x i : ℝ) ^ 2 ≤ (normZ M x : ℝ) := by
  obtain ⟨lam, hlam, h⟩ := exists_coercive M hM
  exact ⟨lam, hlam, fun x => by rw [← normR_intCast]; exact h _⟩

/-! ### Gaussian majorants on `ℤⁿ` -/

theorem summable_exp_neg_sq_int {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ℤ => Real.exp (-δ * (m : ℝ) ^ 2) := by
  have hnat : Summable fun k : ℕ => Real.exp (-δ * (k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
      (by simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hδ)
    rw [Real.exp_le_exp]
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.le_mul_self k
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

theorem summable_pi_prod {g : ℤ → ℝ} (hg : Summable g) (hg0 : 0 ≤ g) (m : ℕ) :
    Summable fun x : Fin m → ℤ => ∏ i, g (x i) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ k ih =>
    have h := Summable.mul_of_nonneg hg ih hg0 fun x => Finset.prod_nonneg fun i _ => hg0 _
    rw [← (Fin.consEquiv fun _ => ℤ).summable_iff]
    refine h.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The Gaussian `exp (-δ ‖x‖²)` is summable over `ℤⁿ`. -/
theorem summable_exp_neg_norm {δ : ℝ} (hδ : 0 < δ) :
    Summable fun x : Fin n → ℤ => Real.exp (-δ * ∑ i, (x i : ℝ) ^ 2) := by
  have h := summable_pi_prod (summable_exp_neg_sq_int hδ) (fun m => (Real.exp_pos _).le) n
  refine h.congr fun x => ?_
  rw [Finset.mul_sum, Real.exp_sum]

/-! ### The theta terms and their majorant -/

theorem norm_qParam_pow (z : ℂ) (k : ℕ) :
    ‖Function.Periodic.qParam 1 z ^ k‖ = Real.exp (-(2 * π * z.im) * k) := by
  rw [norm_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
  congr 1
  ring

theorem norm_theta_term (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (x : Fin n → ℤ) (z : ℂ) :
    ‖Function.Periodic.qParam 1 z ^ halfNorm M x‖ = Real.exp (-(π * z.im) * normZ M x) := by
  rw [norm_qParam_pow]
  congr 1
  have h : (2 : ℝ) * (halfNorm M x : ℝ) = (normZ M x : ℝ) := by
    exact_mod_cast two_mul_halfNorm M hM heven x
  linear_combination (-(π * z.im)) * h

/-- A summable majorant of the theta terms, uniform on `{z | δ ≤ im z}`. -/
theorem exists_majorant (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧ ∀ (x : Fin n → ℤ) (z : ℂ), δ ≤ z.im →
      ‖Function.Periodic.qParam 1 z ^ halfNorm M x‖ ≤ u x := by
  obtain ⟨lam, hlam, hcoer⟩ := coercive_int M hM
  have hπ := Real.pi_pos
  refine ⟨fun x => Real.exp (-(π * δ * lam) * ∑ i, (x i : ℝ) ^ 2),
    summable_exp_neg_norm (by positivity), fun x z hz => ?_⟩
  rw [norm_theta_term M hM heven, Real.exp_le_exp]
  have hN : (0 : ℝ) ≤ normZ M x := by exact_mod_cast normZ_nonneg M hM x
  have h1 : π * δ * (lam * ∑ i, (x i : ℝ) ^ 2) ≤ π * δ * normZ M x :=
    mul_le_mul_of_nonneg_left (hcoer x) (by positivity)
  have h2 : π * δ * normZ M x ≤ π * z.im * normZ M x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hπ.le) hN
  linarith

/-! ### The theta series -/

/-- The theta series `∑ x, q ^ (xᵀ M x / 2)` on `ℍ`. -/
noncomputable def theta : ℍ → ℂ := ThetaRegrouping.thetaSeries (halfNorm M)

theorem summable_norm_theta_term (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) (τ : ℍ) :
    Summable fun x : Fin n → ℤ => ‖Function.Periodic.qParam 1 τ‖ ^ halfNorm M x := by
  obtain ⟨u, hu, hle⟩ := exists_majorant M hM heven τ.im_pos
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) hu
  rw [← norm_pow]
  exact hle x τ le_rfl

theorem theta_summable (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (τ : ℍ) : Summable fun x : Fin n → ℤ => Function.Periodic.qParam 1 τ ^ halfNorm M x :=
  ThetaRegrouping.summable_of_summable_norm _ τ (summable_norm_theta_term M hM heven τ)

theorem theta_periodic : Function.Periodic (theta M ∘ ofComplex) 1 :=
  ThetaRegrouping.thetaSeries_periodic _

/-- The complex extension of the theta series. -/
noncomputable def thetaC : ℂ → ℂ :=
  fun z => ∑' x : Fin n → ℤ, Function.Periodic.qParam 1 z ^ halfNorm M x

theorem thetaC_differentiableOn (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (thetaC M) {z : ℂ | δ < z.im} := by
  obtain ⟨u, hu, hle⟩ := exists_majorant M hM heven hδ
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun x z => Function.Periodic.qParam 1 z ^ halfNorm M x) hu (fun x => ?_)
    (isOpen_lt continuous_const Complex.continuous_im) fun x z hz => hle x z (le_of_lt hz)
  exact (Function.Periodic.differentiable_qParam.pow _).differentiableOn

theorem theta_comp_ofComplex_eq {z : ℂ} (hz : 0 < z.im) :
    (theta M ∘ ofComplex) z = thetaC M z := by
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, theta,
    ThetaRegrouping.thetaSeries, thetaC, coe_mk]

/-- Holomorphy of the theta series on `ℍ`. -/
theorem theta_mdiff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (theta M) := by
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
  refine ((thetaC_differentiableOn M hM heven hδ).congr fun z hz => ?_).differentiableAt
    (hU.mem_nhds hτ)
  exact theta_comp_ofComplex_eq M (lt_trans hδ hz)

/-- Boundedness at `i∞`. -/
theorem theta_bounded (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i)) :
    IsBoundedAtImInfty (theta M) := by
  obtain ⟨u, hu, hle⟩ := exists_majorant M hM heven one_pos
  rw [isBoundedAtImInfty_iff]
  exact ⟨∑' x, u x, 1, fun τ hτ => tsum_of_norm_bounded hu.hasSum fun x => hle x τ hτ⟩

/-- Analyticity of the cusp function at `q = 0`. -/
theorem theta_analytic_cusp (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) : AnalyticAt ℂ (cuspFunction 1 (theta M)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (theta_periodic M)
    (theta_mdiff M hM heven) (theta_bounded M hM heven)

/-! ### Coefficients -/

theorem theta_coeff (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (m : ℕ) : (qExpansion 1 (theta M)).coeff m = ThetaRegrouping.repCoeff (halfNorm M) m :=
  ThetaRegrouping.qExpansion_coeff_thetaSeries _ (theta_summable M hM heven)
    (theta_analytic_cusp M hM heven) m

theorem theta_coeff_zero (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) : (qExpansion 1 (theta M)).coeff 0 = 1 := by
  rw [theta_coeff M hM heven]
  refine ThetaRegrouping.repCoeff_zero_of_unique _ (fun x y hx hy => ?_) 0 ?_
  · rw [halfNorm_eq_zero_iff M hM heven] at hx hy
    rw [hx, hy]
  · exact (halfNorm_eq_zero_iff M hM heven 0).mpr rfl

theorem theta_coeff_one (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) :
    (qExpansion 1 (theta M)).coeff 1 = Nat.card {x : Fin n → ℤ // normZ M x = 2} := by
  rw [theta_coeff M hM heven, ThetaRegrouping.repCoeff_eq_card]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => halfNorm_eq_one_iff M hM heven x)

/-! ### Specialisation to a positive even unimodular lattice -/

section Lattice

open LinearMap (BilinForm)
open EvenUnimodular IntegralLatticeRoots LatticeGramBasis

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}

theorem gramInt_posDef (h : PositiveEvenUnimodular B L n) :
    ((gramInt h).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [← gram_eq_map]
  exact gram_posDef h

theorem gramInt_diag_even (h : PositiveEvenUnimodular B L n) (i : Fin n) :
    Even (gramInt h i i) := by
  obtain ⟨z, hz⟩ := gram_diag_even h i
  rw [gram_eq_map, Matrix.map_apply] at hz
  have h2 : gramInt h i i = 2 * z := by exact_mod_cast hz
  exact ⟨z, by rw [h2]; ring⟩

/-- The theta series of the lattice in the integer basis. -/
noncomputable def latticeTheta (h : PositiveEvenUnimodular B L n) : ℍ → ℂ :=
  theta (gramInt h)

theorem latticeTheta_mdiff (h : PositiveEvenUnimodular B L n) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (latticeTheta h) :=
  theta_mdiff _ (gramInt_posDef h) (gramInt_diag_even h)

theorem latticeTheta_bounded (h : PositiveEvenUnimodular B L n) :
    IsBoundedAtImInfty (latticeTheta h) :=
  theta_bounded _ (gramInt_posDef h) (gramInt_diag_even h)

theorem latticeTheta_coeff_zero (h : PositiveEvenUnimodular B L n) :
    (qExpansion 1 (latticeTheta h)).coeff 0 = 1 :=
  theta_coeff_zero _ (gramInt_posDef h) (gramInt_diag_even h)

theorem normZ_gramInt_eq_two_iff (h : PositiveEvenUnimodular B L n) (x : Fin n → ℤ) :
    normZ (gramInt h) x = 2 ↔ ∑ i, ∑ j, (x i : ℚ) * gram h i j * (x j : ℚ) = 2 := by
  rw [gram_eq_map]
  simp only [Matrix.map_apply]
  rw [← normZ_cast]
  norm_cast

/-- The first `q`-expansion coefficient of the lattice theta series is the root count. -/
theorem latticeTheta_coeff_one (h : PositiveEvenUnimodular B L n) :
    (qExpansion 1 (latticeTheta h)).coeff 1 = Nat.card (Root B L) := by
  rw [latticeTheta, theta_coeff_one _ (gramInt_posDef h) (gramInt_diag_even h), norm_two_count h]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => normZ_gramInt_eq_two_iff h x)

end Lattice

end IntegralLattices.LatticeThetaAnalytic
