import IntegralLattices.GaussianPoisson
import IntegralLattices.LatticeGramBasis
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-! The theta function of an even unimodular Gram matrix as a level-one modular
form.  `levelOneForm` packages a holomorphic function bounded at `∞` with the
`S` and `T` slash invariances into a `ModularForm 𝒮ℒ k`; `thetaG G` is the theta
function of a rational Gram matrix; `T`-invariance comes from evenness of the
integral quadratic form, the `S`-transformation from `gaussian_poisson` and the
unimodular change of basis `G⁻¹ = Pᵀ G P`. -/

namespace IntegralLattices.LatticeThetaModular

open Complex UpperHalfPlane ModularForm MatrixGroups Matrix
open scoped Real Manifold

noncomputable section

variable {n : ℕ}

/-! ### Level-one packaging -/

/-- A holomorphic function on `ℍ`, bounded at `∞` and slash-invariant under `S` and `T`, is a
level-one modular form. -/
def levelOneForm (k : ℤ) (f : ℍ → ℂ) (hmdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hbdd : IsBoundedAtImInfty f) (hS : f ∣[k] ModularGroup.S = f)
    (hT : f ∣[k] ModularGroup.T = f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' γ hγ := by
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hγ
    exact SlashInvariantForm.slash_action_generators_SL2Z hS hT g
  holo' := hmdiff
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS hT γ]
    exact hbdd

/-! ### The theta function of a rational Gram matrix -/

/-- The integral quadratic form of `G` on integer vectors, as a rational. -/
def qform (G : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℤ) : ℚ :=
  ∑ i, ∑ j, (x i : ℚ) * G i j * x j

/-- The theta function `∑ x, exp (π i τ xᵀ G x)`. -/
def thetaG (G : Matrix (Fin n) (Fin n) ℚ) (τ : ℍ) : ℂ :=
  ∑' x : Fin n → ℤ, cexp (π * Complex.I * (τ : ℂ) * ∑ i, ∑ j, (x i : ℂ) * (G i j : ℂ) * x j)

theorem qform_cast (G : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℤ) :
    ((qform G x : ℚ) : ℂ) = ∑ i, ∑ j, (x i : ℂ) * (G i j : ℂ) * x j := by
  simp [qform]

theorem thetaG_eq_tsum_qform (G : Matrix (Fin n) (Fin n) ℚ) (τ : ℍ) :
    thetaG G τ = ∑' x : Fin n → ℤ, cexp (π * Complex.I * (τ : ℂ) * ((qform G x : ℚ) : ℂ)) := by
  simp only [thetaG, qform_cast]

theorem quad_map_ratCast (G : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℂ) :
    GaussianPoisson.quad (G.map (Rat.cast : ℚ → ℝ)) z = ∑ i, ∑ j, z i * (G i j : ℂ) * z j := by
  simp [GaussianPoisson.quad, Matrix.map_apply]

/-- The theta function as the Gaussian sum of `gaussian_poisson` with `c = -I τ`, `ℓ = 0`. -/
theorem thetaG_eq_gaussian (G : Matrix (Fin n) (Fin n) ℚ) (τ : ℍ) :
    thetaG G τ = ∑' x : Fin n → ℤ, cexp (-π * (-Complex.I * (τ : ℂ)) *
      GaussianPoisson.quad (G.map (Rat.cast : ℚ → ℝ)) (fun i => (x i : ℂ)) +
        2 * π * GaussianPoisson.dotC 0 x) := by
  refine tsum_congr fun x => ?_
  rw [quad_map_ratCast]
  simp only [GaussianPoisson.dotC, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero]
  congr 1
  ring

/-! ### `T`-invariance -/

theorem even_double_sum : ∀ {m : ℕ} (a : Fin m → Fin m → ℤ), (∀ i j, a i j = a j i) →
    (∀ i, 2 ∣ a i i) → 2 ∣ ∑ i, ∑ j, a i j
  | 0, _, _, _ => by simp
  | m + 1, a, hsymm, hdiag => by
    have ih := even_double_sum (fun i j => a i.succ j.succ) (fun i j => hsymm _ _)
      fun i => hdiag _
    simp only [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m, a i.succ 0 = ∑ j : Fin m, a 0 j.succ :=
      Finset.sum_congr rfl fun i _ => hsymm _ _
    rw [h1]
    have h2 : a 0 0 + ∑ j : Fin m, a 0 j.succ +
        (∑ j : Fin m, a 0 j.succ + ∑ i : Fin m, ∑ j : Fin m, a i.succ j.succ) =
        a 0 0 + 2 * ∑ j : Fin m, a 0 j.succ + ∑ i : Fin m, ∑ j : Fin m, a i.succ j.succ := by
      ring
    rw [h2]
    exact dvd_add (dvd_add (hdiag 0) (dvd_mul_right 2 _)) ih

/-- The integral quadratic form of an even symmetric integer matrix takes even values. -/
theorem norm_even (G : Matrix (Fin n) (Fin n) ℚ) (hint : ∀ i j, ∃ z : ℤ, G i j = z)
    (hsymm : G.IsSymm) (heven : ∀ i, ∃ z : ℤ, G i i = 2 * z) (x : Fin n → ℤ) :
    ∃ m : ℤ, qform G x = 2 * m := by
  choose Gi hGi using hint
  have hsymmI : ∀ i j, Gi i j = Gi j i := fun i j =>
    Int.cast_injective (α := ℚ) (by rw [← hGi, ← hGi, hsymm.apply])
  have hdiag : ∀ i, 2 ∣ x i * Gi i i * x i := fun i => by
    obtain ⟨z, hz⟩ := heven i
    have hz' : Gi i i = 2 * z := Int.cast_injective (α := ℚ) (by rw [← hGi, hz]; push_cast; rfl)
    rw [hz']
    exact ⟨x i * z * x i, by ring⟩
  obtain ⟨m, hm⟩ := even_double_sum (fun i j => x i * Gi i j * x j)
    (fun i j => by
      show x i * Gi i j * x j = x j * Gi j i * x i
      rw [hsymmI]; ring) hdiag
  refine ⟨m, ?_⟩
  have hq : qform G x = ((∑ i, ∑ j, x i * Gi i j * x j : ℤ) : ℚ) := by
    simp only [qform, hGi]
    push_cast
    rfl
  rw [hq, hm]
  push_cast
  ring

theorem thetaG_T (G : Matrix (Fin n) (Fin n) ℚ) (hint : ∀ i j, ∃ z : ℤ, G i j = z)
    (hsymm : G.IsSymm) (heven : ∀ i, ∃ z : ℤ, G i i = 2 * z) (τ : ℍ) :
    thetaG G ((1 : ℝ) +ᵥ τ) = thetaG G τ := by
  rw [thetaG_eq_tsum_qform, thetaG_eq_tsum_qform]
  refine tsum_congr fun x => ?_
  obtain ⟨m, hm⟩ := norm_even G hint hsymm heven x
  rw [coe_vadd, hm]
  have h : π * Complex.I * ((1 : ℝ) + (τ : ℂ)) * (((2 * m : ℚ)) : ℂ) =
      π * Complex.I * (τ : ℂ) * (((2 * m : ℚ)) : ℂ) + m * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem denom_T (τ : ℍ) : denom ModularGroup.T τ = 1 := by
  simp [ModularGroup.T, ModularGroup.denom_apply]

theorem thetaG_slash_T (G : Matrix (Fin n) (Fin n) ℚ) (hint : ∀ i j, ∃ z : ℤ, G i j = z)
    (hsymm : G.IsSymm) (heven : ∀ i, ∃ z : ℤ, G i i = 2 * z) (k : ℤ) :
    (thetaG G) ∣[k] ModularGroup.T = thetaG G := by
  ext τ
  rw [SL_slash_apply, modular_T_smul, thetaG_T G hint hsymm heven, denom_T, _root_.one_zpow,
    mul_one]

/-! ### `S`-transformation -/

theorem det_map_ratCast (G : Matrix (Fin n) (Fin n) ℚ) :
    (G.map (Rat.cast : ℚ → ℝ)).det = (G.det : ℝ) := by
  have h := RingHom.map_det (Rat.castHom ℝ) G
  rw [RingHom.mapMatrix_apply] at h
  exact h.symm

theorem map_ratCast_mul (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map Rat.cast * B.map Rat.cast :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem inv_map_ratCast (G : Matrix (Fin n) (Fin n) ℚ) (hG : IsUnit G.det) :
    (G.map (Rat.cast : ℚ → ℝ))⁻¹ = G⁻¹.map Rat.cast := by
  apply Matrix.inv_eq_right_inv
  rw [← map_ratCast_mul, Matrix.mul_nonsing_inv G hG]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem qform_eq_quadK (G : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℤ) :
    qform G x = GaussianPoisson.quadK G (fun i => (x i : ℚ)) := rfl

/-- The unimodular change of basis carries the inverse form to the form. -/
theorem qform_inv_eq (G : Matrix (Fin n) (Fin n) ℚ) (P : Matrix (Fin n) (Fin n) ℤ)
    (hPG : G⁻¹ = (P.map (Int.cast : ℤ → ℚ))ᵀ * G * P.map Int.cast) (y : Fin n → ℤ) :
    qform G⁻¹ y = qform G (P *ᵥ y) := by
  rw [qform_eq_quadK, qform_eq_quadK, hPG, GaussianPoisson.quadK_conj]
  congr 1
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℚ) P y i).symm

/-- Multiplication by a unimodular integer matrix permutes `ℤ^n`. -/
def mulVecEquiv (P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P.det) :
    (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun := P.mulVec
  invFun := P⁻¹.mulVec
  left_inv y := by
    show P⁻¹ *ᵥ (P *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
  right_inv y := by
    show P *ᵥ (P⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]

theorem mulVecEquiv_apply (P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P.det) (y : Fin n → ℤ) :
    mulVecEquiv P hP y = P *ᵥ y := rfl

theorem coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
  rw [modular_S_smul, coe_mk]

theorem re_neg_I_mul (τ : ℍ) : 0 < (-Complex.I * (τ : ℂ)).re := by
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, coe_im]
  exact τ.im_pos

theorem neg_I_mul_ne_zero (τ : ℍ) : -Complex.I * (τ : ℂ) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero

theorem neg_pi_div_eq (τ : ℍ) :
    -(π : ℂ) / (-Complex.I * (τ : ℂ)) = π * Complex.I * (-(τ : ℂ))⁻¹ := by
  have hτ := τ.ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The dual Gaussian sum of `gaussian_poisson` is the theta function at `S • τ`. -/
theorem dual_sum_eq (G : Matrix (Fin n) (Fin n) ℚ) (hdet : G.det = 1)
    (P : Matrix (Fin n) (Fin n) ℤ) (hPu : IsUnit P.det)
    (hPG : G⁻¹ = (P.map (Int.cast : ℤ → ℚ))ᵀ * G * P.map Int.cast) (τ : ℍ) :
    ∑' y : Fin n → ℤ, cexp (-π / (-Complex.I * (τ : ℂ)) *
      GaussianPoisson.quad (G.map (Rat.cast : ℚ → ℝ))⁻¹
        (fun i => (y i : ℂ) + Complex.I * (0 : Fin n → ℂ) i)) =
      thetaG G (ModularGroup.S • τ) := by
  have hGu : IsUnit G.det := by rw [hdet]; exact isUnit_one
  rw [thetaG_eq_tsum_qform, coe_S_smul]
  refine (tsum_congr fun y => ?_).trans ((mulVecEquiv P hPu).tsum_eq _)
  rw [mulVecEquiv_apply]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  rw [inv_map_ratCast G hGu, quad_map_ratCast, ← qform_cast, qform_inv_eq G P hPG, neg_pi_div_eq]

theorem sqrt_det_map_ratCast (G : Matrix (Fin n) (Fin n) ℚ) (hdet : G.det = 1) :
    Real.sqrt (G.map (Rat.cast : ℚ → ℝ)).det = 1 := by
  rw [det_map_ratCast, hdet, Rat.cast_one, Real.sqrt_one]

theorem prefactor_eq {c : ℂ} {k : ℕ} (hn : n = 2 * k) :
    (1 / c ^ (1 / 2 : ℂ)) ^ n = (1 / c) ^ k := by
  have hsq : (c ^ (1 / 2 : ℂ)) ^ 2 = c := by
    rw [one_div]
    exact Complex.cpow_ofNat_inv_pow c 2
  rw [hn, pow_mul, _root_.one_div_pow, hsq]

/-- The `S`-transformation of the theta function of an even unimodular Gram matrix of even
rank `n = 2k`. -/
theorem thetaG_S (G : Matrix (Fin n) (Fin n) ℚ) (hposR : (G.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hdet : G.det = 1)
    (hP : ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧
      G⁻¹ = (P.map (Int.cast : ℤ → ℚ))ᵀ * G * P.map Int.cast)
    {k : ℕ} (hn : n = 2 * k) (τ : ℍ) :
    thetaG G (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ k * thetaG G τ := by
  obtain ⟨P, hPu, hPG⟩ := hP
  have hpoisson := GaussianPoisson.gaussian_poisson hposR (re_neg_I_mul τ) 0
  rw [← thetaG_eq_gaussian, dual_sum_eq G hdet P hPu hPG τ, sqrt_det_map_ratCast G hdet,
    prefactor_eq hn, Complex.ofReal_one, div_one] at hpoisson
  rw [hpoisson, ← mul_assoc, ← mul_pow, mul_one_div_cancel (neg_I_mul_ne_zero τ), one_pow,
    one_mul]

theorem neg_I_pow_four : (-Complex.I) ^ 4 = 1 := by
  rw [Even.neg_pow ⟨2, rfl⟩, Complex.I_pow_four]

/-- Slash invariance under `S` in weight `k` with `4 ∣ k` (so that `(-i)^k = 1`). -/
theorem thetaG_slash_S (G : Matrix (Fin n) (Fin n) ℚ)
    (hposR : (G.map (Rat.cast : ℚ → ℝ)).PosDef) (hdet : G.det = 1)
    (hP : ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧
      G⁻¹ = (P.map (Int.cast : ℤ → ℚ))ᵀ * G * P.map Int.cast)
    {k : ℕ} (hn : n = 2 * k) (hk4 : 4 ∣ k) :
    (thetaG G) ∣[(k : ℤ)] ModularGroup.S = thetaG G := by
  ext τ
  rw [SL_slash_apply, thetaG_S G hposR hdet hP hn τ, ModularGroup.denom_S, _root_.zpow_neg,
    zpow_natCast, mul_pow]
  obtain ⟨j, rfl⟩ := hk4
  rw [pow_mul, neg_I_pow_four, one_pow, one_mul, mul_comm _ (thetaG G τ),
    mul_inv_cancel_right₀ (pow_ne_zero _ τ.ne_zero)]

/-! ### Positive definiteness over `ℝ` from positive definiteness over `ℚ` -/

theorem toBilin_isSymm (G : Matrix (Fin n) (Fin n) ℚ) (hsymm : G.IsSymm) :
    LinearMap.IsSymm (Matrix.toBilin' G) := by
  rw [LinearMap.isSymm_def]
  intro x y
  simp only [RingHom.id_apply, Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsymm.apply i j]
  ring

theorem map_ratCast_transpose (A : Matrix (Fin n) (Fin n) ℚ) :
    Aᵀ.map (Rat.cast : ℚ → ℝ) = (A.map Rat.cast)ᵀ :=
  Matrix.transpose_map

/-- A rational positive definite matrix stays positive definite over `ℝ`, through a rational
orthogonal basis `Cᵀ G C = D`. -/
theorem posDef_map_ratCast (G : Matrix (Fin n) (Fin n) ℚ) (hG : G.PosDef) :
    (G.map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hsymm : G.IsSymm := by
    have h := hG.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_orthogonal_basis (toBilin_isSymm G hsymm)
  have hfin : Module.finrank ℚ (Fin n → ℚ) = n := by simp
  let c' : Module.Basis (Fin n) ℚ (Fin n → ℚ) := c.reindex (finCongr hfin)
  let b : Module.Basis (Fin n) ℚ (Fin n → ℚ) := Pi.basisFun ℚ (Fin n)
  have hc' : ∀ i j, i ≠ j → Matrix.toBilin' G (c' i) (c' j) = 0 := by
    intro i j hij
    simp only [c', Module.Basis.reindex_apply]
    exact hc ((finCongr hfin).symm.injective.ne hij)
  have hdiag : LinearMap.BilinForm.toMatrix c' (Matrix.toBilin' G) =
      Matrix.diagonal fun i => Matrix.toBilin' G (c' i) (c' i) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · exact hc' i j hij
  have hpos : ∀ i, 0 < Matrix.toBilin' G (c' i) (c' i) := fun i => by
    rw [Matrix.toBilin'_apply']
    have := hG.dotProduct_mulVec_pos (c'.ne_zero i)
    rwa [star_trivial] at this
  have hconj := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (b := b) c' (Matrix.toBilin' G)
  rw [hdiag, LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']
    at hconj
  set C := b.toMatrix c'
  have hCu : IsUnit (C.map (Rat.cast : ℚ → ℝ)).det := by
    rw [det_map_ratCast, isUnit_iff_ne_zero, Rat.cast_ne_zero]
    let := b.invertibleToMatrix c'
    exact (Matrix.isUnit_det_of_invertible C).ne_zero
  have hmap := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A.map (Rat.cast : ℚ → ℝ)) hconj
  rw [map_ratCast_mul, map_ratCast_mul, map_ratCast_transpose,
    Matrix.diagonal_map Rat.cast_zero] at hmap
  have hD : (Matrix.diagonal fun i => ((Matrix.toBilin' G (c' i) (c' i) : ℚ) : ℝ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => by exact_mod_cast hpos i
  rw [← hmap, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at hD
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
    ((Matrix.isUnit_iff_isUnit_det _).mpr hCu)).mp hD

/-! ### Assembly for a positive even unimodular lattice of rank sixteen -/

open EvenUnimodular LatticeGramBasis in
/-- The theta function of a rank-sixteen positive even unimodular lattice as a level-one
modular form of weight eight, given holomorphy, boundedness at `∞` and real positive
definiteness of the Gram matrix. -/
def latticeThetaForm {E : Type*} [AddCommGroup E] [Module ℚ E] {B : LinearMap.BilinForm ℚ E}
    {L : Submodule ℤ E} (h : PositiveEvenUnimodular B L 16)
    (hmdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaG (gram h)))
    (hbdd : IsBoundedAtImInfty (thetaG (gram h)))
    (hposR : ((gram h).map (Rat.cast : ℚ → ℝ)).PosDef) : ModularForm 𝒮ℒ 8 :=
  levelOneForm 8 (thetaG (gram h)) hmdiff hbdd
    (thetaG_slash_S (gram h) hposR (gram_det_eq_one h) (exists_dual_change h) (k := 8) rfl
      ⟨2, rfl⟩)
    (thetaG_slash_T (gram h) (gram_int h) (gram_symm h) (gram_diag_even h) 8)

open EvenUnimodular LatticeGramBasis in
/-- The same, with the real positive definiteness derived from `gram_posDef`. -/
def latticeThetaFormOfPosDef {E : Type*} [AddCommGroup E] [Module ℚ E] {B : LinearMap.BilinForm ℚ E}
    {L : Submodule ℤ E} (h : PositiveEvenUnimodular B L 16)
    (hmdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaG (gram h)))
    (hbdd : IsBoundedAtImInfty (thetaG (gram h))) : ModularForm 𝒮ℒ 8 :=
  latticeThetaForm h hmdiff hbdd (posDef_map_ratCast _ (gram_posDef h))

end

end IntegralLattices.LatticeThetaModular
