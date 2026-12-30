import IntegralLattices.ElementaryClassification
import IntegralLattices.ElementaryGauss

/-!
# The anisotropic forms of signature 0

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Computation 4.2 (ii) and (iii), for
the forms which occur.  The classification of the anisotropic quadratic forms killed by 4 with nondegenerate pairing
(`HasElementaryModel`, `HasCyclicModel` of the library `IntegralLattices`) lists model forms on `0`, `ℤ/2`, `(ℤ/2)²`,
`(ℤ/2)³`, `ℤ/4` and `ℤ/4 × ℤ/2`.  By Milgram's formula, the discriminant form of a positive definite even lattice
of rank divisible by 8 has a Gauss sum which is a positive real number (`ZeroDirection`).  Among the models only two
have such a Gauss sum (`zero_direction_models`): the trivial form, and the form `pairNorm 3 0` on `ℤ/4 × ℤ/2`,
whose generators have the half-norms `7/8` and `1/4`, that is, the norms `7/4` and `1/2`: Kovaľ's `⟨7/4⟩ ⊕ ⟨1/2⟩`.
(The model `pairNorm 0 1` has a positive Gauss sum too; it is isometric to `pairNorm 3 0`,
`realizes_pair_three_zero`.)

The half-norm `q(x) = |x|²/2 mod 1` of the library is half of Kovaľ's `q(x) = |x|² mod 2`.
-/

namespace KovalSRG69

open IntegralLattices DiscriminantNorm GaussCharacter ElementaryForms ElementaryModels
  ElementaryClassification ElementaryGauss CyclicClassification CyclicModels

/-- The direction of a positive real number. -/
def ZeroDirection (z : ℂ) : Prop := z.im = 0 ∧ 0 < z.re

theorem zeta_five : zeta ^ 5 = -zeta := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, zeta_four, pow_one]
  ring

theorem zeta_seven : zeta ^ 7 = -zeta ^ 3 := by
  rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, zeta_four]
  ring

theorem pair_gauss (c : Fin 4) (d : Fin 2) :
    gauss (pairNorm c d) = 2 * zeta ^ (2 * c.val + 1) * (1 + Complex.I ^ (2 * d.val + 1)) := by
  change gauss (fun x : ZMod 4 × ZMod 2 => cyclicNorm c x.1 + CyclicGauss.binaryNorm d x.2) = _
  rw [gauss_prod, CyclicGauss.cyclic_gauss, CyclicGauss.binary_gauss]

/-- Of the eight forms `pairNorm c d`, only `pairNorm 3 0` and `pairNorm 0 1` have a positive Gauss sum. -/
theorem pair_zero_direction (c : Fin 4) (d : Fin 2) (hd : ZeroDirection (gauss (pairNorm c d))) :
    (c = 3 ∧ d = 0) ∨ (c = 0 ∧ d = 1) := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [pair_gauss] at hd
  obtain ⟨hi, hr⟩ := hd
  fin_cases c <;> fin_cases d
  · change (2 * zeta ^ 1 * (1 + Complex.I ^ 1)).im = 0 at hi
    rw [pow_one, pow_one, zeta_coordinates] at hi
    norm_num [Complex.mul_re, Complex.mul_im] at hi
  · exact Or.inr ⟨rfl, rfl⟩
  · change 0 < (2 * zeta ^ 3 * (1 + Complex.I ^ 1)).re at hr
    rw [pow_one, zeta_cube_coordinates] at hr
    norm_num [Complex.mul_re, Complex.mul_im] at hr
    linarith
  · change (2 * zeta ^ 3 * (1 + Complex.I ^ 3)).im = 0 at hi
    rw [zeta_cube_coordinates] at hi
    norm_num [Complex.mul_re, Complex.mul_im, pow_succ, Complex.I_sq] at hi
    linarith
  · change (2 * zeta ^ 5 * (1 + Complex.I ^ 1)).im = 0 at hi
    rw [zeta_five, pow_one, zeta_coordinates] at hi
    norm_num [Complex.mul_re, Complex.mul_im] at hi
  · change 0 < (2 * zeta ^ 5 * (1 + Complex.I ^ 3)).re at hr
    rw [zeta_five, zeta_coordinates] at hr
    norm_num [Complex.mul_re, Complex.mul_im, pow_succ, Complex.I_sq] at hr
    linarith
  · exact Or.inl ⟨rfl, rfl⟩
  · change (2 * zeta ^ 7 * (1 + Complex.I ^ 3)).im = 0 at hi
    rw [zeta_seven, zeta_cube_coordinates] at hi
    norm_num [Complex.mul_re, Complex.mul_im, pow_succ, Complex.I_sq] at hi
    linarith

theorem cyclic_not_zero_direction (c : Fin 4) : ¬ ZeroDirection (gauss (cyclicNorm c)) := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rintro ⟨hi, -⟩
  rw [CyclicGauss.cyclic_gauss] at hi
  fin_cases c
  · change (2 * zeta ^ 1).im = 0 at hi
    rw [pow_one, zeta_coordinates] at hi
    norm_num [Complex.mul_im] at hi
  · change (2 * zeta ^ 3).im = 0 at hi
    rw [zeta_cube_coordinates] at hi
    norm_num [Complex.mul_im] at hi
  · change (2 * zeta ^ 5).im = 0 at hi
    rw [zeta_five, zeta_coordinates] at hi
    norm_num [Complex.mul_im] at hi
  · change (2 * zeta ^ 7).im = 0 at hi
    rw [zeta_seven, zeta_cube_coordinates] at hi
    norm_num [Complex.mul_im] at hi

variable {A : Type*} [AddCommGroup A] [Fintype A] (Q : QuadraticMap ℤ A ModZ)

theorem elementary_zero_direction (hm : HasElementaryModel Q) (hd : ZeroDirection (gauss Q)) :
    ∀ x : A, x = 0 := by
  rcases hm with hz | hp | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · exact hz
  · rw [gauss_of_realizes Q planeNorm hp, plane_gauss] at hd
    norm_num [ZeroDirection] at hd
  · rw [gauss_of_realizes Q _ hc, binary_gauss] at hd
    fin_cases c <;> norm_num [ZeroDirection, pow_succ, Complex.I_sq] at hd
  · rw [gauss_of_realizes Q _ hc, double_gauss] at hd
    fin_cases c <;> norm_num [ZeroDirection, pow_succ, Complex.I_sq, Complex.mul_re, Complex.mul_im] at hd
  · rw [gauss_of_realizes Q _ hc, triple_gauss] at hd
    fin_cases c <;> norm_num [ZeroDirection, pow_succ, Complex.I_sq, Complex.mul_re, Complex.mul_im] at hd
  · rw [gauss_of_realizes Q _ hc, linePlane_gauss] at hd
    fin_cases c <;> norm_num [ZeroDirection, pow_succ, Complex.I_sq, Complex.mul_re, Complex.mul_im] at hd

/-- **Signature 0** (Kovaľ, Computation 4.2 (ii), (iii)): an anisotropic form with one of the models of the
classification and a positive Gauss sum is trivial or one of `pairNorm 3 0`, `pairNorm 0 1`. -/
theorem zero_direction_models (hm : HasElementaryModel Q ∨ HasCyclicModel Q) (hd : ZeroDirection (gauss Q)) :
    (∀ x : A, x = 0) ∨ Realizes Q (pairNorm 3 0) ∨ Realizes Q (pairNorm 0 1) := by
  rcases hm with he | ⟨c, e, he⟩ | ⟨c, d, e, he⟩
  · exact Or.inl (elementary_zero_direction Q he hd)
  · rw [gauss_equiv (cyclicNorm c) Q e.toEquiv he] at hd
    exact absurd hd (cyclic_not_zero_direction c)
  · rw [gauss_equiv (pairNorm c d) Q e.toEquiv he] at hd
    rcases pair_zero_direction c d hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨e, he⟩)
    · exact Or.inr (Or.inr ⟨e, he⟩)

/-! ### The two models of signature 0 are isometric -/

/-- `pairNorm c d (x, y) = ((2c+1) x² + 2(2d+1) y²)/8 mod 1`. -/
theorem pairNorm_eq (c : Fin 4) (d : Fin 2) (x : ZMod 4 × ZMod 2) :
    pairNorm c d x = integerClass ((((2 * c.val + 1) * x.1.val ^ 2 + 2 * (2 * d.val + 1) * x.2.val ^ 2 : ℕ) : ℚ) / 8) := by
  unfold pairNorm cyclicNorm
  rw [← map_add]
  congr 1
  push_cast
  ring

/-- The automorphism `(x, y) ↦ (x + 2y, x + y)` of `ℤ/4 × ℤ/2`. -/
def pairSwap : (ZMod 4 × ZMod 2) →+ (ZMod 4 × ZMod 2) where
  toFun x := (x.1 + 2 * ((x.2.val : ℕ) : ZMod 4), ((x.1.val : ℕ) : ZMod 2) + x.2)
  map_zero' := by decide
  map_add' := by decide

theorem pairSwap_bijective : Function.Bijective pairSwap := by decide

/-- `pairSwap` as a linear equivalence. -/
noncomputable def pairSwapEquiv : (ZMod 4 × ZMod 2) ≃ₗ[ℤ] (ZMod 4 × ZMod 2) :=
  LinearEquiv.ofBijective pairSwap.toIntLinearMap pairSwap_bijective

theorem pairSwap_norm (x : ZMod 4 × ZMod 2) : pairNorm 0 1 (pairSwap x) = pairNorm 3 0 x := by
  have key : ∀ x : ZMod 4 × ZMod 2, (8 : ℤ) ∣
      (((pairSwap x).1.val ^ 2 + 6 * (pairSwap x).2.val ^ 2 : ℕ) : ℤ) - ((7 * x.1.val ^ 2 + 2 * x.2.val ^ 2 : ℕ) : ℤ) := by
    decide
  obtain ⟨n, hn⟩ := key x
  rw [pairNorm_eq, pairNorm_eq, ← sub_eq_zero, ← map_sub, integerClass_zero_iff]
  refine ⟨n, ?_⟩
  have hq : ((((pairSwap x).1.val ^ 2 + 6 * (pairSwap x).2.val ^ 2 : ℕ) : ℤ) : ℚ) -
      (((7 * x.1.val ^ 2 + 2 * x.2.val ^ 2 : ℕ) : ℤ) : ℚ) = 8 * (n : ℚ) := by exact_mod_cast hn
  push_cast at hq ⊢
  norm_num at hq ⊢
  linarith

/-- The model `pairNorm 0 1` is isometric to `pairNorm 3 0`: the generators `a + b`, `2a + b` have the half-norms
`1/8 + 3/4 = 7/8` and `4/8 + 3/4 = 1/4`, and they are orthogonal. -/
theorem realizes_pair_three_zero {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h : Realizes Q (pairNorm 0 1)) : Realizes Q (pairNorm 3 0) := by
  obtain ⟨e, he⟩ := h
  exact ⟨pairSwapEquiv.trans e, fun x => by
    rw [LinearEquiv.trans_apply, he]
    exact pairSwap_norm x⟩

/-- **Signature 0**, with one model: trivial, or `⟨7/4⟩ ⊕ ⟨1/2⟩`. -/
theorem zero_direction_model {A : Type*} [AddCommGroup A] [Fintype A] (Q : QuadraticMap ℤ A ModZ)
    (hm : HasElementaryModel Q ∨ HasCyclicModel Q) (hd : ZeroDirection (gauss Q)) :
    (∀ x : A, x = 0) ∨ Realizes Q (pairNorm 3 0) := by
  rcases zero_direction_models Q hm hd with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (realizes_pair_three_zero Q h)

end KovalSRG69
