import IntegralLattices.LatticeThetaAnalytic

/-! The lattice theta series in exponential form: each `q`-power with the
half-norm exponent is `exp (π i τ · xᵀ M x)`, and for the Gram matrix of an
even unimodular lattice the integer norm agrees with the rational one. -/

namespace IntegralLattices.LatticeThetaAnalytic

open Complex UpperHalfPlane
open scoped Real

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)

theorem qParam_pow_halfNorm (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) (x : Fin n → ℤ) (τ : ℍ) :
    Function.Periodic.qParam 1 τ ^ halfNorm M x =
      cexp (π * Complex.I * τ * (normZ M x : ℂ)) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have h2 : ((2 * (halfNorm M x : ℤ) : ℤ) : ℂ) = (normZ M x : ℂ) := by
    rw [two_mul_halfNorm M hM heven x]
  push_cast at h2
  rw [← h2]
  push_cast
  ring

theorem theta_eq_exp (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (M i i)) (τ : ℍ) :
    theta M τ = ∑' x : Fin n → ℤ, cexp (π * Complex.I * τ * (normZ M x : ℂ)) := by
  unfold theta ThetaRegrouping.thetaSeries
  exact tsum_congr (fun x => qParam_pow_halfNorm M hM heven x τ)

end IntegralLattices.LatticeThetaAnalytic

namespace IntegralLattices.LatticeGramBasis

open LinearMap (BilinForm)
open Complex UpperHalfPlane LatticeThetaAnalytic
open scoped Real

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
    {n : ℕ} (h : EvenUnimodular.PositiveEvenUnimodular B L n)

/-- The integer norm of the Gram matrix, cast to `ℂ`, is the rational Gram form. -/
theorem normZ_gramInt_cast (x : Fin n → ℤ) :
    (normZ (gramInt h) x : ℂ) = ∑ i, ∑ j, (x i : ℂ) * ((gram h i j : ℚ) : ℂ) * x j := by
  simp only [normZ, gram_eq_map, Matrix.map_apply]
  push_cast
  rfl

theorem latticeTheta_eq_exp (τ : ℍ) :
    latticeTheta h τ = ∑' x : Fin n → ℤ,
      cexp (π * Complex.I * τ * ∑ i, ∑ j, (x i : ℂ) * ((gram h i j : ℚ) : ℂ) * x j) := by
  unfold latticeTheta
  rw [theta_eq_exp (gramInt h) (gramInt_posDef h) (gramInt_diag_even h)]
  exact tsum_congr (fun x => by rw [normZ_gramInt_cast h x])

end IntegralLattices.LatticeGramBasis
