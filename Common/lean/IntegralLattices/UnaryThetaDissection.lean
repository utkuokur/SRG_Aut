import IntegralLattices.UnaryEvenGauss
import IntegralLattices.UnaryThetaLimit
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The theta function near a rational point, by residue classes

`theta_dissection`: for `τ` in the upper half plane, `θ(τ) = Σ_n e^{πi n² τ}` is the sum over the
residues `j` modulo `2w` of `term w j` times a shifted Gaussian sum in the variable `τ − 1/2w` (the
terms are grouped by `n` modulo `2w`; `theta_term_residue` is the identity for one term).  With
`gauss_eq_fin_sum` this expresses the behaviour of `θ` at `1/2w` by the Gauss sum of `⟨2w⟩`.
-/

namespace IntegralLattices.UnaryThetaDissection

open Complex UnaryThetaLimit UnaryEvenGauss GaussCharacter
open scoped Real BigOperators

theorem term_eq_exp (w : ℕ) [NeZero w] (k : ℤ) :
    term w k = Complex.exp (Real.pi*I*(k : ℂ)^2/(2*w)) := by
  rw [term, phase_integerClass]
  congr 1
  push_cast
  ring

theorem summable_theta {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => Complex.exp (Real.pi*I*(n : ℂ)^2*τ)) := by
  simpa only [jacobiTheta₂_term, mul_zero, zero_add] using
    (hasSum_jacobiTheta₂_term 0 hτ).summable

theorem theta_term_residue (w : ℕ) [NeZero w] (τ : ℂ) (j n : ℤ) :
    Complex.exp (Real.pi*I*((n*(2*w)+j : ℤ) : ℂ)^2*τ) =
      term w j * Complex.exp
        (-Real.pi*(-I*(2*w : ℂ)^2*(τ-1/(2*w)))*((n : ℂ)+(j : ℂ)/(2*w))^2) := by
  have hw : (w : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne w
  have hp : term w (n*(2*w)+j) = term w j := by
    rw [show n*(2*(w : ℤ))+j = j+2*w*n by ring]
    exact term_add_mul w (NeZero.pos w) j n
  rw [← hp, term_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf

theorem theta_dissection (w : ℕ) [NeZero w] {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ = ∑ j : Fin (2*w), term w (j : ℕ) *
      shiftedGaussian (-I*(2*w : ℂ)^2*(τ-1/(2*w))) ((j : ℝ)/(2*w)) := by
  let e : ℤ ≃ Fin (2*w) × ℤ :=
    (Int.divModEquiv (2*w)).trans (Equiv.prodComm _ _)
  let f : ℤ → ℂ := fun n => Complex.exp (Real.pi*I*(n : ℂ)^2*τ)
  have hs : Summable (fun p => f (e.symm p)) :=
    (summable_theta hτ).comp_injective e.symm.injective
  change (∑' n : ℤ, f n) = _
  rw [← e.symm.tsum_eq f, hs.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [shiftedGaussian, ← tsum_mul_left]
  apply tsum_congr
  intro n
  change Complex.exp (Real.pi*I*((n*(2*w)+(j : ℕ) : ℤ) : ℂ)^2*τ) = _
  simpa only [ofReal_div, ofReal_natCast, ofReal_ofNat, ofReal_mul, Int.cast_natCast]
    using theta_term_residue w τ (j : ℕ) n

theorem theta_add_even_int (k : ℤ) (τ : ℂ) :
    jacobiTheta (2*k+τ) = jacobiTheta τ := by
  apply tsum_congr
  intro n
  rw [mul_add, Complex.exp_add]
  have h : Real.pi*I*(n : ℂ)^2*(2*k) = (k*n^2 : ℤ)*(2*Real.pi*I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem gauss_eq_fin_sum (w : ℕ) [NeZero w] :
    gauss (unaryNorm w) = ∑ j : Fin (2*w), term w (j : ℕ) := by
  rw [gauss_eq_range]
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => term w j) (2*w)).symm

end IntegralLattices.UnaryThetaDissection
