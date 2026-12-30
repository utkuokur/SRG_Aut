import IntegralLattices.DiscriminantNorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The character of `ℚ/ℤ` and Gauss sums

`phase : ℚ/ℤ → ℂ` is the character `r ↦ exp(2πi r)` (`phase_integerClass`), `zeta = phase (1/8)` the
primitive eighth root of unity (`zeta_sq`, `zeta_four`, `zeta_eight`), and `gauss q = Σ_x phase (q
x)` the Gauss sum of a function `q` on a finite type with values in `ℚ/ℤ`.  The Gauss sum is
invariant under a bijection which preserves `q` (`gauss_equiv`) and multiplicative for a sum over a
product (`gauss_prod`).  The values `phase (2/3)`, `zeta` and `zeta³` in coordinates: `phase_two_thirds`,
`zeta_coordinates`, `zeta_cube_coordinates`.
-/

namespace IntegralLattices.GaussCharacter

open DiscriminantNorm
open scoped BigOperators

noncomputable def phase : AddChar ModZ ℂ where
  toFun := Quotient.lift (fun r : ℚ => Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)))
    (by
      intro x y h
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp
        ((Submodule.quotientRel_def (1 : Submodule ℤ ℚ)).mp h)
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨m, ?_⟩
      have hxy : (x : ℂ) - (y : ℂ) = (m : ℂ) := by exact_mod_cast hm.symm
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hxy)
  map_zero_eq_one' := by
    change Complex.exp (2 * Real.pi * Complex.I * (0 : ℚ)) = 1
    simp
  map_add_eq_mul' := by
    intro x y
    obtain ⟨r, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective x
    obtain ⟨s, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective y
    change Complex.exp (2 * Real.pi * Complex.I * ((r+s : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    rw [Rat.cast_add, mul_add, Complex.exp_add]

theorem phase_integerClass (r : ℚ) :
    phase (integerClass r) = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := rfl

theorem phase_fraction (n : ℕ) [NeZero n] (k : ℤ) :
    phase (integerClass ((k : ℚ)/n)) = ZMod.stdAddChar (k : ZMod n) := by
  rw [phase_integerClass, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem phase_half : phase (integerClass (1/2)) = -1 := by
  rw [phase_integerClass]
  have h : 2*(Real.pi : ℂ)*Complex.I*((1/2 : ℚ) : ℂ) = Real.pi*Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

theorem phase_quarter : phase (integerClass (1/4)) = Complex.I := by
  rw [phase_integerClass]
  have h : 2*(Real.pi : ℂ)*Complex.I*((1/4 : ℚ) : ℂ) = Real.pi/2*Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

noncomputable def zeta : ℂ := phase (integerClass (1/8))

theorem phase_eighth (n : ℕ) : phase (integerClass ((n : ℚ)/8)) = zeta^n := by
  have h : integerClass ((n : ℚ)/8) = n • integerClass (1/8) := by
    rw [← map_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  rw [h, phase.map_nsmul_eq_pow]
  rfl

theorem zeta_sq : zeta^2 = Complex.I := by
  rw [← phase_eighth]
  norm_num
  exact phase_quarter

theorem zeta_four : zeta^4 = -1 := by
  calc zeta^4 = (zeta^2)^2 := by ring
       _ = -1 := by rw [zeta_sq, Complex.I_sq]

theorem zeta_eight : zeta^8 = 1 := by
  calc zeta^8 = (zeta^4)^2 := by ring
       _ = 1 := by rw [zeta_four]; norm_num

noncomputable def gauss {A : Type*} [Fintype A] (q : A → ModZ) : ℂ :=
  ∑ x, phase (q x)

theorem gauss_equiv {A B : Type*} [Fintype A] [Fintype B]
    (q : A → ModZ) (r : B → ModZ) (e : A ≃ B) (h : ∀ x, r (e x) = q x) :
    gauss r = gauss q := by
  unfold gauss
  rw [← e.sum_comp (fun x => phase (r x))]
  simp only [h]

theorem gauss_prod {A B : Type*} [Fintype A] [Fintype B]
    (q : A → ModZ) (r : B → ModZ) :
    gauss (fun x : A × B => q x.1 + r x.2) = gauss q * gauss r := by
  simp only [gauss, Fintype.sum_prod_type, phase.map_add_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-! ### Values in coordinates -/

theorem phase_two_thirds :
    phase (integerClass (2/3)) = -1/2 - (Real.sqrt 3 : ℂ)/2*Complex.I := by
  rw [phase_integerClass]
  have h : 2*(Real.pi : ℂ)*Complex.I*((2/3 : ℚ) : ℂ) =
      ((Real.pi/3+Real.pi : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

theorem zeta_coordinates : zeta = (Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2*Complex.I := by
  unfold zeta
  rw [phase_integerClass]
  have h : 2*(Real.pi : ℂ)*Complex.I*((1/8 : ℚ) : ℂ) =
      ((Real.pi/4 : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  rfl

theorem zeta_cube_coordinates :
    zeta^3 = -(Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2*Complex.I := by
  rw [show (3 : ℕ) = 2+1 from rfl, pow_add, zeta_sq, pow_one, zeta_coordinates]
  calc Complex.I * ((Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2*Complex.I) =
      (Real.sqrt 2 : ℂ)/2*Complex.I + (Real.sqrt 2 : ℂ)/2*Complex.I^2 := by ring
       _ = _ := by rw [Complex.I_sq]; ring

end IntegralLattices.GaussCharacter
