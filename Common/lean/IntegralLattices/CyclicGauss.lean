import IntegralLattices.CyclicModels
import IntegralLattices.GaussCharacter

/-!
# Gauss sums of the model forms on `ℤ/4` and `ℤ/4 × ℤ/2`

The values of the character on the model forms (`phase_cyclic`, `phase_binary`) and their Gauss
sums: `gauss (cyclicNorm c) = 2 ζ₈^(2c+1)` (`cyclic_gauss`) and `gauss (binaryNorm d) = 1 + i^(2d+1)`
(`binary_gauss`).
-/

namespace IntegralLattices.CyclicGauss

open DiscriminantNorm CyclicModels GaussCharacter
open scoped BigOperators

def binaryNorm (d : Fin 2) (x : ZMod 2) : ModZ :=
  integerClass (((2*(d.val : ℚ)+1)*(x.val : ℚ)^2)/4)

theorem phase_cyclic (c : Fin 4) (x : ZMod 4) :
    phase (cyclicNorm c x) = zeta^((2*c.val+1)*x.val^2) := by
  rw [← phase_eighth]
  congr 1
  unfold cyclicNorm
  congr 1
  push_cast
  rfl

theorem phase_quarter_multiple (n : ℕ) :
    phase (integerClass ((n : ℚ)/4)) = Complex.I^n := by
  have h : integerClass ((n : ℚ)/4) = n • integerClass (1/4) := by
    rw [← map_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  rw [h, phase.map_nsmul_eq_pow, phase_quarter]

theorem phase_binary (d : Fin 2) (x : ZMod 2) :
    phase (binaryNorm d x) = Complex.I^((2*d.val+1)*x.val^2) := by
  rw [← phase_quarter_multiple]
  congr 1
  unfold binaryNorm
  congr 1
  push_cast
  rfl

theorem cyclic_gauss (c : Fin 4) : gauss (cyclicNorm c) = 2*zeta^(2*c.val+1) := by
  have h4 : zeta^((2*c.val+1)*4) = -1 := by
    rw [Nat.mul_comm (2*c.val+1) 4, pow_mul, zeta_four]
    simp [pow_add, pow_mul]
  have h9 : zeta^((2*c.val+1)*9) = zeta^(2*c.val+1) := by
    rw [pow_eq_pow_mod ((2*c.val+1)*9) zeta_eight]
    congr 1
    have hlt : 2*c.val+1 < 8 := by omega
    simp [Nat.mul_mod, Nat.mod_eq_of_lt hlt]
  unfold gauss
  simp_rw [phase_cyclic]
  change (∑ x : Fin 4, zeta^((2*c.val+1)*x.val^2)) = _
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.mul_zero, Nat.mul_one, pow_zero]
  rw [h4, h9]
  ring

theorem binary_gauss (d : Fin 2) : gauss (binaryNorm d) = 1+Complex.I^(2*d.val+1) := by
  unfold gauss
  simp_rw [phase_binary]
  change (∑ x : Fin 2, Complex.I^((2*d.val+1)*x.val^2)) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero]

end IntegralLattices.CyclicGauss
