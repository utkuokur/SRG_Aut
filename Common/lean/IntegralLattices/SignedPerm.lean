import IntegralLattices.RootLatticeD
import IntegralLattices.IntegerSphereTwo
import Mathlib.Tactic.LinearCombination

/-!
# Signed permutations of the coordinates

For a permutation `σ` of `Fin n` and signs `s : Fin n → ℤˣ`, `signedPerm σ s` is the linear automorphism
`x ↦ (i ↦ s i · x (σ⁻¹ i))` of `E n = ℚⁿ`: the coordinate `x k` moves to position `σ k` and is multiplied by
`s (σ k)`.  It preserves the dot form (`signedPerm_isometry`) and the lattice `D_n`
(`signedPerm_mem_dLattice_iff`), and it moves `c eᵢ` to `±c e_{σ i}` (`signedPerm_smul_e`).

The vectors `±eᵢ ± eⱼ` with `i ≠ j` are exactly the integer vectors of norm 2 (`int_norm_two_rat`), and a
permutation moves two distinct coordinates to `0` and `1` (`exists_perm_two`).

The signed permutations with an even number of minus signs (`minusCount`) are automorphisms of `E8`
(`E8Automorphisms.signedPermAut`).
-/

namespace IntegralLattices.SignedPerm

open RootLatticeD
open scoped BigOperators

/-! ### Signs -/

/-- A unit of `ℤ` as the rational sign `±1`. -/
def sgn (u : ℤˣ) : ℚ := ((u : ℤ) : ℚ)

theorem sgn_one : sgn 1 = 1 := by simp [sgn]

theorem sgn_neg_one : sgn (-1) = -1 := by simp [sgn]

theorem sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := units_cast_mul_self u

theorem sgn_eq_neg_one (a : ℤˣ) (h : sgn a = -1) : a = -1 := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · rw [sgn_one] at h
    norm_num at h
  · rfl

/-- The integer `-1` on a minus sign and `0` on a plus sign. -/
def shift (u : ℤˣ) : ℤ := if u = -1 then -1 else 0

theorem sgn_eq_shift (u : ℤˣ) : sgn u = 2 * shift u + 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [sgn, shift]

variable {n : ℕ}

/-- The number of minus signs of a sign vector. -/
def minusCount (s : Fin n → ℤˣ) : ℕ := (Finset.univ.filter (fun i => s i = -1)).card

theorem sum_shift (s : Fin n → ℤˣ) : ∑ i, shift (s i) = -(minusCount s : ℤ) := by
  rw [minusCount, Finset.card_filter]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold shift
  split_ifs <;> simp

theorem minusCount_comp (s : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) :
    minusCount (s ∘ σ) = minusCount s := by
  simp only [minusCount, Finset.card_filter, Function.comp]
  exact Equiv.sum_comp σ (fun i => if s i = -1 then 1 else 0)

/-! ### Signed permutations -/

/-- The signed permutation `x ↦ (i ↦ s i * x (σ⁻¹ i))`. -/
def signedPerm (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) : E n ≃ₗ[ℚ] E n where
  toFun x i := sgn (s i) * x (σ⁻¹ i)
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' c x := by
    funext i
    simp [mul_left_comm]
  invFun y i := sgn (s (σ i)) * y (σ i)
  left_inv x := by
    funext i
    simp [← mul_assoc, sgn_mul_self]
  right_inv y := by
    funext i
    simp [← mul_assoc, sgn_mul_self]

theorem signedPerm_apply (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (x : E n) (i : Fin n) :
    signedPerm σ s x i = sgn (s i) * x (σ⁻¹ i) := rfl

theorem signedPerm_symm_apply (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (y : E n) (i : Fin n) :
    (signedPerm σ s).symm y i = sgn (s (σ i)) * y (σ i) := rfl

theorem signedPerm_symm (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    (signedPerm σ s).symm = signedPerm σ⁻¹ (s ∘ σ) := by
  apply LinearEquiv.ext
  intro y
  funext i
  rw [signedPerm_symm_apply, signedPerm_apply, inv_inv]
  rfl

theorem signedPerm_isometry (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (x y : E n) :
    dotForm n (signedPerm σ s x) (signedPerm σ s y) = dotForm n x y := by
  simp only [dotForm_apply, signedPerm_apply]
  have h : ∀ i, sgn (s i) * x (σ⁻¹ i) * (sgn (s i) * y (σ⁻¹ i)) = x (σ⁻¹ i) * y (σ⁻¹ i) := by
    intro i
    linear_combination (x (σ⁻¹ i) * y (σ⁻¹ i)) * sgn_mul_self (s i)
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  exact Equiv.sum_comp σ⁻¹ (fun i => x i * y i)

theorem sum_signedPerm (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (x : E n) :
    ∑ i, signedPerm σ s x i = 2 * ∑ i, (shift (s i) : ℚ) * x (σ⁻¹ i) + ∑ i, x i := by
  rw [← Equiv.sum_comp σ⁻¹ x, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signedPerm_apply, sgn_eq_shift]
  ring

/-- A signed permutation moves a multiple of `e i` to a multiple of `e (σ i)`. -/
theorem signedPerm_smul_e (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (c : ℚ) (i : Fin n) :
    signedPerm σ s (c • e i) = (sgn (s (σ i)) * c) • e (σ i) := by
  funext k
  rw [signedPerm_apply]
  simp only [Pi.smul_apply, e_apply, smul_eq_mul]
  by_cases h : k = σ i
  · subst h
    simp
  · have h2 : σ.symm k ≠ i := fun h3 => h (σ.symm_apply_eq.mp h3)
    simp [h, h2]

theorem signedPerm_e (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (i : Fin n) :
    signedPerm σ s (e i) = sgn (s (σ i)) • e (σ i) := by
  have h := signedPerm_smul_e σ s 1 i
  rwa [one_smul, mul_one] at h

/-! ### The sign change of one coordinate -/

/-- The sign change of the coordinate `c`. -/
abbrev signFlip (c : Fin n) : E n ≃ₗ[ℚ] E n := signedPerm 1 fun i => if i = c then -1 else 1

theorem signFlip_apply (c : Fin n) (x : E n) (i : Fin n) :
    signFlip c x i = if i = c then -x i else x i := by
  rw [signedPerm_apply, inv_one, Equiv.Perm.one_apply]
  split_ifs <;> simp [sgn]

theorem signFlip_signFlip (c : Fin n) (x : E n) : signFlip c (signFlip c x) = x := by
  funext i
  rw [signFlip_apply, signFlip_apply]
  split_ifs <;> ring

theorem signFlip_symm (c : Fin n) : (signFlip c).symm = signFlip c :=
  LinearEquiv.ext fun x => (LinearEquiv.symm_apply_eq _).mpr (signFlip_signFlip c x).symm

/-- The sign change of `c` fixes the coordinate vectors `e i` with `i ≠ c`. -/
theorem signFlip_e (c i : Fin n) (h : i ≠ c) : signFlip c (e i) = e i := by
  funext k
  rw [signFlip_apply, e_apply]
  split_ifs with h1 h2 <;> simp_all

/-! ### The lattice `D_n` -/

/-- Signed permutations map `D_n` into itself: sign changes keep the parity of the coordinate sum. -/
theorem signedPerm_mem_dLattice (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) {x : E n}
    (hx : x ∈ dLattice n) : signedPerm σ s x ∈ dLattice n := by
  obtain ⟨hint, m, hm⟩ := hx
  choose k hk using hint
  refine ⟨fun i => ⟨(s i : ℤ) * k (σ⁻¹ i), ?_⟩, ∑ i, shift (s i) * k (σ⁻¹ i) + m, ?_⟩
  · rw [signedPerm_apply, hk, sgn]
    push_cast
    ring
  · rw [sum_signedPerm, hm]
    push_cast
    simp only [hk]
    ring

theorem signedPerm_mem_dLattice_iff (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (x : E n) :
    signedPerm σ s x ∈ dLattice n ↔ x ∈ dLattice n := by
  refine ⟨fun h => ?_, signedPerm_mem_dLattice σ s⟩
  have h' := signedPerm_mem_dLattice σ⁻¹ (s ∘ σ) h
  rwa [← signedPerm_symm, LinearEquiv.symm_apply_apply] at h'

/-! ### The vectors `±eᵢ ± eⱼ` -/

/-- The integer vectors of norm two: `±eᵢ ± eⱼ` with `i ≠ j` (the roots of `D_n`). -/
theorem int_norm_two_rat (x : E n) (hint : ∀ i, ∃ k : ℤ, x i = k) (hn : dotForm n x x = 2) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ a b : ℤˣ, x = sgn a • e i + sgn b • e j := by
  choose k hk using hint
  have hk2 : ∑ i, k i ^ 2 = 2 := by
    have h : ((∑ i, k i ^ 2 : ℤ) : ℚ) = 2 := by
      push_cast
      rw [← hn, dotForm_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hk]; ring
    exact_mod_cast h
  obtain ⟨i, j, hij, hi, hj, h0⟩ := IntegerSphereTwo.normTwo_int_eq k hk2
  refine ⟨i, j, hij, (Int.isUnit_iff.mpr hi).unit, (Int.isUnit_iff.mpr hj).unit, ?_⟩
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul, sgn, IsUnit.unit_spec, hk]
  by_cases hti : t = i
  · subst hti
    simp [hij]
  by_cases htj : t = j
  · subst htj
    simp [hti]
  simp [hti, htj, h0 t hti htj]

/-- The same for a vector of `IntegerSphereTwo.Sphere`, viewed in `E n`. -/
theorem sphere_eq (y : IntegerSphereTwo.Sphere (Fin n)) :
    ∃ (i j : Fin n) (a b : ℤˣ), i ≠ j ∧ (fun m => (y.val m : ℚ)) = sgn a • e i + sgn b • e j := by
  have hn : dotForm n (fun m => (y.val m : ℚ)) (fun m => (y.val m : ℚ)) = 2 := by
    rw [dotForm_apply]
    exact_mod_cast (show (∑ m, y.val m * y.val m : ℤ) = 2 by simpa [sq] using y.property)
  obtain ⟨i, j, hij, a, b, h⟩ := int_norm_two_rat _ (fun m => ⟨y.val m, rfl⟩) hn
  exact ⟨i, j, a, b, hij, h⟩

/-- A permutation moving two distinct indices to `0` and `1`. -/
theorem exists_perm_two {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ i = 0 ∧ σ j = 1 := by
  have hj : Equiv.swap 0 i j ≠ 0 := by
    intro h
    have h2 : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [h, Equiv.swap_apply_right]
    exact hij ((Equiv.swap 0 i).injective h2).symm
  refine ⟨Equiv.swap 1 (Equiv.swap 0 i j) * Equiv.swap 0 i, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) hj.symm
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

end IntegralLattices.SignedPerm
