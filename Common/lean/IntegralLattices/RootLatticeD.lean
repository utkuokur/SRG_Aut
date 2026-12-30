import IntegralLattices.EvenExtension
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! The root lattice `D_n`: integer vectors with even coordinate sum
inside `Fin n → ℚ` with the dot form, which is positive definite. Its
dual is characterized by half integral coordinates with a common
fractional part. -/

namespace IntegralLattices.RootLatticeD

open LinearMap (BilinForm)
open EvenExtension
open scoped BigOperators

/-- A unit of `ℤ`, cast to `ℚ`, squares to `1`. -/
theorem units_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℚ) * ((u : ℤ) : ℚ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

abbrev E (n : ℕ) := Fin n → ℚ

/-! ### The dot form -/

def dotForm (n : ℕ) : BilinForm ℚ (E n) :=
  LinearMap.mk₂ ℚ (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

theorem dotForm_apply (n : ℕ) (x y : E n) : dotForm n x y = ∑ i, x i * y i := rfl

theorem dotForm_isSymm (n : ℕ) : (dotForm n).IsSymm := by
  constructor
  intro x y
  simp only [dotForm_apply, mul_comm]

theorem dotForm_posDef (n : ℕ) : (dotForm n).toQuadraticMap.PosDef := by
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change 0 < ∑ i, x i * x i
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- A constant summed over the `n` coordinates. -/
theorem sum_const_fin (n : ℕ) (c : ℚ) : ∑ _i : Fin n, c = n * c := by
  simp [Finset.sum_const]

/-! ### The coordinate vectors -/

/-- The standard basis vector `e_a`. -/
def e {n : ℕ} (a : Fin n) : E n := Pi.single a 1

theorem e_apply {n : ℕ} (a i : Fin n) : e a i = if i = a then 1 else 0 := Pi.single_apply a 1 i

theorem dotForm_e_left {n : ℕ} (a : Fin n) (y : E n) : dotForm n (e a) y = y a := by
  simp [dotForm_apply, e, Pi.single_apply]

theorem dotForm_e_right {n : ℕ} (x : E n) (b : Fin n) : dotForm n x (e b) = x b := by
  simp [dotForm_apply, e, Pi.single_apply]

theorem dotForm_e_e {n : ℕ} (a b : Fin n) : dotForm n (e a) (e b) = if a = b then 1 else 0 := by
  rw [dotForm_e_left, e_apply]

theorem dotForm_e_sub_left {n : ℕ} (a b : Fin n) (y : E n) :
    dotForm n (e a - e b) y = y a - y b := by
  rw [map_sub, LinearMap.sub_apply, dotForm_e_left, dotForm_e_left]

theorem dotForm_e_add_left {n : ℕ} (a b : Fin n) (y : E n) :
    dotForm n (e a + e b) y = y a + y b := by
  rw [map_add, LinearMap.add_apply, dotForm_e_left, dotForm_e_left]

theorem dotForm_e_sub_right {n : ℕ} (x : E n) (a b : Fin n) :
    dotForm n x (e a - e b) = x a - x b := by
  rw [map_sub, dotForm_e_right, dotForm_e_right]

theorem dotForm_e_add_right {n : ℕ} (x : E n) (a b : Fin n) :
    dotForm n x (e a + e b) = x a + x b := by
  rw [map_add, dotForm_e_right, dotForm_e_right]

/-! ### The lattice `D_n` -/

def dLattice (n : ℕ) : Submodule ℤ (E n) where
  carrier := {x | (∀ i, ∃ k : ℤ, x i = k) ∧ ∃ m : ℤ, ∑ i, x i = 2*m}
  zero_mem' := ⟨fun _ => ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, mx, hmx⟩ ⟨hy, my, hmy⟩
    refine ⟨fun i => ?_, mx+my, ?_⟩
    · obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      exact ⟨a+b, by simp [ha, hb]⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hmx, hmy]
      push_cast
      ring
  smul_mem' := by
    rintro c x ⟨hx, mx, hmx⟩
    refine ⟨fun i => ?_, c*mx, ?_⟩
    · obtain ⟨a, ha⟩ := hx i
      exact ⟨c*a, by simp [ha, zsmul_eq_mul]⟩
    · simp only [Pi.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, hmx]
      push_cast
      ring

/-- `D_n` is even: `k^2 - k = k(k-1)` is even for every integer `k`. -/
theorem dLattice_even (n : ℕ) : EvenOn (dotForm n) (dLattice n) := by
  rintro x ⟨hx, m, hm⟩
  choose k hk using hx
  have hsum : ∑ i, k i = 2*m := by
    have h : ((∑ i, k i : ℤ) : ℚ) = ((2*m : ℤ) : ℚ) := by
      push_cast
      rw [← hm]
      exact Finset.sum_congr rfl (fun i _ => (hk i).symm)
    exact_mod_cast h
  have heven : Even (∑ i, k i * k i) := by
    have h1 : ∑ i, k i * k i = ∑ i, k i * (k i - 1) + ∑ i, k i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1, hsum]
    exact (Finset.even_sum _ (fun i _ => Int.even_mul_pred_self (k i))).add (even_two_mul m)
  obtain ⟨j, hj⟩ := heven
  refine ⟨j, ?_⟩
  rw [dotForm_apply]
  have h : ∑ i, x i * x i = ((∑ i, k i * k i : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl (fun i _ => by rw [hk i])
  rw [h, hj]
  push_cast
  ring

theorem dLattice_integral (n : ℕ) : dLattice n ≤ (dotForm n).dualSubmodule (dLattice n) := by
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩
  choose k hk using hx
  choose l hl using hy
  apply Submodule.mem_one.mpr
  refine ⟨∑ i, k i * l i, ?_⟩
  change ((∑ i, k i * l i : ℤ) : ℚ) = ∑ i, x i * y i
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [hk i, hl i])

/-! ### The dual lattice -/

theorem twoSingle_mem_dLattice (n : ℕ) (i : Fin n) :
    (Pi.single i (2 : ℚ) : E n) ∈ dLattice n := by
  refine ⟨fun j => ⟨if j = i then 2 else 0, ?_⟩, 1, ?_⟩
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · simp [Finset.sum_pi_single']

theorem singleSub_mem_dLattice (n : ℕ) (i j : Fin n) :
    (Pi.single i (1 : ℚ) - Pi.single j 1 : E n) ∈ dLattice n := by
  refine ⟨fun l => ⟨(if l = i then 1 else 0) - (if l = j then 1 else 0), ?_⟩, 0, ?_⟩
  · rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  · simp [Finset.sum_sub_distrib, Finset.sum_pi_single']

/-- A vector pairs integrally with `D_n` iff its coordinates are half
integers with a common fractional part. -/
theorem mem_dual_dLattice (n : ℕ) (hn : 0 < n) (x : E n) :
    x ∈ (dotForm n).dualSubmodule (dLattice n) ↔
      (∀ i, ∃ k : ℤ, 2 * x i = k) ∧ (∀ i j, ∃ k : ℤ, x i - x j = k) := by
  constructor
  · intro hx
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hx _ (twoSingle_mem_dLattice n i))
      refine ⟨k, ?_⟩
      change (k : ℚ) = dotForm n x (Pi.single i 2) at hk
      rw [hk, dotForm_apply]
      simp [Pi.single_apply, mul_comm]
    · obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hx _ (singleSub_mem_dLattice n i j))
      refine ⟨k, ?_⟩
      change (k : ℚ) = dotForm n x (Pi.single i 1 - Pi.single j 1) at hk
      rw [hk, dotForm_apply]
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  · rintro ⟨h1, h2⟩ y ⟨hy, m, hm⟩
    let i₀ : Fin n := ⟨0, hn⟩
    choose l hl using hy
    obtain ⟨a, ha⟩ := h1 i₀
    choose d hd using fun i => h2 i i₀
    apply Submodule.mem_one.mpr
    refine ⟨∑ i, d i * l i + a * m, ?_⟩
    change ((∑ i, d i * l i + a * m : ℤ) : ℚ) = ∑ i, x i * y i
    push_cast
    have hterm : ∀ i, x i * y i = (d i : ℚ) * (l i : ℚ) + x i₀ * y i := by
      intro i
      rw [← hd i, hl i]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum,
      hm, ← ha]
    ring

/-- The all-halves vector. -/
def half (n : ℕ) : E n := fun _ => 1/2

theorem half_apply (n : ℕ) (i : Fin n) : half n i = 1/2 := rfl

theorem dotForm_half_right {n : ℕ} (y : E n) : dotForm n y (half n) = (∑ i, y i) / 2 := by
  simp only [dotForm_apply, half_apply, ← Finset.sum_mul]
  ring

theorem dotForm_half_half (n : ℕ) : dotForm n (half n) (half n) = n / 4 := by
  rw [dotForm_half_right]
  simp only [half_apply, sum_const_fin]
  ring

theorem dotForm_half_of_dLattice {n : ℕ} (y : E n) (hy : y ∈ dLattice n) :
    ∃ m : ℤ, dotForm n y (half n) = m := by
  obtain ⟨m, hm⟩ := hy.2
  exact ⟨m, by rw [dotForm_half_right, hm]; ring⟩

theorem dotForm_half_mem_one {n : ℕ} (y : E n) (hy : y ∈ dLattice n) :
    dotForm n y (half n) ∈ (1 : Submodule ℤ ℚ) := by
  obtain ⟨m, hm⟩ := dotForm_half_of_dLattice y hy
  exact Submodule.mem_one.mpr ⟨m, hm.symm⟩

theorem half_mem_dual (n : ℕ) (hn : 0 < n) :
    half n ∈ (dotForm n).dualSubmodule (dLattice n) := by
  rw [mem_dual_dLattice n hn]
  exact ⟨fun i => ⟨1, by norm_num [half_apply]⟩, fun i j => ⟨0, by simp [half_apply]⟩⟩

/-- Every dual vector becomes an integer vector after subtracting `0` or
`1` copies of the all-halves vector. -/
theorem dual_integer_shift (n : ℕ) (hn : 0 < n) (x : E n)
    (hx : x ∈ (dotForm n).dualSubmodule (dLattice n)) :
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ ∀ i, ∃ k : ℤ, (x - c • half n) i = k := by
  obtain ⟨h1, h2⟩ := (mem_dual_dLattice n hn x).mp hx
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨a, ha⟩ := h1 i₀
  rcases Int.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨0, Or.inl rfl, fun i => ?_⟩
    obtain ⟨d, hd⟩ := h2 i i₀
    refine ⟨d + b, ?_⟩
    have hab : (a : ℚ) = b + b := by exact_mod_cast hb
    simp only [Pi.sub_apply, zero_smul, Pi.zero_apply, sub_zero]
    push_cast
    linarith
  · refine ⟨1, Or.inr rfl, fun i => ?_⟩
    obtain ⟨d, hd⟩ := h2 i i₀
    refine ⟨d + b, ?_⟩
    have hab : (a : ℚ) = 2*b + 1 := by exact_mod_cast hb
    simp only [Pi.sub_apply, one_smul, half_apply]
    push_cast
    linarith

/-- An integer vector lies in `D_n` or differs from a fixed odd-sum
integer vector by an element of `D_n`. -/
theorem integer_vector_congr (n : ℕ) (z w : E n) (hz : ∀ i, ∃ k : ℤ, z i = k)
    (hw : ∀ i, ∃ k : ℤ, w i = k) (hwodd : ∃ m : ℤ, ∑ i, w i = 2*m + 1) :
    z ∈ dLattice n ∨ z - w ∈ dLattice n := by
  choose l hl using hz
  choose r hr using hw
  obtain ⟨m, hm⟩ := hwodd
  have hsum : ∑ i, z i = ((∑ i, l i : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl (fun i _ => hl i)
  rcases Int.even_or_odd (∑ i, l i) with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    refine ⟨fun i => ⟨l i, hl i⟩, t, ?_⟩
    rw [hsum, ht]
    push_cast
    ring
  · right
    refine ⟨fun i => ⟨l i - r i, ?_⟩, t - m, ?_⟩
    · rw [Pi.sub_apply, hl i, hr i]
      push_cast
      ring
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, hm, ht]
      push_cast
      ring

end IntegralLattices.RootLatticeD
