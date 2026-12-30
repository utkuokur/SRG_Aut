import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# Numbers in base `2^F` with bounded digits

A sum `∑ i ∈ s, c i * 2^(F * e i)` is a number in base `2^F` whose digit at position `k` is
`∑ i ∈ s with e i = k, c i`, provided every such digit sum is below `2^F` (no carries).  Then a block of digits is
read off by division and remainder (`div_mod_eq`), and the product of two such sums is again such a sum
(`mul_sum_pow`); with an injective second position function its digit sums are bounded by
`(∑ a) * (max b)` (`digit_product_le`).  The kernel computations of `Enum` and `Check` pack integer vectors into
single natural numbers this way, so that one multiplication computes many inner products at once.
-/

namespace KovalSRG69.Catalogue

open Finset

variable {ι κ : Type*}

/-- The terms at positions below `m` sum to less than `2^(F*m)`. -/
theorem sum_lt_of_digits (F : ℕ) (s : Finset ι) (e c : ι → ℕ)
    (h : ∀ k, ∑ i ∈ s with e i = k, c i < 2 ^ F) (m : ℕ) :
    ∑ i ∈ s with e i < m, c i * 2 ^ (F * e i) < 2 ^ (F * m) := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (s.filter fun i => e i < m + 1) =
        (s.filter fun i => e i < m) ∪ (s.filter fun i => e i = m) := by
      rw [← filter_or]; exact filter_congr fun i _ => by omega
    have hdisj : Disjoint (s.filter fun i => e i < m) (s.filter fun i => e i = m) := by
      rw [disjoint_filter]; intro i _ h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have hm : ∑ i ∈ s with e i = m, c i * 2 ^ (F * e i) = (∑ i ∈ s with e i = m, c i) * 2 ^ (F * m) := by
      rw [sum_mul]; refine sum_congr rfl fun i hi => ?_; rw [(mem_filter.1 hi).2]
    rw [hm]
    have hpow : 2 ^ (F * (m + 1)) = 2 ^ F * 2 ^ (F * m) := by rw [mul_add, mul_one, pow_add, mul_comm]
    rw [hpow]
    have h1 : ((∑ i ∈ s with e i = m, c i) + 1) * 2 ^ (F * m) ≤ 2 ^ F * 2 ^ (F * m) :=
      Nat.mul_le_mul_right _ (h m)
    rw [Nat.add_mul, one_mul] at h1
    omega

/-- `c * 2^(F*e) = 2^(F*m) * (c * 2^(F*(e-m)))` for `m ≤ e`. -/
theorem mul_pow_shift (F c e m : ℕ) (h : m ≤ e) : c * 2 ^ (F * e) = 2 ^ (F * m) * (c * 2 ^ (F * (e - m))) := by
  rw [mul_left_comm, ← pow_add, ← mul_add, Nat.add_sub_cancel' h]

/-- A block of `r` digits starting at position `m`. -/
theorem div_mod_eq (F : ℕ) (s : Finset ι) (e c : ι → ℕ) (h : ∀ k, ∑ i ∈ s with e i = k, c i < 2 ^ F)
    (m r : ℕ) :
    (∑ i ∈ s, c i * 2 ^ (F * e i)) / 2 ^ (F * m) % 2 ^ (F * r) =
      ∑ i ∈ s with m ≤ e i ∧ e i < m + r, c i * 2 ^ (F * (e i - m)) := by
  classical
  have hsplit : ∑ i ∈ s, c i * 2 ^ (F * e i) =
      ∑ i ∈ s with e i < m, c i * 2 ^ (F * e i) +
        (∑ i ∈ s with m ≤ e i ∧ e i < m + r, c i * 2 ^ (F * e i) +
          ∑ i ∈ s with m + r ≤ e i, c i * 2 ^ (F * e i)) := by
    rw [← sum_filter_add_sum_filter_not s (fun i => e i < m)]
    congr 1
    have hn : (s.filter fun i => ¬ e i < m) =
        (s.filter fun i => m ≤ e i ∧ e i < m + r) ∪ (s.filter fun i => m + r ≤ e i) := by
      rw [← filter_or]; exact filter_congr fun i _ => by omega
    have hd : Disjoint (s.filter fun i => m ≤ e i ∧ e i < m + r) (s.filter fun i => m + r ≤ e i) := by
      rw [disjoint_filter]; intro i _ h1 h2; omega
    rw [hn, sum_union hd]
  have hmid : ∑ i ∈ s with m ≤ e i ∧ e i < m + r, c i * 2 ^ (F * e i) =
      2 ^ (F * m) * ∑ i ∈ s with m ≤ e i ∧ e i < m + r, c i * 2 ^ (F * (e i - m)) := by
    rw [mul_sum]; exact sum_congr rfl fun i hi => mul_pow_shift F (c i) (e i) m (mem_filter.1 hi).2.1
  have hhi : ∑ i ∈ s with m + r ≤ e i, c i * 2 ^ (F * e i) =
      2 ^ (F * m) * (2 ^ (F * r) * ∑ i ∈ s with m + r ≤ e i, c i * 2 ^ (F * (e i - (m + r)))) := by
    rw [← mul_assoc, ← pow_add, ← mul_add, mul_sum]
    exact sum_congr rfl fun i hi => mul_pow_shift F (c i) (e i) (m + r) (mem_filter.1 hi).2
  have hlo := sum_lt_of_digits F s e c h m
  have hmid_lt : ∑ i ∈ s with m ≤ e i ∧ e i < m + r, c i * 2 ^ (F * (e i - m)) < 2 ^ (F * r) := by
    have := sum_lt_of_digits F (s.filter fun i => m ≤ e i) (fun i => e i - m) c (fun k => by
      calc ∑ i ∈ s.filter (fun i => m ≤ e i) with e i - m = k, c i
          = ∑ i ∈ s with e i = m + k, c i := by
            apply sum_congr _ (fun _ _ => rfl)
            rw [filter_filter]; exact filter_congr fun i _ => by omega
        _ < 2 ^ F := h _) r
    rw [filter_filter] at this
    convert this using 2
    exact filter_congr fun i _ => by omega
  rw [hsplit, hmid, hhi, ← mul_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid_lt]

/-- One digit. -/
theorem div_mod_digit (F : ℕ) (s : Finset ι) (e c : ι → ℕ) (h : ∀ k, ∑ i ∈ s with e i = k, c i < 2 ^ F)
    (m : ℕ) :
    (∑ i ∈ s, c i * 2 ^ (F * e i)) / 2 ^ (F * m) % 2 ^ F = ∑ i ∈ s with e i = m, c i := by
  classical
  have := div_mod_eq F s e c h m 1
  rw [mul_one] at this
  rw [this]
  apply sum_congr (filter_congr fun i _ => by omega)
  · intro i hi
    rw [show e i - m = 0 by have := (mem_filter.1 hi).2; omega, mul_zero, pow_zero, mul_one]

/-- The product of two packed sums. -/
theorem mul_sum_pow (F : ℕ) (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ) (p : ι → ℕ) (q : κ → ℕ) :
    (∑ i ∈ s, a i * 2 ^ (F * p i)) * (∑ j ∈ t, b j * 2 ^ (F * q j)) =
      ∑ x ∈ s ×ˢ t, (a x.1 * b x.2) * 2 ^ (F * (p x.1 + q x.2)) := by
  rw [sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_add, pow_add]; exact mul_mul_mul_comm _ _ _ _

/-- The digit sums of a product, when the second position function is injective. -/
theorem digit_product_le (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ) (p : ι → ℕ) (q : κ → ℕ)
    (hq : Set.InjOn q t) (B : ℕ) (hb : ∀ j ∈ t, b j ≤ B) (k : ℕ) :
    ∑ x ∈ s ×ˢ t with p x.1 + q x.2 = k, a x.1 * b x.2 ≤ (∑ i ∈ s, a i) * B := by
  classical
  rw [sum_filter, sum_product, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  have hcard : (t.filter fun j => p i + q j = k).card ≤ 1 := by
    rw [card_le_one]
    intro j1 h1 j2 h2
    simp only [mem_filter] at h1 h2
    exact hq h1.1 h2.1 (by omega)
  calc ∑ j ∈ t with p i + q j = k, a i * b j ≤ ∑ j ∈ t with p i + q j = k, a i * B :=
        sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hb j (mem_filter.1 hj).1)
    _ = (t.filter fun j => p i + q j = k).card * (a i * B) := by rw [sum_const, smul_eq_mul]
    _ ≤ 1 * (a i * B) := Nat.mul_le_mul_right _ hcard
    _ = a i * B := one_mul _

end KovalSRG69.Catalogue
