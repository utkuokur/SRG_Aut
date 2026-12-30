import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The norm-two vectors in the zero-sum integer lattice are precisely
the differences of two distinct coordinate vectors. -/

namespace IntegralLattices.IntegerNormTwo

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairVector (a b : ι) (i : ι) : ℤ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

theorem pairVector_sum (a b : ι) : ∑ i, pairVector a b i = 0 := by
  simp [pairVector, Finset.sum_sub_distrib]

theorem pairVector_norm (a b : ι) (hab : a ≠ b) :
    ∑ i, pairVector a b i ^ 2 = 2 := by
  have he (i : ι) : pairVector a b i ^ 2 =
      (if i = a then (1 : ℤ) else 0) + (if i = b then 1 else 0) := by
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [pairVector]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem coordinate_bound (y : ι → ℤ) (hn : ∑ i, y i ^ 2 = 2) (i : ι) :
    y i = -1 ∨ y i = 0 ∨ y i = 1 := by
  have hle : y i ^ 2 ≤ 2 := by
    rw [← hn]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
  have hb : -1 ≤ y i ∧ y i ≤ 1 := by constructor <;> nlinarith
  omega

omit [DecidableEq ι] in
theorem positive_count (y : ι → ℤ) (hs : ∑ i, y i = 0) (hn : ∑ i, y i ^ 2 = 2) :
    (Finset.univ.filter (fun i => y i = 1)).card = 1 := by
  have he (i : ι) : y i ^ 2 + y i = 2 * (if y i = 1 then (1 : ℤ) else 0) := by
    rcases coordinate_bound y hn i with h | h | h <;> simp [h]
  have ht := congrArg (fun f : ι → ℤ => ∑ i, f i) (funext he)
  simp only [Finset.sum_add_distrib, hn, hs, add_zero, ← Finset.mul_sum] at ht
  have hsum : (∑ i, if y i = 1 then (1 : ℤ) else 0) = 1 := by omega
  simpa using hsum

theorem zeroSum_normTwo_iff (y : ι → ℤ) :
    (∑ i, y i = 0) ∧ (∑ i, y i ^ 2 = 2) ↔
      ∃ a b : ι, a ≠ b ∧ y = pairVector a b := by
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (positive_count y hs hn)
    have hneg : ∑ i, (-y i) ^ 2 = 2 := by simpa using hn
    have hsneg : ∑ i, -y i = 0 := by simp [hs]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (positive_count (fun i => -y i) hsneg hneg)
    have hapos : y a = 1 := by
      have := Finset.mem_singleton_self a
      rw [← ha] at this
      exact (Finset.mem_filter.mp this).2
    have hbneg : y b = -1 := by
      have := Finset.mem_singleton_self b
      rw [← hb] at this
      have ht := (Finset.mem_filter.mp this).2
      change -y b = 1 at ht
      omega
    refine ⟨a, b, ?_, ?_⟩
    · intro h; subst b; omega
    · funext i
      by_cases hia : i = a
      · subst i
        have hab : a ≠ b := by intro h; subst b; omega
        simp [pairVector, hab, hapos]
      by_cases hib : i = b
      · subst i
        simp [pairVector, hia, hbneg]
      have hp : y i ≠ 1 := by
        intro h
        have hi : i ∈ Finset.univ.filter (fun i => y i = 1) := by simp [h]
        rw [ha] at hi
        exact hia (Finset.mem_singleton.mp hi)
      have hm : y i ≠ -1 := by
        intro h
        have hi : i ∈ Finset.univ.filter (fun i => -y i = 1) := by simp [h]
        rw [hb] at hi
        exact hib (Finset.mem_singleton.mp hi)
      have hz : y i = 0 := by rcases coordinate_bound y hn i with h | h | h <;> tauto
      simp [pairVector, hia, hib, hz]
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨pairVector_sum a b, pairVector_norm a b hab⟩

omit [Fintype ι] in
theorem pairVector_injective : Function.Injective
    (fun p : {p : ι × ι // p.1 ≠ p.2} => pairVector p.val.1 p.val.2) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ he
  have ha := congrFun he a
  have hb := congrFun he b
  simp only [pairVector, ite_eq_right hab, ite_eq_right (Ne.symm hab)] at ha hb
  have hac : a = c := by split_ifs at ha <;> omega
  have hbd : b = d := by split_ifs at hb <;> omega
  subst c; subst d; rfl

end IntegralLattices.IntegerNormTwo
