import IntegralLattices.IntegerNormTwo
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! Complete signed-support coordinates for integer vectors of squared
length two. Unlike the path case, no zero-sum condition is imposed. -/

namespace IntegralLattices.IntegerSphereTwo

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def support (y : ι → ℤ) : Finset ι := Finset.univ.filter (fun i => y i ≠ 0)

omit [DecidableEq ι] in
theorem support_card (y : ι → ℤ) (hn : ∑ i, y i ^ 2 = 2) : (support y).card = 2 := by
  have he (i : ι) : y i ^ 2 = if y i ≠ 0 then (1 : ℤ) else 0 := by
    rcases IntegerNormTwo.coordinate_bound y hn i with h | h | h <;> simp [h]
  simp_rw [he] at hn
  rw [← Finset.sum_filter] at hn
  have hc : ((support y).card : ℤ) = 2 := by simpa [support] using hn
  exact_mod_cast hc

omit [DecidableEq ι] in
/-- An integer vector of norm two is `±eₐ ± e_b` with `a ≠ b`. -/
theorem normTwo_int_eq (y : ι → ℤ) (hn : ∑ i, y i ^ 2 = 2) :
    ∃ a b : ι, a ≠ b ∧ (y a = 1 ∨ y a = -1) ∧ (y b = 1 ∨ y b = -1) ∧
      ∀ i, i ≠ a → i ≠ b → y i = 0 := by
  classical
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (support_card y hn)
  have hmem : ∀ i, y i ≠ 0 ↔ i = a ∨ i = b := by
    intro i
    have := Finset.ext_iff.mp hs i
    simpa [support] using this
  have hval : ∀ i, y i ≠ 0 → y i = 1 ∨ y i = -1 := by
    intro i hi
    rcases IntegerNormTwo.coordinate_bound y hn i with h | h | h
    · exact Or.inr h
    · exact (hi h).elim
    · exact Or.inl h
  refine ⟨a, b, hab, hval a ((hmem a).mpr (Or.inl rfl)), hval b ((hmem b).mpr (Or.inr rfl)),
    fun i hia hib => ?_⟩
  by_contra h
  rcases (hmem i).mp h with h | h
  · exact hia h
  · exact hib h

omit [DecidableEq ι] in
theorem sum_even (y : ι → ℤ) (hn : ∑ i, y i ^ 2 = 2) : Even (∑ i, y i) := by
  have hp : Even (∑ i, y i * (y i - 1)) :=
    Finset.even_sum _ (fun i _ => Int.even_mul_pred_self (y i))
  have he : (∑ i, y i * (y i - 1)) = 2 - ∑ i, y i := by
    rw [← hn, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hp
  have ht := (show Even (2 : ℤ) by decide).sub hp
  simpa using ht

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> simp_all [sign]

abbrev Code (ι : Type*) [Fintype ι] := Σ s : {s : Finset ι // s.card = 2}, (s.val → Bool)

def vector (p : Code ι) (i : ι) : ℤ := if h : i ∈ p.1.val then sign (p.2 ⟨i, h⟩) else 0

theorem vector_support (p : Code ι) : support (vector p) = p.1.val := by
  ext i
  simp only [support, vector]
  by_cases h : i ∈ p.1.val <;> simp [h, sign_ne_zero]

theorem vector_norm (p : Code ι) : ∑ i, vector p i ^ 2 = 2 := by
  have he (i : ι) : vector p i ^ 2 = if i ∈ p.1.val then (1 : ℤ) else 0 := by
    by_cases h : i ∈ p.1.val <;> simp [vector, h, sign_sq]
  simp_rw [he]
  simp [p.1.property]

theorem vector_injective : Function.Injective (vector : Code ι → ι → ℤ) := by
  rintro ⟨s, f⟩ ⟨t, g⟩ h
  have hs : s = t := by
    apply Subtype.ext
    exact (vector_support ⟨s, f⟩).symm.trans ((congrArg support h).trans (vector_support ⟨t, g⟩))
  subst t
  have hf : f = g := by
    funext i
    apply sign_injective
    have he := congrFun h i.val
    simpa [vector, i.property] using he
  subst g
  rfl

theorem normTwo_has_code (y : ι → ℤ) (hn : ∑ i, y i ^ 2 = 2) :
    ∃ p : Code ι, vector p = y := by
  let s : {s : Finset ι // s.card = 2} := ⟨support y, support_card y hn⟩
  let f : s.val → Bool := fun i => decide (y i.val = -1)
  refine ⟨⟨s, f⟩, ?_⟩
  funext i
  by_cases hi : i ∈ support y
  · have hne : y i ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases IntegerNormTwo.coordinate_bound y hn i with h | h | h
    · simp [vector, s, f, hi, sign, h]
    · exact (hne h).elim
    · simp [vector, s, f, hi, sign, h]
  · have hz : y i = 0 := by simpa [support] using hi
    simp [vector, s, hi, hz]

abbrev Sphere (ι : Type*) [Fintype ι] := {y : ι → ℤ // ∑ i, y i ^ 2 = 2}

def ofCode (p : Code ι) : Sphere ι := ⟨vector p, vector_norm p⟩

theorem ofCode_bijective : Function.Bijective (ofCode : Code ι → Sphere ι) := by
  constructor
  · intro p q h
    exact vector_injective (congrArg Subtype.val h)
  · intro y
    obtain ⟨p, hp⟩ := normTwo_has_code y.val y.property
    exact ⟨p, Subtype.ext hp⟩

noncomputable def sphereEquiv : Code ι ≃ Sphere ι := Equiv.ofBijective ofCode ofCode_bijective

omit [DecidableEq ι] in
theorem sphere_card : Nat.card (Sphere ι) = 4 * (Fintype.card ι).choose 2 := by
  classical
  rw [← Nat.card_congr (sphereEquiv (ι := ι)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have he (s : {s : Finset ι // s.card = 2}) : Fintype.card (s.val → Bool) = 4 := by
    simp [s.property]
  simp_rw [he]
  simp [Fintype.card_finset_len, Nat.mul_comm]

omit [DecidableEq ι] in
theorem sphere_finite : Finite (Sphere ι) := by
  classical
  exact Finite.of_equiv (Code ι) sphereEquiv

theorem four_choose_two (n : ℕ) : 4 * n.choose 2 = 2 * n * (n-1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one] at h
  nlinarith

theorem sphere_fin_card (n : ℕ) : Nat.card (Sphere (Fin n)) = 2 * n * (n-1) := by
  rw [sphere_card, Fintype.card_fin, four_choose_two]

end IntegralLattices.IntegerSphereTwo
