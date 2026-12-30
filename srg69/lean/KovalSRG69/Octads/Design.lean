import KovalSRG69.Octads.Membership

/-!
# Designs of concrete octads: intersections and disjoint blocks

Let `S : V → Finset (Fin 24)` be a family of octads of the concrete Golay code in which every point lies in 23
members and every pair of points in 7 (`IsOctadDesign`).  For any octad `O`,
`Σ_k |O ∩ S k| = 184` and `Σ_k |O ∩ S k|² = 576`; two distinct octads meet in 0, 2 or 4 points (the code is doubly
even with minimum distance 8).  Solving: the members are distinct and pairwise meet in 2 or 4 points
(`inter_card_of_ne`), and an octad outside the family is disjoint from exactly 3 members and meets exactly 26 in
four points (`card_disjoint`, `card_inter_four`).
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-! ### Words of sets -/

theorem wordOf_symmDiff (T T' : Finset (Fin 24)) :
    wordOf (symmDiff T T') = wordOf T + wordOf T' := by
  funext i
  simp only [wordOf, Finset.mem_symmDiff, Pi.add_apply]
  by_cases h : i ∈ T <;> by_cases h' : i ∈ T' <;> simp [h, h']

theorem support_wordOf (T : Finset (Fin 24)) : support (wordOf T) = T := by
  ext i
  simp [support, wordOf]

theorem wordOf_support (w : BinWord 24) : wordOf (support w) = w := by
  funext i
  simp only [wordOf, support, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (w i) with h' | h'
    · exact h'.symm
    · exact absurd h' h

theorem weight_wordOf (T : Finset (Fin 24)) : weight (wordOf T) = T.card := by
  unfold weight
  congr 1
  ext i
  simp [wordOf]

theorem dot_wordOf (T T' : Finset (Fin 24)) : dot (wordOf T) (wordOf T') = ((T ∩ T').card : ZMod 2) := by
  simp only [dot, wordOf, mul_ite, mul_one, mul_zero]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ T ∩ T')]
  rw [Finset.sum_eq_zero (s := univ.filter fun i => i ∉ T ∩ T') fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_inter, not_and] at hi
    by_cases h : i ∈ T' <;> simp [h]; exact fun h' => (hi.2 h' h)]
  rw [add_zero, Finset.filter_mem_eq_inter, univ_inter]
  exact Finset.sum_congr rfl fun i hi => by
    simp [(Finset.mem_inter.1 hi).1, (Finset.mem_inter.1 hi).2]

theorem card_symmDiff_add (T T' : Finset (Fin 24)) :
    (symmDiff T T').card + 2 * (T ∩ T').card = T.card + T'.card := by
  have e1 := Finset.card_sdiff_add_card_inter T T'
  have e2 := Finset.card_sdiff_add_card_inter T' T
  have e3 : (symmDiff T T').card = (T \ T').card + (T' \ T).card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Finset.inter_comm] at e2
  omega

/-! ### The concrete code is doubly even -/

theorem row_card_four_dvd : ∀ i : Fin 12, 4 ∣ weight (row i) := by
  decide

theorem four_dvd_weight {w : BinWord 24} (hw : w ∈ extendedBinaryGolayConcrete) : 4 ∣ weight w := by
  obtain ⟨m, rfl⟩ := hw
  rw [encode_eq_sum]
  -- induction on the set of rows in the sum
  suffices h : ∀ s : Finset (Fin 12), 4 ∣ weight (∑ i ∈ s, m i • row i) by simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, by simp [weight]⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    set x := ∑ i ∈ s, m i • row i
    have hx : x ∈ extendedBinaryGolayConcrete := by
      rw [mem_concrete_iff]
      intro k
      rw [dot_sum_left]
      exact Finset.sum_eq_zero fun i _ => by rw [dot_smul_left', dot_row_row, mul_zero]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (m j) with h | h
    · simpa [h] using ih
    · rw [h, one_smul]
      set A := support (row j)
      set Bx := support x
      have hd : Even (Bx ∩ A).card := by
        have := (mem_concrete_iff x).1 hx j
        rwa [← wordOf_support (row j), ← wordOf_support x, dot_wordOf, ZMod.natCast_eq_zero_iff_even] at this
      have e1 : weight (row j + x) = (symmDiff A Bx).card := by
        rw [← weight_wordOf, wordOf_symmDiff, wordOf_support, wordOf_support]
      have e2 : weight (row j) = A.card := by rw [← weight_wordOf, wordOf_support]
      have e3 : weight x = Bx.card := by rw [← weight_wordOf, wordOf_support]
      have hc := card_symmDiff_add A Bx
      rw [Finset.inter_comm] at hd
      obtain ⟨a, ha⟩ := hd
      obtain ⟨b, hb⟩ := row_card_four_dvd j
      obtain ⟨c, hc'⟩ := ih
      exact ⟨b + c - a, by omega⟩

/-! ### Octads -/

/-- An octad of the concrete code. -/
def IsOctad (T : Finset (Fin 24)) : Prop := wordOf T ∈ extendedBinaryGolayConcrete ∧ T.card = 8

/-- Two octads meet in 0, 2, 4 or 8 points, and in 8 only if they are equal. -/
theorem inter_card_octads {O O' : Finset (Fin 24)} (hO : IsOctad O) (hO' : IsOctad O') :
    (O ∩ O').card = 0 ∨ (O ∩ O').card = 2 ∨ (O ∩ O').card = 4 ∨ O = O' := by
  by_cases he : O = O'
  · exact Or.inr (Or.inr (Or.inr he))
  have hne : wordOf O ≠ wordOf O' := fun h => he (by rw [← support_wordOf O, h, support_wordOf])
  have hmem : wordOf (symmDiff O O') ∈ extendedBinaryGolayConcrete := by
    rw [wordOf_symmDiff]
    exact extendedBinaryGolayConcrete_linear.2 _ _ hO.1 hO'.1
  have h4 := four_dvd_weight hmem
  have h8 : 8 ≤ hammingDist (wordOf O) (wordOf O') :=
    GolayBounds.hammingDist_ge_of_minDist_ge _
      (IsExtendedBinaryGolayCode.minDist_ge _ isExtendedBinaryGolayCode_extendedBinaryGolayConcrete) hO.1 hO'.1 hne
  have hd : hammingDist (wordOf O) (wordOf O') = (symmDiff O O').card := by
    rw [hammingDist, ← weight_wordOf, wordOf_symmDiff]
    rfl
  rw [weight_wordOf] at h4
  rw [hd] at h8
  have hc := card_symmDiff_add O O'
  have hi : (O ∩ O').card ≤ 8 := hO.2 ▸ Finset.card_le_card Finset.inter_subset_left
  rw [hO.2, hO'.2] at hc
  obtain ⟨a, ha⟩ := h4
  omega

/-! ### Designs -/

/-- A family of octads in which every point lies in 23 members and every pair of points in 7. -/
structure IsOctadDesign {V : Type*} [Fintype V] (S : V → Finset (Fin 24)) : Prop where
  octad : ∀ k, IsOctad (S k)
  point : ∀ x, (univ.filter fun k => x ∈ S k).card = 23
  pair : ∀ x y, x ≠ y → (univ.filter fun k => x ∈ S k ∧ y ∈ S k).card = 7

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

theorem card_inter_eq_sum (O T : Finset (Fin 24)) : (O ∩ T).card = ∑ x ∈ O, if x ∈ T then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

theorem sum_inter (hS : IsOctadDesign S) (O : Finset (Fin 24)) : ∑ k, (O ∩ S k).card = 23 * O.card := by
  simp only [card_inter_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, hS.point, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_inter_sq (hS : IsOctadDesign S) (O : Finset (Fin 24)) :
    ∑ k, (O ∩ S k).card ^ 2 = 23 * O.card + 7 * (O.card * (O.card - 1)) := by
  have hsq : ∀ k, (O ∩ S k).card ^ 2 = ∑ x ∈ O, ∑ y ∈ O, if x ∈ S k ∧ y ∈ S k then 1 else 0 := by
    intro k
    rw [sq, card_inter_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ S k <;> by_cases hy : y ∈ S k <;> simp [hx, hy]
  simp only [hsq]
  rw [Finset.sum_comm]
  have : ∀ x ∈ O, ∑ k, ∑ y ∈ O, (if x ∈ S k ∧ y ∈ S k then 1 else 0) = 23 + 7 * (O.card - 1) := by
    intro x hx
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase O _ hx]
    have h1 : ∑ k, (if x ∈ S k ∧ x ∈ S k then 1 else 0) = 23 := by
      simp only [and_self]
      rw [← Finset.card_filter, hS.point]
    have h2 : ∀ y ∈ O.erase x, ∑ k, (if x ∈ S k ∧ y ∈ S k then 1 else 0) = 7 := fun y hy => by
      rw [← Finset.card_filter, hS.pair x y (Finset.ne_of_mem_erase hy).symm]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  rcases Nat.eq_zero_or_pos O.card with h | h
  · simp [h]
  · obtain ⟨n, hn⟩ : ∃ n, O.card = n + 1 := ⟨O.card - 1, by omega⟩
    rw [hn]
    simp only [Nat.add_sub_cancel]
    ring

theorem card_eq_69 (hS : IsOctadDesign S) : Fintype.card V = 69 := by
  have h := sum_inter hS univ
  simp only [Finset.univ_inter, (hS.octad _).2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fin] at h
  omega

/-- The numbers of members meeting an octad `O` in 0, 2, 4 and 8 points. -/
theorem counts (hS : IsOctadDesign S) {O : Finset (Fin 24)} (hO : IsOctad O) :
    let n := fun i => (univ.filter fun k => (O ∩ S k).card = i).card
    n 0 = 3 - 3 * n 8 ∧ n 2 = 40 + 8 * n 8 ∧ n 4 = 26 - 6 * n 8 ∧ n 8 ≤ 1 := by
  intro n
  have hval : ∀ k, (O ∩ S k).card = 0 ∨ (O ∩ S k).card = 2 ∨ (O ∩ S k).card = 4 ∨ (O ∩ S k).card = 8 := by
    intro k
    rcases inter_card_octads hO (hS.octad k) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by rw [h, Finset.inter_self]; exact (hS.octad k).2)))
  have key : ∀ g : ℕ → ℕ, ∑ k, g (O ∩ S k).card = g 0 * n 0 + g 2 * n 2 + g 4 * n 4 + g 8 * n 8 := by
    intro g
    have : ∀ k, g (O ∩ S k).card = g 0 * (if (O ∩ S k).card = 0 then 1 else 0) +
        g 2 * (if (O ∩ S k).card = 2 then 1 else 0) + g 4 * (if (O ∩ S k).card = 4 then 1 else 0) +
        g 8 * (if (O ∩ S k).card = 8 then 1 else 0) := by
      intro k
      rcases hval k with h | h | h | h <;> simp [h]
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
    rfl
  have e0 := key fun _ => 1
  have e1 := key id
  have e2 := key fun i => i ^ 2
  simp only [Finset.sum_const, Finset.card_univ, card_eq_69 hS, smul_eq_mul, mul_one, id] at e0 e1 e2
  rw [sum_inter hS, hO.2] at e1
  rw [sum_inter_sq hS, hO.2] at e2
  norm_num at e0 e1 e2
  omega

/-- **Members of the design pairwise meet in 2 or 4 points.** -/
theorem inter_card_of_ne (hS : IsOctadDesign S) {k l : V} (hkl : k ≠ l) :
    (S k ∩ S l).card = 2 ∨ (S k ∩ S l).card = 4 := by
  classical
  obtain ⟨h0, -, -, h8⟩ := counts hS (hS.octad k)
  simp only at h0 h8
  have hk8 : (S k ∩ S k).card = 8 := by rw [Finset.inter_self]; exact (hS.octad k).2
  -- `n 8 ≥ 1` (the member itself), so `n 8 = 1` and `n 0 = 0`
  have hn8 : 1 ≤ (univ.filter fun m => (S k ∩ S m).card = 8).card :=
    Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk8⟩⟩
  have hl : (S k ∩ S l).card ≠ 8 := by
    intro hl
    have : 2 ≤ (univ.filter fun m => (S k ∩ S m).card = 8).card := by
      rw [← Finset.card_pair hkl]
      exact Finset.card_le_card fun m hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk8⟩
        · rw [Finset.mem_singleton] at hm
          subst hm
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
    omega
  have hl0 : (S k ∩ S l).card ≠ 0 := by
    intro hl'
    have : 1 ≤ (univ.filter fun m => (S k ∩ S m).card = 0).card := Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl'⟩⟩
    omega
  rcases inter_card_octads (hS.octad k) (hS.octad l) with h | h | h | h
  · exact absurd h hl0
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (by rw [h, Finset.inter_self]; exact (hS.octad l).2) hl

/-- **An octad outside the design is disjoint from exactly 3 members and meets 26 in four points.** -/
theorem card_disjoint (hS : IsOctadDesign S) {O : Finset (Fin 24)} (hO : IsOctad O) (hnot : ∀ k, S k ≠ O) :
    (univ.filter fun k => (O ∩ S k).card = 0).card = 3 ∧ (univ.filter fun k => (O ∩ S k).card = 4).card = 26 := by
  obtain ⟨h0, -, h4, -⟩ := counts hS hO
  simp only at h0 h4
  have hn8 : (univ.filter fun k => (O ∩ S k).card = 8).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h8
    rcases inter_card_octads hO (hS.octad k) with h | h | h | h
    · omega
    · omega
    · omega
    · exact hnot k h.symm
  simp only [hn8] at h0 h4
  exact ⟨h0, h4⟩

end KovalSRG69.Octads
