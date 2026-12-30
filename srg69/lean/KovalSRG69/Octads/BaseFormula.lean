import KovalSRG69.Octads.Formula

/-!
# The constraints which every design satisfies

The definitions are in `Formulas.lean`.  Constraints `Σ_O q(O) x_O = b` (`cEq q b`) and `≥ b` (`cGe q b`); at the assignment of a design they say
`Σ_k q(S k) = b` (`pbSat_cEq`, `pbSat_cGe`).  The families: every point in 23 members (`pointC`), every pair in 7
(`pairC`), two disjoint octads not both members (`disjC`), and the numbers of members disjoint from an octad
(`zeroC`: `n₀ + 3[O ∈ F] = 3`) and meeting it in four points (`fourC`: `n₄ + 6[O ∈ F] = 26`).  The assignment of a
design satisfies `baseFormula` (`baseSat` in `Bridge.lean`).
-/

namespace KovalSRG69.Octads

open Finset GraphCert.PB
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

theorem pbSat_cEq (hS : IsOctadDesign S) (q : ℕ → ℤ) (b : ℤ) :
    pbSat (assign S) (cEq q b) ↔ ∑ k, q (toMask (S k)) = b := by
  simp [pbSat, cEq, literalSum_assign hS]

theorem pbSat_cGe (hS : IsOctadDesign S) (q : ℕ → ℤ) (b : ℤ) :
    pbSat (assign S) (cGe q b) ↔ b ≤ ∑ k, q (toMask (S k)) := by
  simp [pbSat, cGe, literalSum_assign hS]

theorem sum_ind_eq_card (f : V → Bool) : ∑ k, ind (f k) = ((univ.filter fun k => f k = true).card : ℤ) := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by unfold ind; split_ifs <;> simp

theorem testBit_toMask_fin (T : Finset (Fin 24)) (p : Fin 24) : (toMask T).testBit p = decide (p ∈ T) := by
  have h := testBit_toMask T p
  by_cases hp : p ∈ T
  · rw [decide_eq_true hp]
    exact h.2 ⟨p, hp, rfl⟩
  · rw [decide_eq_false hp]
    cases hb : (toMask T).testBit p
    · rfl
    · obtain ⟨i, hi, hip⟩ := h.1 hb
      exact absurd (Fin.ext hip ▸ hi) hp

theorem land_toMask (T T' : Finset (Fin 24)) : toMask T &&& toMask T' = toMask (T ∩ T') := by
  rw [← toMask_ofMask (Nat.and_lt_two_pow _ (toMask_lt T')), ofMask_land, ofMask_toMask, ofMask_toMask]

theorem pop24_toMask (T : Finset (Fin 24)) : pop24 (toMask T) = T.card := by
  rw [← card_ofMask, ofMask_toMask]

theorem beq_toMask (T T' : Finset (Fin 24)) : (toMask T == toMask T') = decide (T = T') := by
  by_cases h : T = T'
  · simp [h]
  · simp [h, toMask_injective.eq_iff]

theorem toMask_eq_zero_iff (T : Finset (Fin 24)) : toMask T = 0 ↔ T = ∅ := by
  constructor
  · intro h; rw [← ofMask_toMask T, h]; ext i; simp [mem_ofMask]
  · rintro rfl; rfl

theorem beq_zero_toMask (T : Finset (Fin 24)) : (toMask T == 0) = decide (T = ∅) := by
  by_cases h : T = ∅
  · simp [h, toMask]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact fun h' => h ((toMask_eq_zero_iff T).1 h')

/-! ### Points and pairs -/

theorem pointC_sat (hS : IsOctadDesign S) (p : Fin 24) : pbSat (assign S) (pointC p) := by
  rw [pointC, pbSat_cEq hS, sum_ind_eq_card]
  simp only [testBit_toMask_fin, decide_eq_true_eq]
  rw [hS.point p]
  rfl

theorem pairC_sat (hS : IsOctadDesign S) {p q : Fin 24} (hpq : p ≠ q) : pbSat (assign S) (pairC p q) := by
  rw [pairC, pbSat_cEq hS, sum_ind_eq_card]
  simp only [testBit_toMask_fin, Bool.and_eq_true, decide_eq_true_eq]
  rw [hS.pair p q hpq]
  rfl

/-! ### Disjoint octads and the counts -/

theorem card_eq_le_one (hS : IsOctadDesign S) (O : Finset (Fin 24)) :
    (univ.filter fun k => S k = O).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k hk l hl
  exact members_distinct hS ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hl).2.symm)

theorem disjC_sat (hS : IsOctadDesign S) {O O' : Finset (Fin 24)} (hdisj : O ∩ O' = ∅) :
    pbSat (assign S) (disjC (toMask O) (toMask O')) := by
  classical
  rw [disjC, pbSat_cGe hS]
  have hsum : ∑ k, (-ind (toMask (S k) == toMask O) - ind (toMask (S k) == toMask O')) =
      -((univ.filter fun k => S k = O).card : ℤ) - ((univ.filter fun k => S k = O').card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have e : ∀ T, (fun k => ind (toMask (S k) == toMask T)) = fun k => ind (decide (S k = T)) := fun T => by
      funext k
      rw [beq_toMask]
    rw [e O, e O', sum_ind_eq_card, sum_ind_eq_card]
    simp
  rw [hsum]
  have h1 := card_eq_le_one hS O
  have h2 := card_eq_le_one hS O'
  -- not both are members: members meet in 2 or 4 points
  have hboth : ¬ ((univ.filter fun k => S k = O).card = 1 ∧ (univ.filter fun k => S k = O').card = 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h2
    have hkm : k ∈ univ.filter fun k => S k = O := by rw [hk]; exact Finset.mem_singleton_self k
    have hlm : l ∈ univ.filter fun k => S k = O' := by rw [hl]; exact Finset.mem_singleton_self l
    have hkO : S k = O := (Finset.mem_filter.1 hkm).2
    have hlO : S l = O' := (Finset.mem_filter.1 hlm).2
    have hkl : k ≠ l := fun h => by
      have hOO : O = O' := hkO.symm.trans (h ▸ hlO)
      rw [← hOO, Finset.inter_self] at hdisj
      have h8 := (hS.octad k).2
      rw [hkO, hdisj] at h8
      simp at h8
    rcases inter_card_of_ne hS hkl with h | h <;> rw [hkO, hlO, hdisj] at h <;> simp at h
  omega

theorem zeroC_sat (hS : IsOctadDesign S) {O : Finset (Fin 24)} (hO : IsOctad O) :
    pbSat (assign S) (zeroC (toMask O)) := by
  classical
  rw [zeroC, pbSat_cEq hS]
  obtain ⟨h0, -, -, h8⟩ := counts hS hO
  simp only at h0 h8
  have hsum : ∑ k, (ind (toMask (S k) &&& toMask O == 0) + 3 * ind (toMask (S k) == toMask O)) =
      ((univ.filter fun k => (O ∩ S k).card = 0).card : ℤ) +
        3 * ((univ.filter fun k => (O ∩ S k).card = 8).card : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 : ∀ k, ind (toMask (S k) &&& toMask O == 0) = ind (decide ((O ∩ S k).card = 0)) := fun k => by
      rw [land_toMask, beq_zero_toMask]
      simp [Finset.card_eq_zero, Finset.inter_comm]
    have e2 : ∀ k, ind (toMask (S k) == toMask O) = ind (decide ((O ∩ S k).card = 8)) := fun k => by
      rw [beq_toMask]
      congr 1
      rcases inter_card_octads hO (hS.octad k) with h | h | h | h
      · simp only [h]; simp; intro h'; rw [h', Finset.inter_self, hO.2] at h; omega
      · simp only [h]; simp; intro h'; rw [h', Finset.inter_self, hO.2] at h; omega
      · simp only [h]; simp; intro h'; rw [h', Finset.inter_self, hO.2] at h; omega
      · rw [h, Finset.inter_self, (hS.octad k).2]; simp
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun k _ => e2 k, sum_ind_eq_card,
      sum_ind_eq_card]
    simp only [decide_eq_true_eq]
  rw [hsum]
  omega

theorem fourC_sat (hS : IsOctadDesign S) {O : Finset (Fin 24)} (hO : IsOctad O) :
    pbSat (assign S) (fourC (toMask O)) := by
  classical
  rw [fourC, pbSat_cEq hS]
  obtain ⟨-, -, h4, h8⟩ := counts hS hO
  simp only at h4 h8
  have hsum : ∑ k, (ind (pop24 (toMask (S k) &&& toMask O) == 4) + 6 * ind (toMask (S k) == toMask O)) =
      ((univ.filter fun k => (O ∩ S k).card = 4).card : ℤ) +
        6 * ((univ.filter fun k => (O ∩ S k).card = 8).card : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 : ∀ k, ind (pop24 (toMask (S k) &&& toMask O) == 4) = ind (decide ((O ∩ S k).card = 4)) := fun k => by
      rw [land_toMask, pop24_toMask, Finset.inter_comm]
      rfl
    have e2 : ∀ k, ind (toMask (S k) == toMask O) = ind (decide ((O ∩ S k).card = 8)) := fun k => by
      rw [beq_toMask]
      congr 1
      rcases inter_card_octads hO (hS.octad k) with h | h | h | h
      · simp only [h]; simp; intro h'; rw [h', Finset.inter_self, hO.2] at h; omega
      · simp only [h]; simp; intro h'; rw [h', Finset.inter_self, hO.2] at h; omega
      · simp only [h]; simp; intro h'; rw [h', Finset.inter_self, hO.2] at h; omega
      · rw [h, Finset.inter_self, (hS.octad k).2]; simp
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun k _ => e2 k, sum_ind_eq_card,
      sum_ind_eq_card]
    simp only [decide_eq_true_eq]
  rw [hsum]
  omega

end KovalSRG69.Octads
