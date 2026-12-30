import SRG88O5O11.CensusSound
import SRG88K.CensusK

/-!
# The census for the kernel is the census

`SRG88K.vecsK` returns the same lists as `SRG88Check.vecs` (`vecsK_eq`): its early exits are
necessary conditions for a list of `n` numbers at most 11 with sum `s` and sum of squares `s2`
(`list_facts`).  Hence `censusAuxK = censusAux`, and `SRG88Check.censusOK` follows from the check
of `censusAuxK 8 []`, which the kernel can evaluate in pieces.
-/

namespace SRG88O5O11

open SRG88Check SRG88K

/-- The lists of `vecs` have the stated length, entries, sum and sum of squares. -/
theorem vecs_spec : ∀ (n s s2 : ℕ) (l : List ℕ), l ∈ vecs n s s2 →
    l.length = n ∧ (∀ x ∈ l, x ≤ 11) ∧ sumL l = s ∧ SRG88Check.dot l l = s2 := by
  intro n
  induction n with
  | zero =>
    intro s s2 l hl
    simp only [vecs] at hl
    split_ifs at hl with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.mem_singleton] at hl
      subst hl
      simp [sumL, SRG88Check.dot, h.1, h.2]
    · simp at hl
  | succ n ih =>
    intro s s2 l hl
    simp only [vecs, List.mem_flatMap, List.mem_range] at hl
    obtain ⟨x, hx, hl⟩ := hl
    split_ifs at hl with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.mem_map] at hl
      obtain ⟨t, ht, rfl⟩ := hl
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ t ht
      refine ⟨by simp [h1], ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · exact h2 y hy
      · simp only [sumL, h3]
        omega
      · simp only [SRG88Check.dot, h4]
        omega
    · simp at hl

/-- Necessary conditions on the sum and the sum of squares of a list of numbers at most 11. -/
theorem list_facts : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 11) →
    sumL l * sumL l ≤ l.length * SRG88Check.dot l l ∧ SRG88Check.dot l l ≤ sumL l * sumL l ∧
      (sumL l + SRG88Check.dot l l) % 2 = 0 ∧ SRG88Check.dot l l ≤ 11 * sumL l := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [sumL, SRG88Check.dot]
  | cons x t ih =>
    intro h
    have hx : x ≤ 11 := h x List.mem_cons_self
    obtain ⟨ha, hb, hc, hd⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [sumL, SRG88Check.dot, List.length_cons]
    generalize sumL t = S at *
    generalize SRG88Check.dot t t = T at *
    generalize t.length = m at *
    have key : 2 * x * S ≤ m * (x * x) + T := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hS : S = 0 := by nlinarith
        subst hS
        omega
      · have h2 : m * (2 * x * S) ≤ m * (m * (x * x) + T) := by
          have hz : (0 : ℤ) ≤ ((m : ℤ) * x - S) ^ 2 := sq_nonneg _
          have ha' : (S : ℤ) * S ≤ m * T := by exact_mod_cast ha
          have : (m : ℤ) * (2 * x * S) ≤ m * (m * (x * x) + T) := by nlinarith
          exact_mod_cast this
        exact Nat.le_of_mul_le_mul_left h2 hm
    have hev : (x + x * x) % 2 = 0 := by
      have h1 : x + x * x = x * (x + 1) := by ring
      rw [h1]
      exact Nat.even_iff.1 (Nat.even_mul_succ_self x)
    refine ⟨by nlinarith, by nlinarith, by omega, by nlinarith⟩

theorem vecs_eq_nil {n s s2 : ℕ}
    (h : ¬(s * s ≤ n * s2 ∧ s2 ≤ s * s ∧ (s + s2) % 2 = 0 ∧ s2 ≤ 11 * s)) : vecs n s s2 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  obtain ⟨h1, h2, h3, h4⟩ := vecs_spec n s s2 l hl
  have hf := list_facts l h2
  rw [h1, h3, h4] at hf
  exact h hf

theorem vecsGo_eq (rec : ℕ → ℕ → List (List ℕ)) (s s2 : ℕ) : ∀ fuel x : ℕ,
    vecsGo rec s s2 fuel x = (List.range' x fuel).flatMap fun y =>
      if y ≤ s && y * y ≤ s2 then (rec (s - y) (s2 - y * y)).map (y :: ·) else [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro x
    rfl
  | succ fuel ih =>
    intro x
    have hcons : List.range' x (fuel + 1) = x :: List.range' (x + 1) fuel := rfl
    rw [hcons, List.flatMap_cons]
    show (bif Nat.ble x s && Nat.ble (x * x) s2 then
      (rec (s - x) (s2 - x * x)).map (x :: ·) ++ vecsGo rec s s2 fuel (x + 1) else []) = _
    by_cases hc : x ≤ s ∧ x * x ≤ s2
    · have hb : (Nat.ble x s && Nat.ble (x * x) s2) = true := by
        simp [Nat.ble_eq, hc.1, hc.2]
      have hd : (decide (x ≤ s) && decide (x * x ≤ s2)) = true := by simp [hc.1, hc.2]
      rw [hb, Bool.cond_true, ih, ite_eq_left hd]
    · have hb : (Nat.ble x s && Nat.ble (x * x) s2) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, Nat.ble_eq] at h
        exact hc h
      have hd : ¬((decide (x ≤ s) && decide (x * x ≤ s2)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hc
      rw [hb, Bool.cond_false, ite_eq_right hd, List.nil_append, eq_comm, List.flatMap_eq_nil_iff]
      intro y hy
      have hxy : x + 1 ≤ y := (List.mem_range'_1.1 hy).1
      have hy' : ¬((decide (y ≤ s) && decide (y * y ≤ s2)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro hyc
        have hmul : x * x ≤ y * y := Nat.mul_self_le_mul_self (by omega)
        exact hc ⟨by omega, by omega⟩
      rw [ite_eq_right hy']

/-- **The pruned generator returns the same lists.** -/
theorem vecsK_eq : ∀ n s s2 : ℕ, vecsK n s s2 = vecs n s s2 := by
  intro n
  induction n with
  | zero =>
    intro s s2
    rfl
  | succ n ih =>
    intro s s2
    have hfun : vecsK n = vecs n := funext fun s => funext fun s2 => ih s s2
    show (bif Nat.ble (s * s) ((n + 1) * s2) && (Nat.ble s2 (s * s) &&
      (Nat.beq ((s + s2) % 2) 0 && Nat.ble s2 (11 * s))) then vecsGo (vecsK n) s s2 12 0 else []) = _
    by_cases hc : s * s ≤ (n + 1) * s2 ∧ s2 ≤ s * s ∧ (s + s2) % 2 = 0 ∧ s2 ≤ 11 * s
    · have hb : (Nat.ble (s * s) ((n + 1) * s2) && (Nat.ble s2 (s * s) &&
          (Nat.beq ((s + s2) % 2) 0 && Nat.ble s2 (11 * s)))) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]
        exact ⟨hc.1, hc.2.1, by rw [hc.2.2.1]; rfl, hc.2.2.2⟩
      rw [hb, Bool.cond_true, hfun, vecsGo_eq]
      simp only [vecs, List.range_eq_range']
    · have hb : (Nat.ble (s * s) ((n + 1) * s2) && (Nat.ble s2 (s * s) &&
          (Nat.beq ((s + s2) % 2) 0 && Nat.ble s2 (11 * s)))) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, Nat.ble_eq] at h
        exact hc ⟨h.1, h.2.1, Nat.eq_of_beq_eq_true h.2.2.1, h.2.2.2⟩
      rw [hb, Bool.cond_false, vecs_eq_nil hc]

theorem rowCandsK_eq (rows : List (List ℕ)) : rowCandsK rows = rowCands rows := by
  unfold rowCandsK rowCands
  simp only [vecsK_eq]

theorem censusAuxK_eq : ∀ (n : ℕ) (rows : List (List ℕ)), censusAuxK n rows = censusAux n rows := by
  intro n
  induction n with
  | zero =>
    intro rows
    rfl
  | succ n ih =>
    intro rows
    simp only [censusAuxK, censusAux, rowCandsK_eq, ih]

/-- **The census, from its kernel version.** -/
theorem censusOK_of_censusAuxK (h : censusAuxK 8 [] = true) : censusOK = true := by
  rw [censusOK, ← censusAuxK_eq]
  exact h

end SRG88O5O11
