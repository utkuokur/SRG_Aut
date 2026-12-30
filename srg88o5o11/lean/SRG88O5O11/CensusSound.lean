import SRG88O5O11.FirstRow

/-!
# Soundness of the census of orbit matrices

`SRG88Check.censusOK` enumerates, row by row, the matrices with the equations of an orbit matrix
and the two ordering rules.  Here: a function `f : ℕ → ℕ → ℕ` with these properties
(`OrbitMatrix f`) and trace 30 is, after a permutation of `0..7`, the orbit matrix of
`spec1` or of `spec3` (`census_sound`).
-/

namespace SRG88O5O11

open SRG88Check

/-! ### Lists -/

theorem sumL_append (l m : List ℕ) : sumL (l ++ m) = sumL l + sumL m := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => simp [sumL, ih, Nat.add_assoc]

theorem dot_append (l1 l2 m2 : List ℕ) :
    ∀ m1 : List ℕ, l1.length = m1.length →
      SRG88Check.dot (l1 ++ l2) (m1 ++ m2) = SRG88Check.dot l1 m1 + SRG88Check.dot l2 m2 := by
  induction l1 with
  | nil =>
    intro m1 h
    cases m1 with
    | nil => simp [SRG88Check.dot]
    | cons b m => simp at h
  | cons a l ih =>
    intro m1 h
    cases m1 with
    | nil => simp at h
    | cons b m =>
      simp only [List.cons_append, SRG88Check.dot]
      rw [ih m (by simpa using h)]
      omega

theorem mem_vecs : ∀ (l : List ℕ) (s s2 : ℕ), (∀ x ∈ l, x ≤ 11) → sumL l = s →
    SRG88Check.dot l l = s2 → l ∈ vecs l.length s s2 := by
  intro l
  induction l with
  | nil =>
    intro s s2 _ hs hs2
    simp only [sumL] at hs
    simp only [SRG88Check.dot] at hs2
    simp [vecs, ← hs, ← hs2]
  | cons x l ih =>
    intro s s2 hb hs hs2
    simp only [sumL] at hs
    simp only [SRG88Check.dot] at hs2
    have hx : x ≤ 11 := hb x List.mem_cons_self
    have h1 : x ≤ s := by omega
    have h2 : x * x ≤ s2 := by omega
    simp only [List.length_cons, vecs, List.mem_flatMap, List.mem_range]
    refine ⟨x, by omega, ?_⟩
    simp only [h1, h2, decide_true, Bool.and_self, ite_true, List.mem_map]
    exact ⟨l, ih (s - x) (s2 - x * x) (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by omega)
      (by omega), rfl⟩

theorem prevOK_range' (r : List ℕ) (g : ℕ → List ℕ) :
    ∀ (m j0 : ℕ), (∀ j, j0 ≤ j → j < j0 + m → SRG88Check.dot r (g j) + 3 * r.getD j 0 = 99) →
      prevOK r ((List.range' j0 m).map g) j0 = true := by
  intro m
  induction m with
  | zero =>
    intro j0 _
    simp [prevOK]
  | succ m ih =>
    intro j0 h
    rw [List.range'_succ, List.map_cons, prevOK, Bool.and_eq_true]
    refine ⟨?_, ih (j0 + 1) fun j hj1 hj2 => h j (by omega) (by omega)⟩
    rw [beq_iff_eq]
    exact h j0 (le_refl _) (by omega)

theorem nodupB_iff : ∀ l : List ℕ, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil =>
    intro _
    exact List.nodup_nil
  | cons a l ih =>
    intro h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, ih h.2⟩

theorem range8_split {i : ℕ} (hi : i < 8) :
    List.range 8 = List.range i ++ i :: List.range' (i + 1) (7 - i) := by
  interval_cases i <;> decide

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

/-! ### The rows of a matrix -/

section Census

variable (f : ℕ → ℕ → ℕ)

/-- Row `a` of the matrix `f`. -/
def rowL (a : ℕ) : List ℕ := (List.range 8).map (f a)

/-- The first `i` rows. -/
def rowsUpTo (i : ℕ) : List (List ℕ) := (List.range i).map (rowL f)

/-- The equations of an orbit matrix and the two ordering rules. -/
structure OrbitMatrix (f : ℕ → ℕ → ℕ) : Prop where
  symm : ∀ a b, a < 8 → b < 8 → f a b = f b a
  le : ∀ a b, a < 8 → b < 8 → f a b ≤ 11
  diag : ∀ a, a < 8 → f a a ∈ [0, 2, 4, 6, 8, 10]
  sum : ∀ a, a < 8 → sumL (rowL f a) = 27
  inner : ∀ a b, a < 8 → b < 8 →
    SRG88Check.dot (rowL f a) (rowL f b) + 3 * f a b = 99 + if a = b then 18 else 0
  first : ∀ t, 1 ≤ t → t < 8 → f t t ≤ f 0 0
  key : ∀ t, 2 ≤ t → t < 8 → 16 * f 0 (t - 1) + f (t - 1) (t - 1) ≤ 16 * f 0 t + f t t

theorem rowL_getD {a b : ℕ} (hb : b < 8) : (rowL f a).getD b 0 = f a b := by
  simp [rowL, hb]

theorem rowsUpTo_getD {i a : ℕ} (ha : a < i) : (rowsUpTo f i).getD a [] = rowL f a := by
  simp [rowsUpTo, ha]

theorem entry_rowsUpTo {i a b : ℕ} (ha : a < i) (hb : b < 8) :
    entry (rowsUpTo f i) a b = f a b := by
  unfold entry
  rw [rowsUpTo_getD f ha, rowL_getD f hb]

theorem rowL_split {i : ℕ} (hi : i < 8) :
    rowL f i = (List.range i).map (f i) ++ f i i :: (List.range' (i + 1) (7 - i)).map (f i) := by
  unfold rowL
  rw [range8_split hi, List.map_append, List.map_cons]

variable {f}

theorem rowL_mem_rowCands (hf : OrbitMatrix f) {i : ℕ} (hi : i < 8) :
    rowL f i ∈ rowCands (rowsUpTo f i) := by
  have hlen : (rowsUpTo f i).length = i := by simp [rowsUpTo]
  have hpre : (rowsUpTo f i).map (fun r => r.getD i 0) = (List.range i).map (f i) := by
    unfold rowsUpTo
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have ha' : a < i := List.mem_range.1 ha
    simp only [Function.comp]
    rw [rowL_getD f hi, hf.symm a i (by omega) hi]
  have hrow := rowL_split f hi
  have hsum := hf.sum i hi
  have hdot := hf.inner i i hi hi
  rw [hrow, sumL_append] at hsum
  rw [ite_eq_left rfl, hrow, dot_append _ _ _ _ rfl] at hdot
  simp only [sumL, SRG88Check.dot] at hsum hdot
  have hT : (List.range' (i + 1) (7 - i)).map (f i) ∈
      vecs (7 - i) (27 - sumL ((List.range i).map (f i)) - f i i)
        (117 - SRG88Check.dot ((List.range i).map (f i)) ((List.range i).map (f i)) -
          f i i * f i i - 3 * f i i) := by
    have hl : ((List.range' (i + 1) (7 - i)).map (f i)).length = 7 - i := by simp
    have h := mem_vecs ((List.range' (i + 1) (7 - i)).map (f i)) _ _ (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have hb' := List.mem_range'_1.1 hb
      exact hf.le i b hi (by omega)) rfl rfl
    rw [hl] at h
    have e1 : sumL ((List.range' (i + 1) (7 - i)).map (f i)) =
        27 - sumL ((List.range i).map (f i)) - f i i := by omega
    have e2 : SRG88Check.dot ((List.range' (i + 1) (7 - i)).map (f i))
        ((List.range' (i + 1) (7 - i)).map (f i)) =
        117 - SRG88Check.dot ((List.range i).map (f i)) ((List.range i).map (f i)) -
          f i i * f i i - 3 * f i i := by omega
    rw [e1, e2] at h
    exact h
  have hord : orderOK (rowsUpTo f i) i (f i i) = true := by
    unfold orderOK
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · simp [h0]
    · have h1 := hf.first i hpos hi
      rw [entry_rowsUpTo f hpos (by norm_num)]
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · have : i = 1 := by omega
        simp [this]
        subst this
        exact h1
      · have hk := hf.key i h2 hi
        rw [entry_rowsUpTo f hpos (by omega), entry_rowsUpTo f (by omega : i - 1 < i) (by omega),
          entry_rowsUpTo f hpos hi]
        simp [h1, hk]
  have hprev : prevOK (rowL f i) (rowsUpTo f i) 0 = true := by
    unfold rowsUpTo
    rw [List.range_eq_range']
    refine prevOK_range' _ _ i 0 fun j _ hj => ?_
    have hj' : j < i := by omega
    have h := hf.inner i j hi (by omega)
    rw [ite_eq_right (by omega)] at h
    rw [rowL_getD f (by omega)]
    exact h
  have hsort : (i != 0 || sortedL (rowL f i).tail) = true := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have k2 := hf.key 2 (by norm_num) (by norm_num)
      have k3 := hf.key 3 (by norm_num) (by norm_num)
      have k4 := hf.key 4 (by norm_num) (by norm_num)
      have k5 := hf.key 5 (by norm_num) (by norm_num)
      have k6 := hf.key 6 (by norm_num) (by norm_num)
      have k7 := hf.key 7 (by norm_num) (by norm_num)
      have d : ∀ a, a < 8 → f a a ≤ 10 := by
        intro a ha
        have := hf.diag a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
        omega
      have d2 := d 2 (by norm_num)
      have d3 := d 3 (by norm_num)
      have d4 := d 4 (by norm_num)
      have d5 := d 5 (by norm_num)
      have d6 := d 6 (by norm_num)
      have d7 := d 7 (by norm_num)
      simp only [Nat.reduceSub] at k2 k3 k4 k5 k6 k7
      simp only [rowL, range8, List.map, List.tail, sortedL, bne_self_eq_false, Bool.false_or,
        Bool.and_eq_true, decide_eq_true_eq, and_true]
      omega
    · have : (i != 0) = true := by simp; omega
      rw [this, Bool.true_or]
  simp only [rowCands, hlen, hpre, List.mem_flatMap]
  refine ⟨f i i, hf.diag i hi, ?_⟩
  have hg1 : sumL ((List.range i).map (f i)) + f i i ≤ 27 := by omega
  have hg2 : SRG88Check.dot ((List.range i).map (f i)) ((List.range i).map (f i)) + f i i * f i i +
      3 * f i i ≤ 117 := by omega
  simp only [hg1, hg2, hord, decide_true, Bool.and_self, ite_true, List.mem_filter, List.mem_map]
  refine ⟨⟨_, hT, hrow.symm⟩, ?_⟩
  rw [hprev, hsort]
  rfl

theorem census_leaf (hf : OrbitMatrix f) :
    ∀ n i, i + n = 8 → censusAux n (rowsUpTo f i) = true → leafOK (rowsUpTo f 8) = true := by
  intro n
  induction n with
  | zero =>
    intro i hi h
    have h8 : i = 8 := by omega
    subst h8
    simpa [censusAux] using h
  | succ n ih =>
    intro i hi h
    rw [censusAux, List.all_eq_true] at h
    have h1 := h _ (rowL_mem_rowCands hf (by omega : i < 8))
    have hsucc : rowsUpTo f i ++ [rowL f i] = rowsUpTo f (i + 1) := by
      simp [rowsUpTo, List.range_succ]
    rw [hsucc] at h1
    exact ih (i + 1) (by omega) h1

theorem entry_Q1 : ∀ a, a < 8 → ∀ b, b < 8 → entry Q1 a b = spec1.q a b := by decide

theorem entry_Q3 : ∀ a, a < 8 → ∀ b, b < 8 → entry Q3 a b = spec3.q a b := by decide

/-- A list that passes `verifyPerm` is a permutation of the orbits. -/
theorem perm_of_verify {T : List (List ℕ)} {π : List ℕ}
    (h : verifyPerm (rowsUpTo f 8) T π = true) :
    ∃ p : Equiv.Perm (Fin 8), ∀ a b : Fin 8, f (p a) (p b) = entry T a b := by
  simp only [verifyPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hlt⟩, hnd⟩, hent⟩ := h
  have hnd' := nodupB_iff π hnd
  have hget : ∀ a : Fin 8, π.getD a 0 = π[a.val]'(by rw [hlen]; exact a.isLt) := by
    intro a
    simp [List.getD_eq_getElem?_getD, hlen]
  have hbound : ∀ a : Fin 8, π.getD a 0 < 8 := by
    intro a
    rw [hget]
    exact hlt _ (List.getElem_mem _)
  let g : Fin 8 → Fin 8 := fun a => ⟨π.getD a 0, hbound a⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have h1 : π.getD a 0 = π.getD b 0 := congrArg Fin.val hab
    rw [hget, hget] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').1 h1)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), fun a b => ?_⟩
  have h2 := hent a a.isLt b b.isLt
  rw [entry_rowsUpTo f (hbound a) (hbound b)] at h2
  exact h2

/-- **Soundness of the census.** -/
theorem census_sound (hc : censusOK = true) (hf : OrbitMatrix f)
    (htr : f 0 0 + f 1 1 + f 2 2 + f 3 3 + f 4 4 + f 5 5 + f 6 6 + f 7 7 = 30) :
    ∃ p : Equiv.Perm (Fin 8), (∀ a b : Fin 8, f (p a) (p b) = spec1.q a b) ∨
      ∀ a b : Fin 8, f (p a) (p b) = spec3.q a b := by
  have hleaf := census_leaf hf 8 0 (by norm_num) hc
  have htrace : trace8 (rowsUpTo f 8) = 30 := by
    simp only [trace8, range8, List.map, sumL]
    rw [entry_rowsUpTo f (by norm_num) (by norm_num), entry_rowsUpTo f (by norm_num) (by norm_num),
      entry_rowsUpTo f (by norm_num) (by norm_num), entry_rowsUpTo f (by norm_num) (by norm_num),
      entry_rowsUpTo f (by norm_num) (by norm_num), entry_rowsUpTo f (by norm_num) (by norm_num),
      entry_rowsUpTo f (by norm_num) (by norm_num), entry_rowsUpTo f (by norm_num) (by norm_num)]
    omega
  simp only [leafOK, htrace, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, isPermOf,
    List.any_eq_true] at hleaf
  rcases hleaf with ⟨π, -, hπ⟩ | ⟨π, -, hπ⟩
  · obtain ⟨p, hp⟩ := perm_of_verify hπ
    exact ⟨p, Or.inl fun a b => (hp a b).trans (entry_Q1 a a.isLt b b.isLt)⟩
  · obtain ⟨p, hp⟩ := perm_of_verify hπ
    exact ⟨p, Or.inr fun a b => (hp a b).trans (entry_Q3 a a.isLt b b.isLt)⟩

end Census

end SRG88O5O11
