import SRG88O5O11.ConfSearchMoves
import SRG88O5O11.ConfSearchPB

/-!
# The configuration search: soundness of the instances

`sound`: for a class satisfying `ClsOK`, precomputed data satisfying `PreOK` and a configuration `v`
(`IsConf`), there are `m ∈ R0` and `m1 ∈ R1 m` such that the instance `inst C Q P m m1` is
satisfiable.  So the unsatisfiability of all instances excludes configurations.

The normalisation: `v₀` is moved to the key-minimum `m` of its orbit under the words of checked
generators (no witness can exclude `m`); the blocks `D_{0t}` are rotated into normal form;
`v_{t1}` is moved to the key-minimum `m1` of its orbit under the words fixing `m` (and rotations
of `v_{t1}` if its orbit is merged); the merged orbits are rotated to their least rotation.
-/

namespace SRG88O5O11.ConfSearch

open SRG88K

/-- What the precomputed data must satisfy. -/
structure PreOK (C : Cls) (P : Pre) : Prop where
  tl : ∀ q x, V24 x → selfPat C x ∈ allowedSelf q → x ∈ P.tl q
  aut : ∀ k, P.aut.getD k false = true → autB C ((gensAll C).getD k []) = true

theorem selfPat_norm (C : Cls) (hC : ClsOK C) (x : List ℤ) (hx : V24 x) (q : ℕ)
    (h : selfPat C x ∈ allowedSelf q) : bil C.G x x ≤ 8 := by
  have e : (selfPat C x).headD 0 = bil C.G x x := by
    rw [selfPat, pat5_eq C hC x x hx hx]
    rfl
  unfold allowedSelf at h
  split_ifs at h with h0 h2
  · rw [List.mem_singleton] at h
    rw [h] at e
    simp at e
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rw [h] at e <;> simp at e <;> omega
  · simp at h

variable (C : Cls) (hC : ClsOK C) (P : Pre) (hP : PreOK C P)

include hC hP

/-- The letters of a checked word are automorphisms. -/
theorem isAut_letter (w : List ℕ) (hw : autW P w = true) (k : ℕ) (hk : k ∈ w) :
    IsAut C ((gensAll C).getD k []) :=
  isAut_of_autB C hC _ (hP.aut k ((List.all_eq_true.mp hw) k hk))

theorem applyW_V24 (w : List ℕ) (hw : autW P w = true) : ∀ x, V24 x → V24 (applyW C x w) := by
  induction w using List.reverseRecOn with
  | nil => intro x hx; exact hx
  | append_singleton w k ih =>
    intro x hx
    have hw' : autW P w = true := by
      simp only [autW, List.all_append, Bool.and_eq_true] at hw ⊢; exact hw.1
    rw [applyW, List.foldl_append]
    exact vm_V24 _ _ (isAut_letter C hC P hP _ hw k (by simp)).wf

omit hC hP in
theorem applyW_append (x : List ℤ) (w w' : List ℕ) :
    applyW C x (w ++ w') = applyW C (applyW C x w) w' := by
  simp only [applyW, List.foldl_append]

omit hC hP in
theorem autW_append (w w' : List ℕ) : autW P (w ++ w') = (autW P w && autW P w') := by
  simp [autW, List.all_append]

theorem pat5_applyW (w : List ℕ) (hw : autW P w = true) :
    ∀ x y, V24 x → V24 y → pat5 C (applyW C x w) (applyW C y w) = pat5 C x y := by
  induction w using List.reverseRecOn with
  | nil => intro x y _ _; rfl
  | append_singleton w k ih =>
    intro x y hx hy
    have hw' : autW P w = true := by
      rw [autW_append P] at hw; simp only [Bool.and_eq_true] at hw; exact hw.1
    have hk := isAut_letter C hC P hP _ hw k (by simp)
    rw [applyW_append, applyW_append]
    change pat5 C (vm (applyW C x w) _) (vm (applyW C y w) _) = _
    rw [pat5_aut C hC _ hk _ _ (applyW_V24 C hC P hP w hw' x hx) (applyW_V24 C hC P hP w hw' y hy),
      ih hw' x y hx hy]

theorem zpow_applyW (w : List ℕ) (hw : autW P w = true) :
    ∀ y, V24 y → ∀ d, zpow C (applyW C y w) d = applyW C (zpow C y d) w := by
  induction w using List.reverseRecOn with
  | nil => intro y _ d; rfl
  | append_singleton w k ih =>
    intro y hy d
    have hw' : autW P w = true := by
      rw [autW_append P] at hw; simp only [Bool.and_eq_true] at hw; exact hw.1
    have hk := isAut_letter C hC P hP _ hw k (by simp)
    rw [applyW_append, applyW_append]
    change zpow C (vm (applyW C y w) _) d = vm (applyW C (zpow C y d) w) _
    rw [zpow_vm C hC _ hk _ (applyW_V24 C hC P hP w hw' y hy), ih hw' y hy]

theorem selfPat_applyW (w : List ℕ) (hw : autW P w = true) (x : List ℤ) (hx : V24 x) :
    selfPat C (applyW C x w) = selfPat C x := by
  rw [selfPat, selfPat, pat5_applyW C hC P hP w hw x x hx hx]

/-- **Words keep configurations.** -/
theorem conf_applyW (Q : Fin 17 → Fin 17 → ℕ) (v : Fin 17 → List ℤ) (hv : IsConf C Q v)
    (w : List ℕ) (hw : autW P w = true) : IsConf C Q (fun t => applyW C (v t) w) := by
  refine ⟨fun t => ⟨applyW_V24 C hC P hP w hw _ (hv.1 t).1, ?_⟩, fun s t hst => ?_⟩
  · rw [selfPat_applyW C hC P hP w hw _ (hv.1 t).1]
    exact (hv.1 t).2
  · rw [pat5_applyW C hC P hP w hw _ _ (hv.1 s).1 (hv.1 t).1]
    exact hv.2 s t hst

omit hC hP in
theorem exists_min_key (l : List (List ℤ)) (h : l ≠ []) : ∃ m ∈ l, ∀ c ∈ l, key m ≤ key c := by
  classical
  have hne : l.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨m, hm, hmin⟩ := l.toFinset.exists_min_image key hne
  exact ⟨m, List.mem_toFinset.mp hm, fun c hc => hmin c (List.mem_toFinset.mpr hc)⟩

omit hC hP in
theorem rot_zero_len (L : List ℤ) (h : L.length = 5) : rot L 0 = L := by
  apply List.ext_getElem (by simp [rot, h])
  intro i h1 h2
  simp only [rot, List.getElem_map, List.getElem_range, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by simp [rot] at h1; omega), getD_lt _ _ _ (by omega)]

omit hC hP in
theorem pat5_length (x y : List ℤ) : (pat5 C x y).length = 5 := by
  simp [pat5, patWith, xAof]

omit hC hP in
theorem mem_others (Q : Fin 17 → Fin 17 → ℕ) (t : Fin 17) : t ∈ others Q ↔ t ≠ r0 Q := by
  simp [others]

omit hC hP in
theorem find_self (l : List (Fin 17)) (t : Fin 17) (h : t ∈ l) : l.find? (· == t) = some t := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hat : a = t
    · subst hat; simp
    · rw [List.find?_cons_of_neg (by simpa using hat)]
      exact ih (by simpa [Ne.symm hat] using h)

omit hC hP in
theorem candOf_cTof (Q : Fin 17 → Fin 17 → ℕ) (m : List ℤ) (t : Fin 17) (ht : t ∈ others Q) :
    candOf (cTof C Q P m) t = candT C Q P (xAof C m) t := by
  unfold candOf cTof
  rw [List.find?_map]
  have : (others Q).find? ((fun p : Fin 17 × List (List ℤ) => p.1 == t) ∘
      fun s => (s, candT C Q P (xAof C m) s)) = some t := by
    simpa [Function.comp_def] using find_self (others Q) t ht
  rw [this]
  rfl

omit hC hP in
theorem foldl_argmin_mem (l : List (Fin 17 × List (List ℤ))) :
    ∀ init, l.foldl (fun a p => if p.2.length < a.2.length then p else a) init ∈ init :: l := by
  induction l with
  | nil => intro init; simp
  | cons p l ih =>
    intro init
    rw [List.foldl_cons]
    by_cases hp : p.2.length < init.2.length
    · rw [ite_eq_left hp]
      rcases List.mem_cons.mp (ih p) with h | h
      · rw [h]; simp
      · simp [h]
    · rw [ite_eq_right hp]
      rcases List.mem_cons.mp (ih init) with h | h
      · rw [h]; simp
      · simp [h]

omit hC hP in
theorem t1Of_mem (Q : Fin 17 → Fin 17 → ℕ) (m : List ℤ) : t1Of (cTof C Q P m) ∈ others Q := by
  have hne : cTof C Q P m ≠ [] := by
    simp only [cTof, ne_eq, List.map_eq_nil_iff]
    intro h
    have : (⟨if r0 Q = 0 then 1 else 0, by split_ifs <;> omega⟩ : Fin 17) ∈ others Q := by
      rw [mem_others]; intro e; split_ifs at e with h0 <;> rw [← e] at h0 <;> simp at h0
    rw [h] at this; simp at this
  have h1 := foldl_argmin_mem (cTof C Q P m) ((cTof C Q P m).headD (0, []))
  have h2 : (cTof C Q P m).headD (0, []) ∈ cTof C Q P m := by
    cases hc : cTof C Q P m with
    | nil => exact absurd hc hne
    | cons a l => simp
  have h3 : t1Of (cTof C Q P m) ∈ (cTof C Q P m).map Prod.fst := by
    unfold t1Of
    rw [List.mem_map]
    rcases List.mem_cons.mp h1 with h | h
    · exact ⟨_, by rw [h]; exact h2, rfl⟩
    · exact ⟨_, h, rfl⟩
  simpa [cTof, List.map_map] using h3

omit hC hP in
theorem mem_freeLists (Q : Fin 17 → Fin 17 → ℕ) (m m1 : List ℤ) (p : Fin 17 × List (List ℤ))
    (hp : p ∈ freeLists C Q (cTof C Q P m) m1) :
    p.1 ∈ others Q ∧ p.1 ≠ t1Of (cTof C Q P m) ∧
      p.2 = (candT C Q P (xAof C m) p.1).filter fun c =>
        decide (patWith (xAof C m1) c ∈ allowed (Q (t1Of (cTof C Q P m)) p.1)) := by
  unfold freeLists at hp
  simp only [List.mem_map, List.mem_filter] at hp
  obtain ⟨q, ⟨hq, hqt⟩, rfl⟩ := hp
  unfold cTof at hq
  rw [List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact ⟨ht, by simpa using hqt, rfl⟩

omit hC hP in
theorem merged_zero (Q : Fin 17 → Fin 17 → ℕ) (t : Fin 17) (hm : merged Q t = true) (L : List ℤ)
    (hL : L ∈ allowed (Q (r0 Q) t)) : L = [0, 0, 0, 0, 0] ∧ allowedMin (Q (r0 Q) t) = [[0, 0, 0, 0, 0]] := by
  have h := allowed_zero
  simp only [merged, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with hm | hm <;> rw [hm] at hL ⊢ <;> simp_all

omit hP in
/-- The least rotation of a vector. -/
theorem exists_min_rot (x : List ℤ) (hx : V24 x) :
    ∃ r < 5, ∀ k < 5, key (zpow C x r) ≤ key (zpow C (zpow C x r) k) := by
  obtain ⟨y, hy, hmin⟩ := exists_min_key ((List.range 5).map fun k => zpow C x k) (by simp)
  rw [List.mem_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  refine ⟨r, List.mem_range.mp hr, fun k _ => ?_⟩
  rw [zpow_add C hC x hx, zpow_mod C hC x hx (r + k)]
  exact hmin _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), rfl⟩)

/-- **Soundness**: a configuration makes one of the instances satisfiable. -/
theorem sound (Q : Fin 17 → Fin 17 → ℕ) (v : Fin 17 → List ℤ) (hv : IsConf C Q v) :
    ∃ m ∈ R0 C Q P, ∃ m1 ∈ R1 C Q P m, ∃ x : List Bool, ∀ c ∈ inst C Q P m m1, c.holds x = true := by
  classical
  set t0 := r0 Q with ht0
  -- step 1: `v₀` to the key-minimum `m` of its orbit
  set L0 := P.tl (Q t0 t0)
  set S := L0.filter fun c => decide (∃ w, autW P w = true ∧ applyW C (v t0) w = c) with hS
  have hv0 : v t0 ∈ S := List.mem_filter.mpr ⟨hP.tl _ _ (hv.1 t0).1 (hv.1 t0).2,
    decide_eq_true ⟨[], rfl, rfl⟩⟩
  obtain ⟨m, hmS, hmmin⟩ := exists_min_key S (List.ne_nil_of_mem hv0)
  obtain ⟨hmL0, hmw⟩ := List.mem_filter.mp hmS
  obtain ⟨w0, hw0, hw0m⟩ := of_decide_eq_true hmw
  set v1 := fun t => applyW C (v t) w0 with hv1
  have hc1 : IsConf C Q v1 := conf_applyW C hC P hP Q v hv w0 hw0
  have hv1t0 : v1 t0 = m := hw0m
  have hmR0 : m ∈ R0 C Q P := by
    refine List.mem_filter.mpr ⟨hmL0, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and,
      not_lt]
    intro w _ hw
    have hS' : applyW C m w ∈ S := by
      refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨w0 ++ w, ?_, ?_⟩⟩
      · have hmV : V24 m := by rw [← hv1t0]; exact (hc1.1 t0).1
        exact hP.tl _ _ (applyW_V24 C hC P hP w hw m hmV)
          (by rw [selfPat_applyW C hC P hP w hw m hmV, ← hv1t0]; exact (hc1.1 t0).2)
      · rw [autW_append, hw0, hw]; rfl
      · rw [applyW_append, hw0m]
    exact hmmin _ hS'
  have hmV : V24 m := by rw [← hv1t0]; exact (hc1.1 t0).1
  -- step 2: rotations into normal form
  have hrot : ∀ t, ∃ r, (t = t0 → r = 0) ∧ (t ≠ t0 → zpow C (v1 t) r ∈ candT C Q P (xAof C m) t) := by
    intro t
    by_cases ht : t = t0
    · exact ⟨0, fun _ => rfl, fun h => absurd ht h⟩
    · have hVt := (hc1.1 t).1
      have hpat : pat5 C m (v1 t) ∈ allowed (Q t0 t) := by
        rw [← hv1t0]; exact hc1.2 t0 t (Ne.symm ht)
      have htl : ∀ r, zpow C (v1 t) r ∈ P.tl (Q t t) := fun r =>
        hP.tl _ _ (zpow_V24 C hC _ hVt r) (by rw [selfPat_rot C hC _ hVt]; exact (hc1.1 t).2)
      by_cases hmg : merged Q t = true
      · obtain ⟨r, -, hr⟩ := exists_min_rot C hC (v1 t) hVt
        obtain ⟨hz, hzm⟩ := merged_zero Q t hmg _ hpat
        refine ⟨r, fun h => absurd h ht, fun _ => List.mem_filter.mpr ⟨htl r, ?_⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
          List.all_eq_true, List.mem_range]
        refine ⟨?_, Or.inr fun k hk => hr k hk⟩
        change pat5 C m _ ∈ _
        rw [pat5_rot_right C hC _ _ hmV hVt, hz, rot_zero, hzm]
        simp
      · obtain ⟨r, -, hr⟩ := exists_rot_min _ (mem_allowed_lt _ _ hpat) _ hpat
        refine ⟨r, fun h => absurd h ht, fun _ => List.mem_filter.mpr ⟨htl r, ?_⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨?_, Or.inl (by simpa using hmg)⟩
        change pat5 C m _ ∈ _
        rw [pat5_rot_right C hC _ _ hmV hVt]
        exact hr
  choose rr hrr using hrot
  set v2 := fun t => zpow C (v1 t) (rr t) with hv2
  have hc2 : IsConf C Q v2 := conf_rot C hC Q v1 hc1 rr
  have hv2t0 : v2 t0 = m := by
    change zpow C (v1 t0) (rr t0) = m
    rw [(hrr t0).1 rfl, hv1t0]; rfl
  have hv2c : ∀ t, t ≠ t0 → v2 t ∈ candT C Q P (xAof C m) t := fun t ht => (hrr t).2 ht
  -- step 3: `v_{t1}` to the key-minimum `m1`
  set cT := cTof C Q P m with hcT
  set t1 := t1Of cT with ht1def
  have ht1 : t1 ∈ others Q := t1Of_mem C P Q m
  have ht10 : t1 ≠ t0 := (mem_others Q t1).mp ht1
  set L1 := P.tl (Q t1 t1)
  have hV2 : ∀ t, V24 (v2 t) := fun t => (hc2.1 t).1
  have hinL1 : ∀ w r, autW P w = true → zpow C (applyW C (v2 t1) w) r ∈ L1 := fun w r hw =>
    hP.tl _ _ (zpow_V24 C hC _ (applyW_V24 C hC P hP w hw _ (hV2 t1)) r)
      (by rw [selfPat_rot C hC _ (applyW_V24 C hC P hP w hw _ (hV2 t1)),
        selfPat_applyW C hC P hP w hw _ (hV2 t1)]; exact (hc2.1 t1).2)
  set S1 := L1.filter fun c => decide (∃ w r, autW P w = true ∧ (r = 0 ∨ merged Q t1 = true) ∧
    applyW C m w = m ∧ zpow C (applyW C (v2 t1) w) r = c) with hS1
  have hv2S1 : v2 t1 ∈ S1 := List.mem_filter.mpr ⟨hinL1 [] 0 rfl, decide_eq_true ⟨[], 0, rfl, Or.inl rfl, rfl, rfl⟩⟩
  obtain ⟨m1, hm1S, hm1min⟩ := exists_min_key S1 (List.ne_nil_of_mem hv2S1)
  obtain ⟨hm1L1, hm1w⟩ := List.mem_filter.mp hm1S
  obtain ⟨w1, r1, hw1, hr1, hw1m, hm1eq⟩ := of_decide_eq_true hm1w
  set v3 := fun t => zpow C (applyW C (v2 t) w1) (if t = t1 then r1 else 0) with hv3
  have hc3 : IsConf C Q v3 :=
    conf_rot C hC Q _ (conf_applyW C hC P hP Q v2 hc2 w1 hw1) fun t => if t = t1 then r1 else 0
  have hv3t0 : v3 t0 = m := by
    change zpow C (applyW C (v2 t0) w1) (if t0 = t1 then r1 else 0) = m
    rw [ite_eq_right (Ne.symm ht10), hv2t0, hw1m]; rfl
  have hv3t1 : v3 t1 = m1 := by
    change zpow C (applyW C (v2 t1) w1) (if t1 = t1 then r1 else 0) = m1
    rw [ite_eq_left rfl, hm1eq]
  -- the pattern of `m` with the moved vectors
  have hpatw : ∀ t, t ≠ t0 → pat5 C m (applyW C (v2 t) w1) ∈ allowedMin (Q t0 t) := by
    intro t ht
    have h := (List.mem_filter.mp (hv2c t ht)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have e : pat5 C m (applyW C (v2 t) w1) = pat5 C m (v2 t) := by
      conv_lhs => rw [← hw1m]
      exact pat5_applyW C hC P hP w1 hw1 _ _ hmV (hV2 t)
    rw [e]; exact h.1
  -- step 4: the merged orbits to their least rotation
  have hrot2 : ∀ t, ∃ r, ((t ≠ t0 ∧ t ≠ t1 ∧ merged Q t = true) → ∀ k < 5,
      key (zpow C (v3 t) r) ≤ key (zpow C (zpow C (v3 t) r) k)) ∧
      (¬(t ≠ t0 ∧ t ≠ t1 ∧ merged Q t = true) → r = 0) := by
    intro t
    by_cases hc : t ≠ t0 ∧ t ≠ t1 ∧ merged Q t = true
    · obtain ⟨r, -, hr⟩ := exists_min_rot C hC (v3 t) (hc3.1 t).1
      exact ⟨r, fun _ => hr, fun h => absurd hc h⟩
    · exact ⟨0, fun h => absurd h hc, fun _ => rfl⟩
  choose rr2 hrr2 using hrot2
  set v4 := fun t => zpow C (v3 t) (rr2 t) with hv4
  have hc4 : IsConf C Q v4 := conf_rot C hC Q v3 hc3 rr2
  have hv4t0 : v4 t0 = m := by
    change zpow C (v3 t0) (rr2 t0) = m
    rw [(hrr2 t0).2 (fun h => h.1 rfl), hv3t0]; rfl
  have hv4t1 : v4 t1 = m1 := by
    change zpow C (v3 t1) (rr2 t1) = m1
    rw [(hrr2 t1).2 (fun h => h.2.1 rfl), hv3t1]; rfl
  have hV4 : ∀ t, V24 (v4 t) := fun t => (hc4.1 t).1
  -- the free orbits: candidates
  have hfree : ∀ t, t ≠ t0 → t ≠ t1 → v4 t ∈ candT C Q P (xAof C m) t := by
    intro t ht0' ht1'
    have hVa : V24 (applyW C (v2 t) w1) := applyW_V24 C hC P hP w1 hw1 _ (hV2 t)
    have hv3t : v3 t = applyW C (v2 t) w1 := by
      change zpow C (applyW C (v2 t) w1) (if t = t1 then r1 else 0) = _
      rw [ite_eq_right ht1']; rfl
    refine List.mem_filter.mpr ⟨hP.tl _ _ (hV4 t) (hc4.1 t).2, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.mem_range]
    have hpat := hpatw t ht0'
    change pat5 C m (zpow C (v3 t) (rr2 t)) ∈ _ ∧ _
    rw [hv3t, pat5_rot_right C hC _ _ hmV hVa]
    by_cases hmg : merged Q t = true
    · have hL := allowedMin_sub _ (by
        have h := hmg; simp only [merged, Bool.or_eq_true, beq_iff_eq] at h; rw [← ht0] at h; omega) _ hpat
      obtain ⟨hz, hzm⟩ := merged_zero Q t hmg _ hL
      exact ⟨by rw [hz, rot_zero, hzm]; simp, Or.inr fun k hk => (hrr2 t).1 ⟨ht0', ht1', hmg⟩ k hk⟩
    · rw [(hrr2 t).2 (fun h => hmg h.2.2), rot_zero_len _ (pat5_length C _ _)]
      exact ⟨hpat, Or.inl (by simpa using hmg)⟩
  -- `m1 ∈ R1 m`
  have hm1R1 : m1 ∈ R1 C Q P m := by
    unfold R1 R1From
    rw [← hcT, ← ht1def, candOf_cTof C P Q m t1 ht1]
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm1L1, ?_⟩, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        List.all_eq_true, List.mem_range]
      have hVa : V24 (applyW C (v2 t1) w1) := applyW_V24 C hC P hP w1 hw1 _ (hV2 t1)
      have hpat := hpatw t1 ht10
      constructor
      · change pat5 C m m1 ∈ _
        rw [← hm1eq, pat5_rot_right C hC _ _ hmV hVa]
        by_cases hmg : merged Q t1 = true
        · have hL := allowedMin_sub _ (by
            have h := hmg; simp only [merged, Bool.or_eq_true, beq_iff_eq] at h; rw [← ht0] at h
            omega) _ hpat
          obtain ⟨hz, hzm⟩ := merged_zero Q t1 hmg _ hL
          rw [hz, rot_zero, hzm]; simp
        · have : r1 = 0 := by rcases hr1 with h | h; exact h; exact absurd h hmg
          rw [this, rot_zero_len _ (pat5_length C _ _)]
          exact hpat
      · by_cases hmg : merged Q t1 = true
        · refine Or.inr fun k hk => ?_
          apply hm1min
          refine List.mem_filter.mpr ⟨by rw [← hm1eq, zpow_add C hC _ hVa]; exact hinL1 w1 (r1 + k) hw1,
            decide_eq_true ⟨w1, r1 + k, hw1, Or.inr hmg, hw1m, ?_⟩⟩
          rw [← hm1eq, zpow_add C hC _ hVa]
        · exact Or.inl (by simpa using hmg)
    · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and,
        not_lt, beq_iff_eq, Bool.or_eq_true]
      rintro ⟨w, r⟩ - ⟨⟨hw, hr⟩, hwm⟩
      dsimp only at hw hr hwm ⊢
      apply hm1min
      have hVa : V24 (applyW C (v2 t1) w1) := applyW_V24 C hC P hP w1 hw1 _ (hV2 t1)
      have hVb : V24 (applyW C (v2 t1) (w1 ++ w)) :=
        applyW_V24 C hC P hP _ (by rw [autW_append, hw1, hw]; rfl) _ (hV2 t1)
      have e : zpow C (applyW C m1 w) r = zpow C (applyW C (v2 t1) (w1 ++ w)) (r1 + r) := by
        rw [← hm1eq, ← zpow_applyW C hC P hP w hw _ hVa,
          zpow_add C hC _ (applyW_V24 C hC P hP w hw _ hVa), applyW_append]
      rw [e]
      refine List.mem_filter.mpr ⟨hinL1 _ _ (by rw [autW_append, hw1, hw]; rfl),
        decide_eq_true ⟨w1 ++ w, r1 + r, by rw [autW_append, hw1, hw]; rfl, ?_, ?_, rfl⟩⟩
      · by_cases hmg : merged Q t1 = true
        · exact Or.inr hmg
        · left
          have h1 : r1 = 0 := by rcases hr1 with h | h; exact h; exact absurd h hmg
          have h2 : r = 0 := by rcases hr with h | h; exact h; exact absurd h hmg
          omega
      · rw [applyW_append, hw1m, hwm]
  -- the instance
  refine ⟨m, hmR0, m1, hm1R1, assign v4 (freeLists C Q cT m1), ?_⟩
  apply instL_holds C Q (freeLists C Q cT m1) v4
  · intro p hp
    obtain ⟨hpo, hpt1, hp2⟩ := mem_freeLists C P Q m m1 p hp
    rw [hp2]
    refine List.mem_filter.mpr ⟨hfree p.1 ((mem_others Q p.1).mp hpo) hpt1, ?_⟩
    rw [decide_eq_true_eq]
    change pat5 C m1 (v4 p.1) ∈ _
    rw [← hv4t1]
    exact hc4.2 _ _ (Ne.symm hpt1)
  · intro p _ p' _ hpp
    exact hc4.2 _ _ hpp

end SRG88O5O11.ConfSearch
