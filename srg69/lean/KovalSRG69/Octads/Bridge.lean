import KovalSRG69.Octads.Tetrads

/-!
# `NoConcreteOctadDesign` from unsatisfiable formulas

The formulas are in `Formulas.lean`.  Given a design, the proof moves it four times by permutations preserving the
code, which the kernel checks (`Data/All.lean`):
* level 0: a member becomes `B₀` (`level0`);
* level 1: unless `compS` is satisfiable, no member meets `B₀` in a side of a bisection of the representative of a
  class `r` of direction sets (`level1`);
* level 2: unless `compO r` is satisfiable, 20 members meet `B₀` in tetrads of an orientation representative
  (`level2`); then every tetrad of the representative is met by exactly one member (`caseCounts`);
* level 3: a translation, fixing `B₀` pointwise, moves the member through the tetrad `a₀` of the case to its fixed
  octad (`level3`), and the design satisfies `caseFormula c`.
`noConcrete_of_unsat` derives `NoConcreteOctadDesign` from the unsatisfiability of the formulas, which CakePB checks
for the text which `octadsopb` prints.
-/

universe u

namespace KovalSRG69.Octads

open Finset GraphCert.PB KovalSRG69.Octads.Data
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-! ### Octads in the lists -/

theorem mem_octList {o : ℕ} (h : o ∈ octList) : o < 2 ^ 24 ∧ IsOctad (ofMask o) := by
  obtain ⟨msg, hmsg, rfl⟩ := List.mem_map.1 h
  exact ⟨xorSpan_lt msg, (mem_octMsgs.1 hmsg).2⟩

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

/-- **The assignment of a design satisfies `baseFormula`.** -/
theorem baseSat (hS : IsOctadDesign S) : PBSat (assign S) baseFormula := by
  intro c hc
  simp only [baseFormula, List.mem_append, List.mem_map] at hc
  rcases hc with ((((⟨p, hp, rfl⟩ | ⟨⟨p, q⟩, hpq, rfl⟩) | ⟨⟨o, o'⟩, hoo, rfl⟩) | ⟨o, ho, rfl⟩) | ⟨o, ho, rfl⟩)
  · exact pointC_sat hS ⟨p, List.mem_range.1 hp⟩
  · simp only [pairList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Prod.mk.injEq] at hpq
    obtain ⟨p', hp', q', ⟨hq', hpq'⟩, rfl, rfl⟩ := hpq
    exact pairC_sat hS (p := ⟨p', hp'⟩) (q := ⟨q', hq'⟩) (fun h => by simp [Fin.ext_iff] at h; omega)
  · simp only [disjList, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Prod.mk.injEq] at hoo
    obtain ⟨o₁, ho₁, o₂, ⟨ho₂, -, hdisj⟩, rfl, rfl⟩ := hoo
    obtain ⟨hlt₁, -⟩ := mem_octList ho₁
    obtain ⟨hlt₂, -⟩ := mem_octList ho₂
    have h := disjC_sat hS (O := ofMask o₁) (O' := ofMask o₂) (by
      rw [← ofMask_land, hdisj]; ext i; simp [mem_ofMask])
    rwa [toMask_ofMask hlt₁, toMask_ofMask hlt₂] at h
  · obtain ⟨hlt, hO⟩ := mem_octList ho
    have h := zeroC_sat hS hO
    rwa [toMask_ofMask hlt] at h
  · obtain ⟨hlt, hO⟩ := mem_octList ho
    have h := fourC_sat hS hO
    rwa [toMask_ofMask hlt] at h

/-! ### Level 0: a member becomes `B₀` -/

theorem level0 (hS : IsOctadDesign S) (k₀ : V) :
    ∃ S₁ : V → Finset (Fin 24), IsOctadDesign S₁ ∧ toMask (S₁ k₀) = b0 := by
  have hc := (hS.octad k₀).1
  have hx : xorSpan (octMsg (S k₀)) = toMask (S k₀) := xorSpan_toMask_mod hc
  have h8 : pop24 (xorSpan (octMsg (S k₀))) = 8 := by rw [hx, pop24_toMask, (hS.octad k₀).2]
  have hl := lvl0_ok (octMsg (S k₀)) (octMsg_lt _) h8
  simp only [checkLvl0, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨hin, hmap⟩ := hl
  have hok := wordOK_of_inRange gens_ok.1 hin
  refine ⟨fun k => (S k).map (wordEmb m24gens _ hok), hS.mapEmb _ (fun T hT => mem_concrete_wordEmb _ _ hok hT), ?_⟩
  simp only
  rw [toMask_map_wordEmb hok, ← hx, hmap]

/-! ### Level 1: the direction set becomes a representative -/

theorem level1 (hU : PBUnsat compS) (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) :
    ∃ (S₂ : V → Finset (Fin 24)) (r : ℕ), IsOctadDesign S₂ ∧ toMask (S₂ k₀) = b0 ∧ r < 5 ∧
      ∀ k, toMask (S₂ k) &&& b0 ∈ tetsB0 →
        (sides b0 (masks 15 (reps.getD r 0))).contains (toMask (S₂ k) &&& b0) = false := by
  classical
  obtain ⟨e, he, hfalse⟩ : ∃ e ∈ allSets, ¬ pbSat (dassign S) (dBlockS (masks 15 e.1)) := by
    by_contra hcon
    push Not at hcon
    apply hU (dassign S)
    intro c hc
    simp only [compS, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with (rfl | ⟨h, hh, rfl⟩) | ⟨e, he, rfl⟩
    · exact dSumC_sat hS hk₀
    · exact dHypC_sat hS hk₀ hh
    · exact hcon e he
  have hchk := List.all_eq_true.1 allSets_ok e he
  simp only [checkSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨hin, hmapL⟩, hndL⟩, hndR⟩ := hchk
  have hgs : g0gens.all (stabGenOK b0) = true := gens_ok.2.1
  have hg : g0gens.all genOK = true := genOK_of_stab hgs
  have hok := wordOK_of_inRange hg hin
  set w := decodeWord e.2.1
  set R := masks 15 (reps.getD e.2.2 0)
  set L := masks 15 e.1
  set σ := wordEmb g0gens w hok
  -- the images of the sides of `L` are the sides of `R`
  have himg : ∀ x ∈ sides b0 L, wordMask g0gens w x ∈ sides b0 R := by
    intro x hx
    rcases mem_sides.1 hx with h | h
    · exact hmapL x h
    · have h1 := sides_xor (hmapL _ h)
      rwa [wordMask_xor hg w hin, wordMask_b0 hgs w hin, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
  have honto : ∀ y ∈ sides b0 R, ∃ x ∈ sides b0 L, wordMask g0gens w x = y := by
    have hsub : (sides b0 L).toFinset.image (wordMask g0gens w) ⊆ (sides b0 R).toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact List.mem_toFinset.2 (himg x (List.mem_toFinset.1 hx))
    have hinj : Set.InjOn (wordMask g0gens w) ((sides b0 L).toFinset : Set ℕ) := fun x hx y hy hxy =>
      wordMask_injective hg hin (sides_lt b0_lt 15 _ (List.mem_toFinset.1 hx))
        (sides_lt b0_lt 15 _ (List.mem_toFinset.1 hy)) hxy
    have hcard : (sides b0 R).toFinset.card ≤ ((sides b0 L).toFinset.image (wordMask g0gens w)).card := by
      have hRl : R.length = 15 := length_masks 15 _
      have hLl : L.length = 15 := length_masks 15 _
      rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hndL, List.toFinset_card_of_nodup hndR]
      simp [sides, hRl, hLl]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro y hy
    have : y ∈ (sides b0 L).toFinset.image (wordMask g0gens w) := by rw [heq]; exact List.mem_toFinset.2 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 this
    exact ⟨x, List.mem_toFinset.1 hx, rfl⟩
  have hk₂ : toMask ((S k₀).map σ) = b0 := by rw [toMask_map_wordEmb hok, hk₀, wordMask_b0 hgs w hin]
  refine ⟨fun k => (S k).map σ, e.2.2, hS.mapEmb σ (fun T hT => mem_concrete_wordEmb _ _ hok hT), hk₂, ?_, ?_⟩
  · -- otherwise `R` is fifteen zeros, with repetitions
    by_contra hr
    have h0 : reps.getD e.2.2 0 = 0 := List.getD_eq_default _ _ (by simp [reps]; omega)
    have : R = List.replicate 15 0 := by
      show masks 15 (reps.getD e.2.2 0) = _
      rw [h0]; rfl
    rw [this] at hndR
    simp [sides] at hndR
  · intro k hk2
    have hk : toMask (S k) &&& b0 ∈ tetsB0 := by
      have h4 := (mem_tetsB0_iff (S := fun k => (S k).map σ) hk₂ k).1 hk2
      rw [mem_tetsB0_iff hk₀ k]
      simpa only [← Finset.map_inter, Finset.card_map] using h4
    have hx : toMask ((S k).map σ) &&& b0 = wordMask g0gens w (toMask (S k) &&& b0) := by
      rw [toMask_map_wordEmb hok, wordMask_land hg w hin, wordMask_b0 hgs w hin]
    simp only
    rw [hx]
    cases hc : (sides b0 R).contains (wordMask g0gens w (toMask (S k) &&& b0))
    · rfl
    · exfalso
      obtain ⟨x, hxL, hxeq⟩ := honto _ (List.contains_iff_mem.1 hc)
      have hxk : x = toMask (S k) &&& b0 := wordMask_injective hg hin (sides_lt b0_lt 15 _ hxL)
        (Nat.and_lt_two_pow _ b0_lt) hxeq
      have hb := dBlockS_false hS hk₀ hfalse k hk
      rw [← hxk, List.contains_iff_mem.2 hxL] at hb
      exact absurd hb (by decide)

/-! ### Level 2: the orientation becomes a representative -/

theorem allOrients_ok {r : ℕ} (hr : r < 5) : (allOrients r).all (fun e => checkOrient g0gens
    (masks 20 ((oreps.getD r []).getD e.2.2 0)) (masks 20 e.1) (decodeWord e.2.1)) = true := by
  interval_cases r
  · exact allOrients_0_ok
  · exact allOrients_1_ok
  · exact allOrients_2_ok
  · exact allOrients_3_ok
  · exact allOrients_4_ok

theorem level2 (hU : ∀ r < 5, PBUnsat (compO r)) (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0)
    {r : ℕ} (hr : r < 5) (hun : ∀ k, toMask (S k) &&& b0 ∈ tetsB0 →
      (sides b0 (masks 15 (reps.getD r 0))).contains (toMask (S k) &&& b0) = false) :
    ∃ (S₃ : V → Finset (Fin 24)) (j : ℕ), IsOctadDesign S₃ ∧ toMask (S₃ k₀) = b0 ∧
      20 ≤ (univ.filter fun k => (masks 20 ((oreps.getD r []).getD j 0)).contains (toMask (S₃ k) &&& b0) = true).card := by
  classical
  obtain ⟨e, he, hfalse⟩ : ∃ e ∈ allOrients r, ¬ pbSat (tassign S) (tBlockO (masks 20 e.1)) := by
    by_contra hcon
    push Not at hcon
    apply hU r hr (tassign S)
    intro c hc
    simp only [compO, tetLocal, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with (((⟨a, ha, rfl⟩ | rfl) | ⟨x, hx, rfl⟩) | rfl) | ⟨e, he, rfl⟩
    · exact tBisC_sat hS hk₀ ha
    · exact tSumC_sat hS hk₀
    · exact tN3C_sat hS hk₀ hx
    · exact tUnchosenC_sat hS hk₀ hun
    · exact hcon e he
  have hchk := List.all_eq_true.1 (allOrients_ok hr) e he
  simp only [checkOrient, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hin, hmap⟩ := hchk
  have hgs : g0gens.all (stabGenOK b0) = true := gens_ok.2.1
  have hg : g0gens.all genOK = true := genOK_of_stab hgs
  have hok := wordOK_of_inRange hg hin
  set w := decodeWord e.2.1
  set σ := wordEmb g0gens w hok
  refine ⟨fun k => (S k).map σ, e.2.2, hS.mapEmb σ (fun T hT => mem_concrete_wordEmb _ _ hok hT), ?_, ?_⟩
  · simp only
    rw [toMask_map_wordEmb hok, hk₀, wordMask_b0 hgs w hin]
  · refine le_trans (tBlockO_false hS hk₀ hfalse) (Finset.card_le_card fun k hk => ?_)
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hx : toMask ((S k).map σ) &&& b0 = wordMask g0gens w (toMask (S k) &&& b0) := by
      rw [toMask_map_wordEmb hok, wordMask_land hg w hin, wordMask_b0 hgs w hin]
    simp only
    rw [hx]
    exact hmap _ (List.contains_iff_mem.1 hk.2)

/-! ### The members meeting `B₀` in four points -/

/-- **Pigeonhole**: if 20 members meet `B₀` in tetrads of `Rep` (20 distinct tetrads of `B₀`), then every tetrad of
`Rep` is met by exactly one member and every other tetrad of `B₀` by none. -/
theorem caseCounts (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {Rep : List ℕ}
    (hsub : ∀ a ∈ Rep, a ∈ tetsB0) (hnd : Rep.Nodup) (hlen : Rep.length = 20)
    (h20 : 20 ≤ (univ.filter fun k => Rep.contains (toMask (S k) &&& b0) = true).card) (a : ℕ) (ha : a ∈ tetsB0) :
    (univ.filter fun k => toMask (S k) &&& b0 = a).card = if Rep.contains a then 1 else 0 := by
  classical
  set x : V → ℕ := fun k => toMask (S k) &&& b0
  set N := univ.filter fun k => Rep.contains (x k) = true
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  -- the members meeting `B₀` in a tetrad are its 20 neighbours
  have hnbr : ∀ k, (x k ∈ tetsB0) → (S k₀ ∩ S k).card = 4 := fun k hk => by
    rw [Finset.inter_comm, ← inter_mask hk₀ k]; exact (tetsB0_spec hk).1
  have hN : N = univ.filter fun k => (S k₀ ∩ S k).card = 4 := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by rw [card_nbrs hS k₀]; exact h20)
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hnbr k (hsub _ (List.contains_iff_mem.1 hk.2))⟩
  -- at most one member per tetrad
  have hle : ∀ b ∈ tetsB0, (univ.filter fun k => x k = b).card ≤ 1 := fun b hb => by
    obtain ⟨h4, hbB, hlt⟩ := tetsB0_spec hb
    refine le_trans (Finset.card_le_card fun k hk => ?_) (nbr_bisection hS k₀ h4 (hB ▸ hbB))
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, Or.inl ?_⟩
    rw [← inter_mask hk₀ k]
    exact congrArg ofMask hk.2
  -- the fibres of `N` over `Rep`
  have hfib : N.card = ∑ b ∈ Rep.toFinset, (univ.filter fun k => x k = b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := Rep.toFinset) (fun k hk => by
      have hk' := Finset.mem_coe.1 hk
      simp only [N, Finset.mem_filter] at hk'
      exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.contains_iff_mem.1 hk'.2)))]
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, N]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by rw [h]; exact List.contains_iff_mem.2 (List.mem_toFinset.1 hb), h⟩
  have hcardR : Rep.toFinset.card = 20 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have heach : ∀ b ∈ Rep.toFinset, (univ.filter fun k => x k = b).card = 1 := by
    have hsum : ∑ b ∈ Rep.toFinset, (univ.filter fun k => x k = b).card = ∑ _b ∈ Rep.toFinset, 1 := by
      apply le_antisymm
      · exact Finset.sum_le_sum fun b hb => hle b (hsub b (List.mem_toFinset.1 hb))
      · rw [← hfib, Finset.sum_const, hcardR, smul_eq_mul, mul_one]; exact h20
    intro b hb
    exact le_antisymm (hle b (hsub b (List.mem_toFinset.1 hb)))
      ((Finset.sum_eq_sum_iff_of_le fun b hb => hle b (hsub b (List.mem_toFinset.1 hb))).1 hsum b hb ▸ le_rfl)
  by_cases haR : Rep.contains a = true
  · rw [ite_eq_left haR]; exact heach a (List.mem_toFinset.2 (List.contains_iff_mem.1 haR))
  · rw [ite_eq_right haR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    have hkN : k ∈ N := by
      rw [hN, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hnbr k (by show toMask (S k) &&& b0 ∈ tetsB0; rw [hk]; exact ha)⟩
    have hkN' : Rep.contains (x k) = true := (Finset.mem_filter.1 hkN).2
    exact haR (by rw [← hk]; exact hkN')

/-! ### Level 3: the plane, and the case formula -/

theorem pmask_fix {t : ℕ} (ht : transOK b0 t = true) {m : ℕ} (hm : m &&& b0 = m) (hlt : m < 2 ^ 24) :
    pmask t m = m := by
  have hv : validP t = true := by simp only [transOK, Bool.and_eq_true] at ht; exact genOK_valid ht.1
  have hfix : ∀ i : Fin 24, i ∈ ofMask m → pembP t hv i = i := fun i hi => by
    have hb : b0.testBit i = true := by
      have := mem_ofMask.1 hi
      rw [← hm, Nat.testBit_land] at this
      simp only [Bool.and_eq_true] at this
      exact this.2
    have h := List.all_eq_true.1 (by simp only [transOK, Bool.and_eq_true] at ht; exact ht.2) (i : ℕ)
      (List.mem_range.2 i.2)
    simp only [hb, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    apply Fin.ext
    show (pfunP t i : ℕ) = i
    rw [pfunP_val hv i, h]
  have hmap : (ofMask m).map (pembP t hv) = ofMask m := by
    ext j
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [hfix i hi]; exact hi
    · intro hj; exact ⟨j, hj, hfix j hj⟩
  rw [← toMask_ofMask (pmask_lt hv m), ofMask_pmask hv, hmap, toMask_ofMask hlt]

theorem level3 (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {c : ℕ × ℕ × ℕ × ℕ}
    {a₀ : ℕ} {P : List ℕ} (hP : masks 4 c.2.2.2 = P) (ha0 : a₀ ∈ tetsB0) (hrep : (caseRep c).contains a₀ = true)
    (hPnd : P.Nodup) (hPoct : ∀ q ∈ P, inCodeB q = true ∧ pop24 q = 8 ∧ q &&& b0 = a₀)
    (hPt : ∀ q ∈ P, ∃ t ∈ trans, pmask t q = P.getD 0 0)
    (hcounts : ∀ a ∈ tetsB0, (univ.filter fun k => toMask (S k) &&& b0 = a).card =
      if (caseRep c).contains a then 1 else 0) :
    ∃ S₄ : V → Finset (Fin 24), IsOctadDesign S₄ ∧ PBSat (assign S₄) (caseFormula c) := by
  classical
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  -- the member through `a₀`
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, toMask (S k₁) &&& b0 = a₀ := by
    have := hcounts a₀ ha0
    rw [ite_eq_left hrep] at this
    have hpos : 0 < (univ.filter fun k => toMask (S k) &&& b0 = a₀).card := by rw [this]; norm_num
    obtain ⟨k₁, hk⟩ := Finset.card_pos.1 hpos
    exact ⟨k₁, (Finset.mem_filter.1 hk).2⟩
  have hA0 : S k₁ ∩ S k₀ = ofMask a₀ := by rw [← inter_mask hk₀ k₁, hk₁]
  -- it is one of the four octads of `P`: with `B₀` they are the five octads through `a₀`
  have hqP : toMask (S k₁) ∈ P := mem_through_of ha0 hP hPnd hPoct (hS.octad k₁) (by rw [← hB]; exact hA0)
  -- the translation moving it to the first octad of `P`
  obtain ⟨t, htT, hteq⟩ := hPt _ hqP
  have ht : transOK b0 t = true := List.all_eq_true.1 gens_ok.2.2 t htT
  have htg : genOK t = true := by simp only [transOK, Bool.and_eq_true] at ht; exact ht.1
  have hv := genOK_valid htg
  have hσ : ∀ T : Finset (Fin 24), toMask (T.map (pembP t hv)) = pmask t (toMask T) := fun T => by
    rw [← toMask_ofMask (pmask_lt hv (toMask T)), ofMask_pmask hv, ofMask_toMask]
  have hS₄ : IsOctadDesign fun k => (S k).map (pembP t hv) :=
    hS.mapEmb _ (fun T hT => mem_concrete_pembP htg hT)
  have hb0 : pmask t b0 = b0 := pmask_fix ht (Nat.and_self b0) b0_lt
  have hx : ∀ k, toMask ((S k).map (pembP t hv)) &&& b0 = toMask (S k) &&& b0 := fun k => by
    rw [hσ]
    conv_lhs => rw [← hb0, ← pmask_land hv]
    exact pmask_fix ht (by rw [Nat.and_assoc, Nat.and_self]) (Nat.and_lt_two_pow _ b0_lt)
  refine ⟨_, hS₄, ?_⟩
  intro cst hcst
  simp only [caseFormula, hP, List.mem_append, List.mem_singleton, List.mem_map] at hcst
  rcases hcst with ((hb | rfl) | ⟨a, ha, rfl⟩) | rfl
  · exact baseSat hS₄ cst hb
  · rw [pbSat_cGe hS₄]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ind (toMask ((S k).map (pembP t hv)) == b0))
      (fun k _ => by unfold ind; split_ifs <;> norm_num) (Finset.mem_univ k₀))
    simp [hσ, hk₀, hb0, ind]
  · rw [pbSat_cEq hS₄, sum_ind_eq_card,
      Finset.filter_congr (q := fun k => toMask (S k) &&& b0 = a) (fun k _ => by simp [hx k]), hcounts a ha]
    split_ifs <;> simp
  · rw [pbSat_cGe hS₄]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ind (toMask ((S k).map (pembP t hv)) == P.getD 0 0))
      (fun k _ => by unfold ind; split_ifs <;> norm_num) (Finset.mem_univ k₁))
    simp [hσ, hteq, ind]

/-! ### The case checks, collected -/

theorem all_of_chunks {α : Type*} (f : α → Bool) (n : ℕ) : ∀ (k : ℕ) (l : List α), l.length ≤ n * k →
    (∀ i < k, ((l.drop (n * i)).take n).all f = true) → l.all f = true
  | 0, l, hl, _ => by
    rw [List.length_eq_zero_iff.1 (by omega : l.length = 0)]; rfl
  | k + 1, l, hl, h => by
    rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_chunks f n k (l.drop n) (by simp; rw [Nat.mul_succ] at hl; omega)
      fun i hi => ?_⟩
    simpa [List.drop_drop, Nat.mul_add_one, Nat.add_comm] using h (i + 1) (by omega)

theorem cases_ok : cases.all caseCheck = true :=
  all_of_chunks caseCheck 15 12 cases (by decide +kernel) fun i hi => by
    interval_cases i
    exacts [cases_0_ok, cases_1_ok, cases_2_ok, cases_3_ok, cases_4_ok, cases_5_ok, cases_6_ok, cases_7_ok,
      cases_8_ok, cases_9_ok, cases_10_ok, cases_11_ok]

/-! ### The theorem -/

/-- **`NoConcreteOctadDesign` from the unsatisfiability of the formulas** `compS`, `compO r` (`r < 5`) and
`caseFormula c` (`c ∈ cases`), checked by CakePB for the text which Lean prints. -/
theorem noConcrete_of_unsat (hSU : PBUnsat compS) (hOU : ∀ r < 5, PBUnsat (compO r))
    (hCU : ∀ c ∈ cases, PBUnsat (caseFormula c)) : NoConcreteOctadDesign.{u} := by
  intro V _ S hoct hpt hpr
  classical
  have hS : IsOctadDesign S := ⟨hoct, hpt, hpr⟩
  obtain ⟨k₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by rw [card_eq_69 hS]; norm_num)
  obtain ⟨S₁, hS₁, hk₁⟩ := level0 hS k₀
  obtain ⟨S₂, r, hS₂, hk₂, hr, hun⟩ := level1 hSU hS₁ hk₁
  obtain ⟨S₃, j, hS₃, hk₃, h20⟩ := level2 hOU hS₂ hk₂ hr hun
  -- the orientation index is valid
  have hj : j < (oreps.getD r []).length := by
    by_contra hj
    have h0 : (oreps.getD r []).getD j 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [h0] at h20
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h20)
    have := List.contains_iff_mem.1 (Finset.mem_filter.1 hk).2
    have hz : masks 20 0 = List.replicate 20 0 := rfl
    rw [hz, List.mem_replicate] at this
    exact mask_ne_zero hS₃ hk₃ k this.2
  -- the case
  have hcov := List.all_eq_true.1 (List.all_eq_true.1 cases_cover r (List.mem_range.2 hr)) j (List.mem_range.2 hj)
  obtain ⟨c, hc, hcrj⟩ := List.any_eq_true.1 hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at hcrj
  obtain ⟨rfl, rfl⟩ := hcrj
  -- the checks of the case: the representative consists of 20 distinct tetrads of `B₀`
  have hcase := List.all_eq_true.1 cases_ok c hc
  simp only [caseCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcase
  obtain ⟨⟨⟨⟨⟨hLt, hLnd⟩, hcont⟩, hPnd⟩, hPoct⟩, hPt⟩ := hcase
  have hsub : ∀ a ∈ caseRep c, a ∈ tetsB0 := fun a ha => List.contains_iff_mem.1 (hLt a ha)
  have hcounts := caseCounts hS₃ hk₃ hsub hLnd (length_masks 20 _) h20
  obtain ⟨S₄, hS₄, hsat⟩ := level3 hS₃ hk₃ (c := c) rfl (hsub _ (List.contains_iff_mem.1 hcont)) hcont hPnd
    (fun q hq => ⟨(hPoct q hq).1.1, (hPoct q hq).1.2, (hPoct q hq).2⟩) hPt hcounts
  exact hCU c hc (assign S₄) hsat

end KovalSRG69.Octads
