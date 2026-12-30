import SRG88O5O11.Packed
import SRG88O5O11.FirstRow

/-!
# Soundness of the kernel version of the search

For a graph `H` in standard form with the block sizes of `sp` (`StdFits sp H`) whose blocks at
orbit 0 are least among their translates:

* `tabGood_of_tabOKK`: a table that passes `tabOKK` contains the entry of the actual block;
* `actTriple_mem_candsT`: the actual blocks of an orbit are among its candidates;
* `refuteT_actual`, `leafK_false`: the search does not refute the actual core.
-/

namespace SRG88O5O11

open SRG88Check SRG88K Finset

deriving instance DecidableEq for SRG88Check.BEntry

/-! ### The literal tables -/

theorem setsL_eq : ∀ q, q < 12 → setsL q = setsOfSize q := by decide +kernel

theorem symL_eq : ∀ q, q < 12 → symL q = symSetsOfSize q := by decide +kernel

theorem rotMin3L_eq : rotMin3L = rotMinSetsOfSize 3 := by decide +kernel

theorem entL_eq : ∀ q, q < 12 → entL q = (setsOfSize q).map mkEntryS := by decide +kernel

section Masks

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj]

theorem bm_mem_setsL (x y : Fin 8) : bm H x y ∈ setsL (blk H x y).card := by
  rw [setsL_eq _ (card_blk_lt _ _), mem_setsOfSize]
  exact ⟨bm_lt _ _, popcount_bm _ _⟩

theorem bm_mem_symL (hH : ShiftInvariant H) (x : Fin 8) : bm H x x ∈ symL (blk H x x).card := by
  rw [symL_eq _ (card_blk_lt _ _), mem_symSetsOfSize]
  exact ⟨bm_lt _ _, isSym_bm hH _, popcount_bm _ _⟩

theorem mkEntryS_mem_entL (x y : Fin 8) : mkEntryS (bm H x y) ∈ entL (blk H x y).card := by
  rw [entL_eq _ (card_blk_lt _ _)]
  exact List.mem_map_of_mem (mem_setsOfSize.2 ⟨bm_lt _ _, popcount_bm _ _⟩)

end Masks

/-! ### The slow table of character sums -/

theorem dgS_eq {S k : ℕ} (hS : S < 2048) (hk : k < 11) : dgS S k = dg S k := by
  unfold dgS dg
  rw [tr_eq_trSlow hS hk]

theorem adjAtS_eq {S0 D0u D0v Su Sv Duv k : ℕ} (h1 : S0 < 2048) (h2 : D0u < 2048)
    (h3 : D0v < 2048) (h4 : Su < 2048) (h5 : Sv < 2048) (h6 : Duv < 2048) (hk : k < 11) :
    adjAtS S0 D0u D0v Su Sv Duv k = adjAt S0 D0u D0v Su Sv Duv k := by
  have hk' : (11 - k) % 11 < 11 := Nat.mod_lt _ (by norm_num)
  unfold adjAtS adjAt
  simp only [dgS_eq h1 hk, dgS_eq h4 hk, dgS_eq h5 hk, tr_eq_trSlow h2 hk, tr_eq_trSlow h3 hk,
    tr_eq_trSlow h6 hk, tr_eq_trSlow h2 hk', tr_eq_trSlow h3 hk', tr_eq_trSlow h6 hk']

/-! ### Lookups -/

theorem memN_mem {j : ℕ} : ∀ {js : List ℕ}, memN j js = true → j ∈ js
  | [], h => by simp [memN] at h
  | x :: xs, h => by
    simp only [memN, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memN_mem h)

theorem lkJ_some {j : ℕ} {t : Tab} : ∀ {T : KTab}, lkJ j T = some t →
    ∃ js, (js, t) ∈ T ∧ j ∈ js
  | [], h => by simp [lkJ] at h
  | (js, t') :: rest, h => by
    simp only [lkJ] at h
    by_cases hm : memN j js = true
    · rw [hm, Bool.cond_true] at h
      obtain rfl := Option.some.inj h
      exact ⟨js, List.mem_cons_self, memN_mem hm⟩
    · rw [Bool.not_eq_true] at hm
      rw [hm, Bool.cond_false] at h
      obtain ⟨js', h1, h2⟩ := lkJ_some h
      exact ⟨js', List.mem_cons_of_mem _ h1, h2⟩

theorem hasEntry_mem {X : ℕ} {l : List BEntry} (h : hasEntry X l = true) : mkEntryS X ∈ l := by
  unfold hasEntry at h
  rw [List.any_eq_true] at h
  obtain ⟨en, hen, h⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have : en = mkEntryS X := by
    cases en
    simp only [mkEntryS, BEntry.mk.injEq]
    exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  rw [← this]
  exact hen

/-! ### The scan -/

theorem scanT_cons (t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 : ℕ) (full : ℕ → Bool) (S A : ℕ) (a : BEntry)
    (es : List BEntry) :
    scanT t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A (a :: es) =
      Bool.rec (scanT t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A es)
        (Bool.rec (scanT t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A es)
          (Bool.rec (scanT t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A es)
            ((S, A, a.B) :: scanT t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A es) (full a.B))
          (Nat.beq (quadVal α2 β2 γ2 δ2 a.c2 a.r2) t2))
        (Nat.beq (quadVal α1 β1 γ1 δ1 a.c1 a.r1) t1) := rfl

theorem mem_scanT (t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 : ℕ) (full : ℕ → Bool) (S A : ℕ) (b : BEntry) :
    ∀ es : List BEntry, b ∈ es → quadVal α1 β1 γ1 δ1 b.c1 b.r1 = t1 →
      quadVal α2 β2 γ2 δ2 b.c2 b.r2 = t2 → full b.B = true →
      (S, A, b.B) ∈ scanT t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A es := by
  intro es
  induction es with
  | nil =>
    intro h
    simp at h
  | cons a es ih =>
    intro hmem h1 h2 h3
    rw [scanT_cons]
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · rw [h1, h2, h3, Nat.beq_refl, Nat.beq_refl]
      exact List.mem_cons_self
    · have hrec := ih hmem' h1 h2 h3
      generalize Nat.beq (quadVal α1 β1 γ1 δ1 a.c1 a.r1) t1 = c1
      generalize Nat.beq (quadVal α2 β2 γ2 δ2 a.c2 a.r2) t2 = c2
      generalize full a.B = c3
      cases c1 <;> cases c2 <;> cases c3 <;>
        first
          | exact hrec
          | exact List.mem_cons_of_mem _ hrec

/-! ### The actual blocks -/

section Sound

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] {sp : Spec}

/-- The actual core of `H`. -/
def actCore (sp : Spec) (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] : CoreK :=
  ⟨bm H (fin8 0) (fin8 0), bm H (fin8 0) (fin8 sp.u), bm H (fin8 0) (fin8 sp.v),
    bm H (fin8 sp.u) (fin8 sp.u), bm H (fin8 sp.v) (fin8 sp.v), bm H (fin8 sp.u) (fin8 sp.v)⟩

theorem actCore_adj {k : ℕ} (hk : k < 11) :
    (actCore sp H).adj k =
      adjAt (bm H (fin8 0) (fin8 0)) (bm H (fin8 0) (fin8 sp.u)) (bm H (fin8 0) (fin8 sp.v))
        (bm H (fin8 sp.u) (fin8 sp.u)) (bm H (fin8 sp.v) (fin8 sp.v))
        (bm H (fin8 sp.u) (fin8 sp.v)) k :=
  adjAtS_eq (bm_lt _ _) (bm_lt _ _) (bm_lt _ _) (bm_lt _ _) (bm_lt _ _) (bm_lt _ _) hk

variable (K : Type*) [Field K] [CharP K 67]

include K in
theorem minorOKS_actual (hf : StdFits sp H) (hb : Base sp) {j : ℕ} (ho : Other sp j) {k : ℕ}
    (hk0 : 0 < k) (hk : k < 11) :
    minorOKS ((actCore sp H).adj k) (bm H (fin8 0) (fin8 j)) (bm H (fin8 j) (fin8 j))
      (bm H (fin8 sp.u) (fin8 j)) (bm H (fin8 sp.v) (fin8 j)) k = true := by
  have hz : (0 : ℕ) < 8 := by norm_num
  have hk' : 11 - k < 11 := by omega
  simp only [minorOKS, actCore_adj hk, beq_iff_eq, dgS_eq (bm_lt _ _) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 0) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.u) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.v) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 0) (fin8 j)) hk',
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.u) (fin8 j)) hk',
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.v) (fin8 j)) hk']
  exact minor_test K hf.shift hf.srg hk0 hk (fin8_ne hz hb.u_lt (Ne.symm hb.u_ne))
    (fin8_ne hz hb.v_lt (Ne.symm hb.v_ne)) (fin8_ne hb.u_lt hb.v_lt hb.uv)
    (fin8_ne hz ho.lt (Ne.symm ho.ne0)) (fin8_ne hb.u_lt ho.lt (Ne.symm ho.neu))
    (fin8_ne hb.v_lt ho.lt (Ne.symm ho.nev)) (fin8_ne hz ho.lt (Ne.symm ho.ne0))
    (fin8_ne hb.u_lt ho.lt (Ne.symm ho.neu)) (fin8_ne hb.v_lt ho.lt (Ne.symm ho.nev))
    (Mmat_diag K hk (fin8 j))

include K in
theorem mixedOKS_actual (hf : StdFits sp H) (hb : Base sp) {i j : ℕ} (hi : Other sp i)
    (hj : Other sp j) (hij : i ≠ j) {k : ℕ} (hk0 : 0 < k) (hk : k < 11) :
    mixedOKS ((actCore sp H).adj k) (bm H (fin8 0) (fin8 i)) (bm H (fin8 sp.u) (fin8 i))
      (bm H (fin8 sp.v) (fin8 i)) (bm H (fin8 0) (fin8 j)) (bm H (fin8 sp.u) (fin8 j))
      (bm H (fin8 sp.v) (fin8 j)) (bm H (fin8 i) (fin8 j)) k = true := by
  have hz : (0 : ℕ) < 8 := by norm_num
  have hk' : 11 - k < 11 := by omega
  simp only [mixedOKS, actCore_adj hk, beq_iff_eq,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 0) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.u) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.v) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 i) (fin8 j)) hk,
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 0) (fin8 i)) hk',
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.u) (fin8 i)) hk',
    ← tr_eq_trSlow (bm_lt (H := H) (fin8 sp.v) (fin8 i)) hk']
  exact minor_test K hf.shift hf.srg hk0 hk (fin8_ne hz hb.u_lt (Ne.symm hb.u_ne))
    (fin8_ne hz hb.v_lt (Ne.symm hb.v_ne)) (fin8_ne hb.u_lt hb.v_lt hb.uv)
    (fin8_ne hz hi.lt (Ne.symm hi.ne0)) (fin8_ne hb.u_lt hi.lt (Ne.symm hi.neu))
    (fin8_ne hb.v_lt hi.lt (Ne.symm hi.nev)) (fin8_ne hz hj.lt (Ne.symm hj.ne0))
    (fin8_ne hb.u_lt hj.lt (Ne.symm hj.neu)) (fin8_ne hb.v_lt hj.lt (Ne.symm hj.nev))
    (Mmat_off K hk (fin8_ne hi.lt hj.lt hij))

/-- A base-like orbit: an orbit other than 0 with the block sizes of the base orbit `u`, different
from the other orbits (`u` and `v` are of this kind). -/
structure BaseLike (sp : Spec) (b : ℕ) : Prop where
  lt : b < 8
  ne0 : b ≠ 0
  nej : ∀ j, Other sp j → b ≠ j
  qbb : sp.q b b = sp.q sp.u sp.u
  q0b : sp.q 0 b = sp.q 0 sp.u
  qbj : ∀ j, Other sp j → sp.q b j = sp.q sp.u j

/-- The table `T` offers the actual block `D b j` for every other orbit `j`. -/
def TabGood (sp : Spec) (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] (b : ℕ)
    (T : KTab) : Prop :=
  ∀ j, Other sp j → mkEntryS (bm H (fin8 b) (fin8 j)) ∈
    listFor (entL (sp.q b j)) (bm H (fin8 0) (fin8 j)) (bm H (fin8 j) (fin8 j)) (lkJ j T)

/-- **A table that passes the check offers the actual blocks.** -/
theorem tabGood_of_tabOKK (hf : StdFits sp H) {b : ℕ} (hbl : BaseLike sp b)
    (hrot : ∀ j, Other sp j → bm H (fin8 0) (fin8 j) ∈ rotMin3L) {T : KTab}
    (hT : tabOKK sp (bm H (fin8 0) (fin8 0)) (bm H (fin8 0) (fin8 b)) (bm H (fin8 b) (fin8 b)) T =
      true) : TabGood sp H b T := by
  intro j ho
  have hz : (0 : ℕ) < 8 := by norm_num
  cases hlk : lkJ j T with
  | none =>
    show mkEntryS _ ∈ entL (sp.q b j)
    rw [← hf.size b j hbl.lt ho.lt]
    exact mkEntryS_mem_entL _ _
  | some t =>
    show mkEntryS _ ∈ lk _ (lk _ t)
    obtain ⟨js, hmem, hj⟩ := lkJ_some hlk
    unfold tabOKK at hT
    rw [List.all_eq_true] at hT
    have h1 := hT _ hmem
    obtain ⟨j0, tl, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hj)
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    obtain ⟨hsz, hchk⟩ := h1
    obtain ⟨e1, e2, e3⟩ := hsz j hj
    have e1 := Nat.eq_of_beq_eq_true e1
    have e2 := Nat.eq_of_beq_eq_true e2
    have e3 := Nat.eq_of_beq_eq_true e3
    -- the sizes of the check are the sizes of the actual blocks
    have s00 : sp.q 0 0 = (blk H (fin8 0) (fin8 0)).card := (hf.size 0 0 hz hz).symm
    have sbb : sp.q sp.u sp.u = (blk H (fin8 b) (fin8 b)).card := by
      rw [← hbl.qbb, hf.size b b hbl.lt hbl.lt]
    have sjj : sp.q j0 j0 = (blk H (fin8 j) (fin8 j)).card := by
      rw [← e1, hf.size j j ho.lt ho.lt]
    have s0b : sp.q 0 sp.u = (blk H (fin8 0) (fin8 b)).card := by
      rw [← hbl.q0b, hf.size 0 b hz hbl.lt]
    have s0j : sp.q 0 j0 = (blk H (fin8 0) (fin8 j)).card := by
      rw [← e2, hf.size 0 j hz ho.lt]
    have sbj : sp.q sp.u j0 = (blk H (fin8 b) (fin8 j)).card := by
      rw [← e3, ← hbl.qbj j ho, hf.size b j hbl.lt ho.lt]
    rw [s00, sbb, sjj, s0b, s0j, sbj] at hchk
    unfold tabCheck at hchk
    rw [List.all_eq_true] at hchk
    have h2 := hchk _ (hrot j ho)
    rw [List.all_eq_true] at h2
    have h3 := h2 _ (bm_mem_symL hf.shift (fin8 j))
    have n0j : fin8 0 ≠ fin8 j := fin8_ne hz ho.lt (Ne.symm ho.ne0)
    have n0b : fin8 0 ≠ fin8 b := fin8_ne hz hbl.lt (Ne.symm hbl.ne0)
    have nbj : fin8 b ≠ fin8 j := fin8_ne hbl.lt ho.lt (hbl.nej j ho)
    rw [pairBadP_false hf.shift hf.srg n0j, Bool.false_or, List.all_eq_true] at h3
    have h4 := h3 _ (bm_mem_setsL (fin8 b) (fin8 j))
    rw [pairBadP_false hf.shift hf.srg nbj, triBadP_false hf.shift hf.srg n0b n0j nbj,
      Bool.false_or, Bool.false_or] at h4
    exact hasEntry_mem h4

include K in
/-- The actual blocks of an orbit are among its candidates. -/
theorem actTriple_mem_candsT (hf : StdFits sp H) (hb : Base sp) {j : ℕ} (ho : Other sp j)
    {TU TV : KTab} (hTU : TabGood sp H sp.u TU) (hTV : TabGood sp H sp.v TV) :
    actTriple sp H j ∈ candsT sp (actCore sp H) j (bm H (fin8 0) (fin8 j)) TU TV := by
  have h1 := minorOKS_actual K hf hb ho (k := 1) (by norm_num) (by norm_num)
  have h2 := minorOKS_actual K hf hb ho (k := 2) (by norm_num) (by norm_num)
  simp only [minorOKS, beq_iff_eq, Nat.reduceSub] at h1 h2
  unfold candsT actTriple
  simp only [List.mem_flatMap]
  refine ⟨bm H (fin8 j) (fin8 j), ?_, mkEntryS (bm H (fin8 sp.u) (fin8 j)), hTU j ho, ?_⟩
  · rw [← hf.size j j ho.lt ho.lt]
    exact bm_mem_symL hf.shift _
  · refine mem_scanT _ _ _ _ _ _ _ _ _ _ _ _ _ (mkEntryS (bm H (fin8 sp.v) (fin8 j))) _
      (hTV j ho) ?_ ?_ ?_
    · show quadVal _ _ _ _ (SRG88Check.neg (trSlow _ 1)) (SRG88Check.neg (trSlow _ 10)) = _
      rw [quadVal_eq_quad]
      exact h1
    · show quadVal _ _ _ _ (SRG88Check.neg (trSlow _ 2)) (SRG88Check.neg (trSlow _ 9)) = _
      rw [quadVal_eq_quad]
      exact h2
    · rw [List.all_eq_true]
      intro k hk
      obtain ⟨hk0, hk11⟩ := mem_ks hk
      exact minorOKS_actual K hf hb ho hk0 hk11

include K in
/-- The actual blocks of an orbit are compatible with the actual blocks chosen before. -/
theorem compatT_actual (hf : StdFits sp H) (hb : Base sp) {j : ℕ} (ho : Other sp j)
    (chosen : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hch : ∀ p ∈ chosen, Other sp p.1 ∧ p.1 ≠ j ∧
      p.2 = (bm H (fin8 0) (fin8 p.1), actTriple sp H p.1)) :
    compatT sp (actCore sp H) chosen j (bm H (fin8 0) (fin8 j)) (actTriple sp H j) = true := by
  unfold compatT
  rw [List.all_eq_true]
  rintro ⟨i, D0i, Si, Ai, Bi⟩ hp
  obtain ⟨hoi, hij, htri⟩ := hch _ hp
  simp only [actTriple, Prod.mk.injEq] at htri hoi hij
  obtain ⟨rfl, -, rfl, rfl⟩ := htri
  simp only [List.any_eq_true, List.all_eq_true]
  refine ⟨bm H (fin8 i) (fin8 j), ?_, ?_⟩
  · rw [← hf.size i j hoi.lt ho.lt]
    exact bm_mem_setsL _ _
  · intro k hk
    obtain ⟨hk0, hk11⟩ := mem_ks hk
    exact mixedOKS_actual K hf hb hoi ho hij hk0 hk11

include K in
theorem refuteT_actual (hf : StdFits sp H) (hb : Base sp)
    (hrot : ∀ j, Other sp j → bm H (fin8 0) (fin8 j) ∈ rotMin3L) {TU TV : KTab}
    (hTU : TabGood sp H sp.u TU) (hTV : TabGood sp H sp.v TV) :
    ∀ (rest : List ℕ) (chosen : List (ℕ × ℕ × ℕ × ℕ × ℕ)), goodOthers sp.u sp.v rest = true →
      (∀ p ∈ chosen, Other sp p.1 ∧ p.1 ∉ rest ∧
        p.2 = (bm H (fin8 0) (fin8 p.1), actTriple sp H p.1)) →
      refuteT sp (actCore sp H) TU TV rest chosen = false := by
  intro rest
  induction rest with
  | nil =>
    intro chosen _ _
    rfl
  | cons j rest ih =>
    intro chosen hgood hch
    simp only [goodOthers, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hgood
    obtain ⟨⟨⟨⟨⟨hj, hj0⟩, hju⟩, hjv⟩, hnot⟩, hrest⟩ := hgood
    have ho : Other sp j := ⟨hj, hj0, hju, hjv⟩
    have hmem := actTriple_mem_candsT K hf hb ho hTU hTV
    have hcompat := compatT_actual K hf hb ho chosen fun p hp =>
      ⟨(hch p hp).1, fun h => (hch p hp).2.1 (h ▸ List.mem_cons_self), (hch p hp).2.2⟩
    have hih := ih ((j, bm H (fin8 0) (fin8 j), actTriple sp H j) :: chosen) hrest (by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨ho, hnot, rfl⟩
      · exact ⟨(hch p hp).1, fun h => (hch p hp).2.1 (List.mem_cons_of_mem _ h), (hch p hp).2.2⟩)
    rw [Bool.eq_false_iff]
    intro hall
    rw [refuteT, List.all_eq_true] at hall
    have h1 := hall _ (hrot j ho)
    rw [List.all_eq_true] at h1
    have h2 := h1 _ hmem
    rw [hcompat, hih] at h2
    exact absurd h2 (by decide)

include K in
theorem leafK_false_aux (hf : StdFits sp H) (hb : Base sp)
    (hgood : goodOthers sp.u sp.v sp.others = true)
    (hrot : ∀ j, Other sp j → bm H (fin8 0) (fin8 j) ∈ rotMin3L) {TU TV : KTab}
    (hTU : TabGood sp H sp.u TU) (hTV : TabGood sp H sp.v TV) {Duvs : List ℕ}
    (hmem : bm H (fin8 sp.u) (fin8 sp.v) ∈ Duvs) :
    leafK sp (bm H (fin8 0) (fin8 0)) (bm H (fin8 0) (fin8 sp.u)) (bm H (fin8 0) (fin8 sp.v))
      (bm H (fin8 sp.u) (fin8 sp.u)) (bm H (fin8 sp.v) (fin8 sp.v)) Duvs TU TV = false := by
  have hz : (0 : ℕ) < 8 := by norm_num
  have n0u : fin8 0 ≠ fin8 sp.u := fin8_ne hz hb.u_lt (Ne.symm hb.u_ne)
  have n0v : fin8 0 ≠ fin8 sp.v := fin8_ne hz hb.v_lt (Ne.symm hb.v_ne)
  have nuv : fin8 sp.u ≠ fin8 sp.v := fin8_ne hb.u_lt hb.v_lt hb.uv
  rw [Bool.eq_false_iff]
  intro h
  unfold leafK at h
  rw [← hf.size 0 0 hz hz, ← hf.size sp.u sp.u hb.u_lt hb.u_lt, ← hf.size sp.v sp.v hb.v_lt hb.v_lt,
    ← hf.size 0 sp.u hz hb.u_lt, ← hf.size 0 sp.v hz hb.v_lt, ← hf.size sp.u sp.v hb.u_lt hb.v_lt,
    pairBadP_false hf.shift hf.srg n0u, pairBadP_false hf.shift hf.srg n0v, Bool.false_or,
    Bool.false_or, List.all_eq_true] at h
  have h1 := h _ hmem
  rw [pairBadP_false hf.shift hf.srg nuv, triBadP_false hf.shift hf.srg n0u n0v nuv, Bool.false_or,
    Bool.false_or] at h1
  have h2 := refuteT_actual K hf hb hrot hTU hTV sp.others [] hgood (by simp)
  have h3 : refuteT sp (actCore sp H) TU TV sp.others [] = true := h1
  rw [h2] at h3
  exact absurd h3 (by decide)

omit K in
/-- **Soundness of the search.**  The leaf that contains the actual core of a graph in standard
form is not refuted. -/
theorem leafK_false (hf : StdFits sp H) (hb : Base sp)
    (hgood : goodOthers sp.u sp.v sp.others = true)
    (hrot : ∀ j, Other sp j → bm H (fin8 0) (fin8 j) ∈ rotMin3L) {TU TV : KTab}
    (hTU : TabGood sp H sp.u TU) (hTV : TabGood sp H sp.v TV) {Duvs : List ℕ}
    (hmem : bm H (fin8 sp.u) (fin8 sp.v) ∈ Duvs) :
    leafK sp (bm H (fin8 0) (fin8 0)) (bm H (fin8 0) (fin8 sp.u)) (bm H (fin8 0) (fin8 sp.v))
      (bm H (fin8 sp.u) (fin8 sp.u)) (bm H (fin8 sp.v) (fin8 sp.v)) Duvs TU TV = false := by
  have : Fact (Nat.Prime 67) := ⟨by decide⟩
  exact leafK_false_aux (ZMod 67) hf hb hgood hrot hTU hTV hmem

end Sound

end SRG88O5O11
