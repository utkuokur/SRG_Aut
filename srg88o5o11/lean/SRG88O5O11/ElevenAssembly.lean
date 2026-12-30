import SRG88O5O11.KSound
import SRG88O5O11.ElevenOrdering

/-!
# No graph in standard form: the assembly for the kernel version of the search

* `scaleGraph`: multiplication of `ZMod 11` by a unit carries a graph in standard form to another
  one; it multiplies every block (`bm_scale`);
* `exists_normal`: among the graphs with the block sizes of `sp` there is one whose block `D 0 0`
  is a representative (`repsS0`), whose blocks `D 0 t` are least among their translates and in
  order for interchangeable orbits;
* `no_stdFits_K`: if every table passes `tabOKK` and every leaf passes `leafK`, there is no graph
  with the block sizes of `sp`;
* `noStandardGraph_of_kchecks`, `eleven_not_dvd_card_aut_of_kchecks`: the final statements, from
  the census and the checks of the two orbit matrices.
-/

namespace SRG88O5O11

open SRG88Check SRG88K Finset

/-! ### Multiplication by a unit of `ZMod 11` -/

/-- `(i, a) ↦ (i, m a)`. -/
def scaleEquiv (m m' : ZMod 11) (h : m * m' = 1) : Fin 8 × ZMod 11 ≃ Fin 8 × ZMod 11 where
  toFun p := (p.1, m * p.2)
  invFun p := (p.1, m' * p.2)
  left_inv p := by
    have h' : m' * m = 1 := by rw [mul_comm]; exact h
    simp [← mul_assoc, h']
  right_inv p := by simp [← mul_assoc, h]

section Scale

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] {sp : Spec}
  (m m' : ZMod 11) (h : m * m' = 1)

/-- The graph `H` with the second coordinate multiplied by `m`. -/
abbrev scaleGraph (H : SimpleGraph (Fin 8 × ZMod 11)) (m m' : ZMod 11) (h : m * m' = 1) :
    SimpleGraph (Fin 8 × ZMod 11) :=
  H.comap (scaleEquiv m m' h).toEmbedding

omit [DecidableRel H.Adj] in
theorem scaleGraph_adj (i j : Fin 8) (a b : ZMod 11) :
    (scaleGraph H m m' h).Adj (i, a) (j, b) ↔ H.Adj (i, m * a) (j, m * b) := Iff.rfl

instance scaleDec : DecidableRel (scaleGraph H m m' h).Adj :=
  fun a b => inferInstanceAs (Decidable (H.Adj (scaleEquiv m m' h a) (scaleEquiv m m' h b)))

omit [DecidableRel H.Adj] in
theorem shiftInvariant_scale (hH : ShiftInvariant H) : ShiftInvariant (scaleGraph H m m' h) := by
  intro i j a b c
  rw [scaleGraph_adj, scaleGraph_adj, mul_add, mul_add]
  exact hH i j (m * a) (m * b) (m * c)

theorem isSRGWith_scale (hsrg : H.IsSRGWith 88 27 6 9) :
    (scaleGraph H m m' h).IsSRGWith 88 27 6 9 :=
  GraphCert.isSRGWith_of_iso (SimpleGraph.Iso.comap (scaleEquiv m m' h) H).symm hsrg

theorem mem_blk_scale (i j : Fin 8) (d : ZMod 11) :
    d ∈ blk (scaleGraph H m m' h) i j ↔ m * d ∈ blk H i j := by
  rw [mem_blk, mem_blk, scaleGraph_adj, mul_zero]

theorem card_blk_scale (i j : Fin 8) :
    (blk (scaleGraph H m m' h) i j).card = (blk H i j).card := by
  have h' : m' * m = 1 := by rw [mul_comm]; exact h
  refine Finset.card_nbij' (fun d => m * d) (fun d => m' * d) ?_ ?_ ?_ ?_
  · intro d hd
    exact (mem_blk_scale m m' h i j d).1 hd
  · intro d hd
    refine (mem_blk_scale m m' h i j _).2 ?_
    rw [← mul_assoc, h, one_mul]
    exact hd
  · intro d _
    show m' * (m * d) = d
    rw [← mul_assoc, h', one_mul]
  · intro d _
    show m * (m' * d) = d
    rw [← mul_assoc, h, one_mul]

theorem StdFits.scale (hf : StdFits sp H) : StdFits sp (scaleGraph H m m' h) :=
  ⟨shiftInvariant_scale m m' h hf.shift, isSRGWith_scale m m' h hf.srg, fun x y hx hy => by
    rw [card_blk_scale]
    exact hf.size x y hx hy⟩

end Scale

/-- The mask of `{d : k d ∈ M}`. -/
def scaleMask (k M : ℕ) : ℕ := ofBitsN (fun d => M.testBit (k * d % 11)) 11

theorem bm_scale {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] (k k' : ℕ)
    (h : (k : ZMod 11) * (k' : ZMod 11) = 1) (i j : Fin 8) :
    bm (scaleGraph H k k' h) i j = scaleMask k (bm H i j) := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [bm, testBit_maskOf, scaleMask, testBit_ofBitsN, bm, testBit_maskOf]
  by_cases hd : d < 11
  · have hlt : k * d % 11 < 11 := Nat.mod_lt _ (by norm_num)
    simp only [hd, hlt, decide_true, Bool.true_and]
    congr 1
    rw [mem_blk_scale, ZMod.natCast_mod, Nat.cast_mul]
  · simp [hd]

/-- Every symmetric 6-set becomes a representative after multiplication by a unit. -/
theorem scale_reps : ∀ S ∈ symL 6, ∃ k ∈ List.range 11, ∃ k' ∈ List.range 11,
    k * k' % 11 = 1 ∧ scaleMask k S ∈ repsS0 := by
  decide +kernel

/-! ### The normal form -/

/-- In a class of graphs there is one with the least first row. -/
theorem exists_min_of (C : (H : SimpleGraph (Fin 8 × ZMod 11)) → DecidableRel H.Adj → Prop)
    (h : ∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (inst : DecidableRel H.Adj), C H inst) :
    ∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (inst : DecidableRel H.Adj), C H inst ∧
      ∀ (H' : SimpleGraph (Fin 8 × ZMod 11)) (inst' : DecidableRel H'.Adj), C H' inst' →
        @rowKey H inst ≤ @rowKey H' inst' := by
  let S : Set ℕ := {n | ∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (inst : DecidableRel H.Adj),
    C H inst ∧ @rowKey H inst = n}
  have hne : S.Nonempty := by
    obtain ⟨H, inst, hf⟩ := h
    exact ⟨_, H, inst, hf, rfl⟩
  obtain ⟨H, inst, hf, hk⟩ := Nat.sInf_mem hne
  refine ⟨H, inst, hf, fun H' inst' hf' => ?_⟩
  rw [hk]
  exact Nat.sInf_le ⟨H', inst', hf', rfl⟩

variable {sp : Spec}

/-- **The normal form.**  If a graph with the block sizes of `sp` exists, one exists whose block
`D 0 0` is a representative, whose blocks `D 0 t` are least among their translates, and in order
for interchangeable orbits. -/
theorem exists_normal (h00 : sp.q 0 0 = 6) (htw : twinOK sp = true)
    (h : ∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (_ : DecidableRel H.Adj), StdFits sp H) :
    ∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (_ : DecidableRel H.Adj), StdFits sp H ∧
      bm H (fin8 0) (fin8 0) ∈ repsS0 ∧
      (∀ t, 1 ≤ t → t ≤ 7 → ∀ c, c < 11 →
        bm H (fin8 0) (fin8 t) ≤ rot (bm H (fin8 0) (fin8 t)) c) ∧
      ∀ t, t < 8 → sp.twin[t]! = true → bm H (fin8 0) (fin8 (t - 1)) ≤ bm H (fin8 0) (fin8 t) := by
  obtain ⟨H0, inst0, hf0⟩ := h
  have hS : bm H0 (fin8 0) (fin8 0) ∈ symL 6 := by
    rw [← h00, ← hf0.size 0 0 (by norm_num) (by norm_num)]
    exact bm_mem_symL hf0.shift _
  obtain ⟨k, -, k', -, hkk, hrep⟩ := scale_reps _ hS
  have hmm : (k : ZMod 11) * (k' : ZMod 11) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hkk, Nat.cast_one]
  let C : (H : SimpleGraph (Fin 8 × ZMod 11)) → DecidableRel H.Adj → Prop :=
    fun H inst => @StdFits sp H inst ∧ @bm H inst (fin8 0) (fin8 0) ∈ repsS0
  have hC : ∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (inst : DecidableRel H.Adj), C H inst :=
    ⟨scaleGraph H0 k k' hmm, inferInstance, hf0.scale _ _ hmm, by
      rw [bm_scale]
      exact hrep⟩
  obtain ⟨H, inst, ⟨hf, hrepH⟩, hmin⟩ := exists_min_of C hC
  refine ⟨H, inst, hf, hrepH, fun t h1 h7 c hc => ?_, fun t ht htwin => ?_⟩
  · refine rot_min_of hf h1 h7 hc (hmin _ _ ⟨hf.rotate _, ?_⟩)
    rw [bm_rotate_zero hf h1 h7]
    exact hrepH
  · obtain ⟨ht2, -⟩ := twinOK_apply htw ht htwin
    refine twin_sorted_of hf htw ht htwin (hmin _ _ ⟨hf.swap htw ht htwin, ?_⟩)
    rw [bm_swap_row hf ht2 ht (by norm_num : 0 < 8)]
    have h0 : sw t 0 = 0 := by
      unfold sw
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h0]
    exact hrepH

/-! ### The search -/

/-- The second base orbit has the block sizes of the first. -/
def vLike (sp : Spec) : Bool :=
  decide (sp.q sp.v sp.v = sp.q sp.u sp.u) && decide (sp.q 0 sp.v = sp.q 0 sp.u) &&
    (List.range 8).all fun j => decide (sp.q sp.v j = sp.q sp.u j) || j == 0 || j == sp.u ||
      j == sp.v

theorem baseLike_v (hb : Base sp) (h : vLike sp = true) : BaseLike sp sp.v := by
  simp only [vLike, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hb.v_lt, hb.v_ne, fun j ho => Ne.symm ho.nev, h1, h2, fun j ho => ?_⟩
  rcases h3 j ho.lt with ((h | h) | h) | h
  · exact h
  · exact absurd h ho.ne0
  · exact absurd h ho.neu
  · exact absurd h ho.nev

theorem baseLike_u (hb : Base sp) : BaseLike sp sp.u :=
  ⟨hb.u_lt, hb.u_ne, fun _ ho => Ne.symm ho.neu, rfl, rfl, fun _ _ => rfl⟩

/-- **No graph with the block sizes of `sp`**, once every table and every leaf of the kernel
search has been checked.  `TAB S0 D S` is the table of `(S0, D, S)`; a task is `(S_u, S_v, list
of D_uv)`. -/
theorem no_stdFits_K (hb : Base sp) (hgood : goodOthers sp.u sp.v sp.others = true)
    (htw : twinOK sp = true) (hvl : vLike sp = true) (h00 : sp.q 0 0 = 6)
    (h0j : ∀ j, 1 ≤ j → j < 8 → sp.q 0 j = 3) (hvt : sp.twin[sp.v]! = true)
    (huv : sp.u = sp.v - 1) (TAB : ℕ → ℕ → ℕ → KTab) (tasks : List (ℕ × ℕ × List ℕ))
    (hcover : ∀ Su ∈ symL (sp.q sp.u sp.u), ∀ Sv ∈ symL (sp.q sp.v sp.v),
      ∀ Duv ∈ setsL (sp.q sp.u sp.v), ∃ t ∈ tasks, t.1 = Su ∧ t.2.1 = Sv ∧ Duv ∈ t.2.2)
    (hTab : ∀ S0 ∈ repsS0, ∀ D ∈ rotMin3L, ∀ S ∈ symL (sp.q sp.u sp.u),
      tabOKK sp S0 D S (TAB S0 D S) = true)
    (hLeaf : ∀ tr ∈ triplesK, ∀ t ∈ tasks,
      leafK sp tr.1 tr.2.1 tr.2.2 t.1 t.2.1 t.2.2 (TAB tr.1 tr.2.1 t.1) (TAB tr.1 tr.2.2 t.2.1) =
        true) :
    ¬∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (_ : DecidableRel H.Adj), StdFits sp H := by
  intro h
  obtain ⟨H, inst, hf, hrep, hrotmin, htwin⟩ := exists_normal h00 htw h
  have hz : (0 : ℕ) < 8 := by norm_num
  have hrot : ∀ j, 1 ≤ j → j < 8 → bm H (fin8 0) (fin8 j) ∈ rotMin3L := by
    intro j h1 h8
    rw [rotMin3L_eq]
    simp only [rotMinSetsOfSize, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    refine ⟨bm_lt _ _, ?_, by rw [popcount_bm, hf.size 0 j hz h8, h0j j h1 h8]⟩
    unfold isRotMin
    rw [List.all_eq_true]
    intro c hc
    exact decide_eq_true (hrotmin j h1 (by omega) c (List.mem_range.1 hc))
  have hrotO : ∀ j, Other sp j → bm H (fin8 0) (fin8 j) ∈ rotMin3L :=
    fun j ho => hrot j (Nat.pos_of_ne_zero ho.ne0) ho.lt
  have hDu := hrot sp.u (Nat.pos_of_ne_zero hb.u_ne) hb.u_lt
  have hDv := hrot sp.v (Nat.pos_of_ne_zero hb.v_ne) hb.v_lt
  have hle : bm H (fin8 0) (fin8 sp.u) ≤ bm H (fin8 0) (fin8 sp.v) := by
    have := htwin sp.v hb.v_lt hvt
    rwa [← huv] at this
  have hvl' := baseLike_v hb hvl
  have hSu : bm H (fin8 sp.u) (fin8 sp.u) ∈ symL (sp.q sp.u sp.u) := by
    rw [← hf.size sp.u sp.u hb.u_lt hb.u_lt]
    exact bm_mem_symL hf.shift _
  have hSv : bm H (fin8 sp.v) (fin8 sp.v) ∈ symL (sp.q sp.v sp.v) := by
    rw [← hf.size sp.v sp.v hb.v_lt hb.v_lt]
    exact bm_mem_symL hf.shift _
  have hSv' : bm H (fin8 sp.v) (fin8 sp.v) ∈ symL (sp.q sp.u sp.u) := by
    rw [← hvl'.qbb]
    exact hSv
  have hDuv : bm H (fin8 sp.u) (fin8 sp.v) ∈ setsL (sp.q sp.u sp.v) := by
    rw [← hf.size sp.u sp.v hb.u_lt hb.v_lt]
    exact bm_mem_setsL _ _
  have hTU := tabGood_of_tabOKK hf (baseLike_u hb) hrotO (hTab _ hrep _ hDu _ hSu)
  have hTV := tabGood_of_tabOKK hf hvl' hrotO (hTab _ hrep _ hDv _ hSv')
  obtain ⟨t, ht, e1, e2, hmem⟩ := hcover _ hSu _ hSv _ hDuv
  have htr : (bm H (fin8 0) (fin8 0), bm H (fin8 0) (fin8 sp.u), bm H (fin8 0) (fin8 sp.v)) ∈
      triplesK := by
    unfold triplesK
    simp only [List.mem_flatMap, List.mem_filterMap]
    exact ⟨_, hrep, _, hDu, _, hDv, by simp [hle]⟩
  have hl := hLeaf _ htr _ ht
  simp only [e1, e2] at hl
  rw [leafK_false hf hb hgood hrotO hTU hTV hmem] at hl
  exact absurd hl (by decide)

/-- The checks of the kernel search for one orbit matrix: tasks `(S_u, S_v, list of D_uv)` that
cover all cores, tables `TAB S0 D S` that pass `tabOKK`, and all leaves refuted. -/
def KChecks (sp : Spec) : Prop :=
  ∃ (tasks : List (ℕ × ℕ × List ℕ)) (TAB : ℕ → ℕ → ℕ → KTab),
    (∀ Su ∈ symL (sp.q sp.u sp.u), ∀ Sv ∈ symL (sp.q sp.v sp.v),
      ∀ Duv ∈ setsL (sp.q sp.u sp.v), ∃ t ∈ tasks, t.1 = Su ∧ t.2.1 = Sv ∧ Duv ∈ t.2.2) ∧
    (∀ S0 ∈ repsS0, ∀ D ∈ rotMin3L, ∀ S ∈ symL (sp.q sp.u sp.u),
      tabOKK sp S0 D S (TAB S0 D S) = true) ∧
    ∀ tr ∈ triplesK, ∀ t ∈ tasks,
      leafK sp tr.1 tr.2.1 tr.2.2 t.1 t.2.1 t.2.2 (TAB tr.1 tr.2.1 t.1) (TAB tr.1 tr.2.2 t.2.1) =
        true

theorem no_stdFits_of_kchecks (hb : Base sp) (hgood : goodOthers sp.u sp.v sp.others = true)
    (htw : twinOK sp = true) (hvl : vLike sp = true) (h00 : sp.q 0 0 = 6)
    (h0j : ∀ j, j < 8 → 1 ≤ j → sp.q 0 j = 3) (hvt : sp.twin[sp.v]! = true)
    (huv : sp.u = sp.v - 1) (h : KChecks sp) :
    ¬∃ (H : SimpleGraph (Fin 8 × ZMod 11)) (_ : DecidableRel H.Adj), StdFits sp H := by
  obtain ⟨tasks, TAB, hcover, hTab, hLeaf⟩ := h
  exact no_stdFits_K hb hgood htw hvl h00 (fun j h1 h8 => h0j j h8 h1) hvt huv TAB tasks hcover hTab
    hLeaf

theorem base1K : Base spec1K := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **No graph in standard form**, given the census and the kernel search for the two orbit
matrices. -/
theorem noStandardGraph_of_kchecks (hc : censusOK = true) (h1 : KChecks spec1K)
    (h3 : KChecks spec3) : NoStandardGraph := by
  intro H inst hH hsrg
  obtain ⟨π, hfirst, hkey⟩ := exists_perm_ordering fun x y => (blk H x y).card
  have hG : ShiftInvariant (relabelGraph H π 0) := shiftInvariant_relabel hH π 0
  have hsrgG : (relabelGraph H π 0).IsSRGWith 88 27 6 9 := isSRGWith_relabel hsrg π 0
  have hq : ∀ a b, qf (relabelGraph H π 0) a b = (blk H (π (fin8 a)) (π (fin8 b))).card :=
    fun a b => card_blk_relabel hH π 0 _ _
  have hom : OrbitMatrix (qf (relabelGraph H π 0)) := by
    refine orbitMatrix_of hG hsrgG ?_ ?_
    · intro t _ _
      rw [hq, hq]
      exact hfirst (fin8 t)
    · intro t h2 h8
      rw [hq, hq, hq, hq, fin8_eq_succ (by omega : 1 ≤ t - 1) (by omega),
        fin8_eq_succ (by omega : 1 ≤ t) h8]
      exact hkey _ _ (by
        show t - 1 - 1 ≤ t - 1
        omega)
  obtain ⟨p, hp | hp⟩ := census_sound hc hom (trace_of hG hsrgG)
  · refine no_stdFits_of_kchecks base1K (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h1 ⟨relabelGraph (relabelGraph H π 0) p 0, inferInstance, ?_⟩
    refine ⟨shiftInvariant_relabel hG p 0, isSRGWith_relabel hsrgG p 0, fun x y hx hy => ?_⟩
    have h := hp (fin8 x) (fin8 y)
    rw [val_fin8 hx, val_fin8 hy] at h
    show _ = spec1.q x y
    rw [card_blk_relabel hG, ← h]
    unfold qf
    rw [fin8_val, fin8_val]
  · refine no_stdFits_of_kchecks base3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h3 ⟨relabelGraph (relabelGraph H π 0) p 0, inferInstance, ?_⟩
    refine ⟨shiftInvariant_relabel hG p 0, isSRGWith_relabel hsrgG p 0, fun x y hx hy => ?_⟩
    have h := hp (fin8 x) (fin8 y)
    rw [val_fin8 hx, val_fin8 hy] at h
    rw [card_blk_relabel hG, ← h]
    unfold qf
    rw [fin8_val, fin8_val]

/-- **The prime 11**, given the census and the kernel search for the two orbit matrices. -/
theorem eleven_not_dvd_card_aut_of_kchecks (hc : censusOK = true) (h1 : KChecks spec1K)
    (h3 : KChecks spec3) {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj] (hG : IsSRG88 G) :
    ¬ 11 ∣ Nat.card (G ≃g G) :=
  eleven_not_dvd_card_aut_of_noStandardGraph (noStandardGraph_of_kchecks hc h1 h3) hG

end SRG88O5O11
