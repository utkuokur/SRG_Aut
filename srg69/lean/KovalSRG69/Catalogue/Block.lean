import KovalSRG69.Catalogue.InvRow
import Mathlib.Data.List.GetD

/-!
# The end-block test

After a prefix `b_0, …, b_{j-1}` of the stabilizer chain, the pointwise stabilizer `H_j` of the prefix is bounded by
a search (the block test).  An automorphism `g ∈ H_j` is determined by the tuple `(g b_j, …, g b_{n-1})`
(the base spans `ℚ^n`), and this tuple is a leaf of the search tree (`leaves`) whose candidates at level `k` are the
vectors `u` of norm `β_kk` (an invariant level, `InvRow.lean`) with `⟨u, b_l⟩ = β_kl` for `l < j` (`fixCands`),
`⟨u, u_l⟩ = β_kl` for `j ≤ l < k`, which pass the integrality tests `d ∣ ∑_{l<j} c_l b_l + ∑_{j≤l≤k} c_l u_l` (valid
tests: `d ∣ ∑_{l≤k} c_l b_l`; `stepOK`).  So `|H_j|` is at most the number of leaves (`card_stab_le`), and
`|Aut| ≤ ∏_{i<j} N_i · #leaves` (`card_aut_le_block`).
-/

namespace KovalSRG69.Catalogue

open Finset

/-- The stabilizer chain bound up to level `j`, with a bound `L` of the pointwise stabilizer of `b_0, …, b_{j-1}`. -/
theorem card_le_of_chain_stab {G : Type*} [Group G] {V : Type*} [MulAction G V] (b : ℕ → V) (j : ℕ)
    (C : ℕ → Set V) (hC : ∀ i < j, ∀ g ∈ stabUpTo (G := G) b i, g • b i ∈ C i) (hfin : ∀ i < j, (C i).Finite)
    (L : ℕ) (hL : Nat.card (stabUpTo (G := G) b j) ≤ L) :
    Nat.card G ≤ (∏ i ∈ range j, (C i).ncard) * L := by
  have key : ∀ d i, i + d = j → Nat.card (stabUpTo (G := G) b i) ≤ (∏ k ∈ Ico i j, (C k).ncard) * L := by
    intro d
    induction d with
    | zero => intro i hi; subst hi; simpa using hL
    | succ d ih =>
      intro i hi
      have him : i < j := by omega
      rw [card_stabUpTo_succ b i, prod_eq_prod_Ico_succ_bot him]
      have horb : MulAction.orbit (stabUpTo (G := G) b i) (b i) ⊆ C i := by
        rintro _ ⟨h, rfl⟩
        exact hC i him (h : G) h.2
      have hle : (MulAction.orbit (stabUpTo (G := G) b i) (b i)).ncard ≤ (C i).ncard :=
        Set.ncard_le_ncard horb (hfin i him)
      calc Nat.card (stabUpTo (G := G) b (i + 1)) * (MulAction.orbit (stabUpTo (G := G) b i) (b i)).ncard
          ≤ ((∏ k ∈ Ico (i + 1) j, (C k).ncard) * L) * (C i).ncard := Nat.mul_le_mul (ih (i + 1) (by omega)) hle
        _ = (C i).ncard * (∏ k ∈ Ico (i + 1) j, (C k).ncard) * L := by ring
  have h := key j 0 (by omega)
  have htop : stabUpTo (G := G) b 0 = ⊤ := by ext g; simp [mem_stabUpTo]
  rw [htop, Subgroup.card_top, ← range_eq_Ico] at h
  exact h

/-- The certificate of the block test of a row. -/
structure BlkData where
  /-- the first level of the block -/
  j : ℕ
  /-- per level `k ≥ j`: the invariant level of the norm of `b_k` -/
  lvs : List ℕ
  /-- per level `k ≥ j`: integrality tests `(c_0, …, c_k; d)` -/
  ints : List (List (List ℤ × ℕ))

namespace BlkData

variable (B : BlkData) (R : RowData)

/-- The invariant level of the norm of `b_k`. -/
def lvAt (k : ℕ) : ℕ := B.lvs.getD (k - B.j) 0

/-- The integrality tests of level `k`. -/
def intsAt (k : ℕ) : List (List ℤ × ℕ) := B.ints.getD (k - B.j) []

/-- `∑_l c_l (x_l)_a` for the packed vectors `Xs = (x_l)`. -/
def tupSum (cs : List ℤ) (Xs : List ℕ) (a : ℕ) : ℤ :=
  (List.zipWith (fun c X => Int.mul c ((R.candVec X).getD a 0)) cs Xs).sum

/-- The candidates of level `k`: the vectors of the invariant level of the norm of `b_k` with the inner products of
`b_k` with `b_0, …, b_{j-1}`. -/
def fixCands (k : ℕ) : List ℕ :=
  (R.invXs (B.lvAt k)).filter fun X => (List.range B.j).all fun l => R.condOK k l X (R.fieldOf R.ONESv X)

/-- A candidate `X` of level `k` after the tuple `tup = (u_j, …, u_{k-1})`: the inner products with the tuple and
the integrality tests. -/
def stepOK (k : ℕ) (tup : List ℕ) (X : ℕ) : Bool :=
  (List.range tup.length).all (fun l => R.bfIs (tup.getD l 0) (R.betaF k (B.j + l)) X) &&
    (B.intsAt k).all fun t => (List.range R.n).all fun a =>
      decide ((t.2 : ℤ) ∣ Int.add (dotN B.j t.1 (col R.base a)) (tupSum R (t.1.drop B.j) (tup ++ [X]) a))

/-- The leaves of the search below the tuple `tup` of level `k`, with `m` levels to go. -/
def leaves : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, tup => [tup]
  | m + 1, k, tup => ((B.fixCands R k).filter (B.stepOK R k tup)).flatMap fun X => leaves m (k + 1) (tup ++ [X])

/-- The checks of the block data: the invariant levels have the norms of the `b_k`, the integrality tests are valid
for the base. -/
def headB : Bool :=
  decide (B.j ≤ R.n) && Nat.beq B.lvs.length (R.n - B.j) &&
    (List.range' B.j (R.n - B.j)).all fun k => decide (B.lvAt k < R.invs.length) &&
      decide (((R.invAt (B.lvAt k)).1 : ℤ) = R.betaF k k) &&
      (B.intsAt k).all fun t => decide (0 < t.2) &&
        (List.range R.n).all fun a => decide ((t.2 : ℤ) ∣ dotN (k + 1) t.1 (col R.base a))

/-! ### The tuple of an automorphism -/

open Classical in
/-- The packed vector of `v` in the invariant level `vi`, if it is there. -/
noncomputable def imgX (vi : ℕ) (v : Fin R.n → ℤ) : ℕ :=
  if h : ∃ X ∈ R.invXs vi, R.dec X = v then Classical.choose h else 0

/-- The tuple `(g b_j, …, g b_{j+m-1})` of an automorphism `g`, as packed vectors of the invariant levels. -/
noncomputable def tupOf (g : autGroup R.G) (m : ℕ) : List ℕ :=
  (List.range m).map fun l => imgX R (B.lvAt (B.j + l)) (g • R.b (B.j + l))

variable {B R}

variable {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
  {ncounts : List (List ℕ)}

theorem headB_spec (h : B.headB R = true) :
    B.j ≤ R.n ∧ B.lvs.length = R.n - B.j ∧ ∀ k, B.j ≤ k → k < R.n → B.lvAt k < R.invs.length ∧
      ((R.invAt (B.lvAt k)).1 : ℤ) = R.beta k k ∧ ∀ t ∈ B.intsAt k,
        ∀ a : Fin R.n, (t.2 : ℤ) ∣ ∑ l ∈ range (k + 1), t.1.getD l 0 * lget R.base l a := by
  simp only [headB, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true, List.mem_range'_1,
    List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun k hk1 hk2 => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3 k ⟨hk1, by omega⟩
  refine ⟨h4, by rw [← RowData.betaF_eq]; exact h5, fun t ht a => ?_⟩
  rw [← RowData.dotN_col]
  exact (h6 t ht).2 a a.2

/-- The vectors of the norm of an invariant level are its candidates. -/
theorem mem_level (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) {vi : ℕ}
    (hvi : vi < R.invs.length) {v : Fin R.n → ℤ} (hv : Q R.G v = (R.invAt vi).1) : ∃ X ∈ R.invXs vi, R.dec X = v := by
  classical
  have h := RowData.ncard_level hrow hinv vi hvi (fun x => x = v)
  have h1 : {x : Fin R.n → ℤ | Q R.G x = ((R.invAt vi).1 : ℤ) ∧ x = v} = {v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hv, rfl⟩
  rw [h1, Set.ncard_singleton] at h
  obtain ⟨X, hX⟩ := List.exists_mem_of_length_pos (by omega : 0 < ((R.invXs vi).filter
    fun X => decide (R.dec X = v)).length)
  rw [List.mem_filter, decide_eq_true_eq] at hX
  exact ⟨X, hX⟩

theorem level_cand (hinv : R.InvOK front ncounts) {vi : ℕ} (hvi : vi < R.invs.length) {X : ℕ}
    (hX : X ∈ R.invXs vi) : R.candP (R.invAt vi).1 0 X = true := by
  have hok := hinv.hinv _ (RowData.invAt_mem hvi)
  simp only [RowData.invOK, Bool.and_eq_true, List.all_eq_true] at hok
  exact hok.2 X hX

theorem condOK_cand (hrow : R.RowOK front lcounts kcounts) {q X : ℕ} (hX : R.candP q 0 X = true) (k l : ℕ)
    (hl : l < R.n) : R.condOK k l X (R.fieldOf R.ONESv X) = true ↔ Bf R.G (R.dec X) (R.b l) = R.beta k l := by
  obtain ⟨hin, hpk, -⟩ := RowData.candP_spec hrow.hs hrow.hg hrow.hO hrow.hZ q 0 X (Nat.zero_le _) hX
  have := RowData.condOK_iff hrow.hs (R.toSetup.unpack X) hin k l hl
  rw [hpk, ← hrow.hO] at this
  exact this

theorem imgX_spec {vi : ℕ} {v : Fin R.n → ℤ} (h : ∃ X ∈ R.invXs vi, R.dec X = v) :
    imgX R vi v ∈ R.invXs vi ∧ R.dec (imgX R vi v) = v := by
  unfold imgX
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem tupOf_length (g : autGroup R.G) (m : ℕ) : (B.tupOf R g m).length = m := by simp [tupOf]

theorem tupOf_succ (g : autGroup R.G) (m : ℕ) :
    B.tupOf R g (m + 1) = B.tupOf R g m ++ [imgX R (B.lvAt (B.j + m)) (g • R.b (B.j + m))] := by
  simp [tupOf, List.range_succ]

theorem tupOf_getD (g : autGroup R.G) {m l : ℕ} (hl : l < m) :
    (B.tupOf R g m).getD l 0 = imgX R (B.lvAt (B.j + l)) (g • R.b (B.j + l)) := by
  rw [List.getD_eq_getElem _ _ (by rw [tupOf_length]; exact hl)]
  simp [tupOf]

/-- The vector `g b_k` of level `k ≥ j` lies in the invariant level of the norm of `b_k`. -/
theorem img_mem (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hB : B.headB R = true)
    (g : autGroup R.G) {k : ℕ} (hk1 : B.j ≤ k) (hk2 : k < R.n) :
    imgX R (B.lvAt k) (g • R.b k) ∈ R.invXs (B.lvAt k) ∧ R.dec (imgX R (B.lvAt k) (g • R.b k)) = g • R.b k := by
  obtain ⟨hlv, hq, -⟩ := (headB_spec hB).2.2 k hk1 hk2
  refine imgX_spec (mem_level hrow hinv hlv ?_)
  rw [aut_Q, hq, RowData.beta_eq hrow.hs k k hk2]
  rfl

/-- `tupSum` is the sum of the coefficients times the decoded vectors. -/
theorem tupSum_eq (cs : List ℤ) (Xs : List ℕ) (a : Fin R.n) :
    tupSum R cs Xs a = ∑ l ∈ range Xs.length, cs.getD l 0 * R.dec (Xs.getD l 0) a := by
  induction Xs generalizing cs with
  | nil => simp [tupSum]
  | cons X Xs ih =>
    cases cs with
    | nil => simp [tupSum]
    | cons c cs =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [tupSum, List.zipWith_cons_cons, List.sum_cons, List.getD_cons_succ, List.getD_cons_zero]
      rw [← tupSum, ih cs, add_comm]
      congr 1
      rw [RowData.candVec_getD X a a.2]
      rfl

/-- **The integrality tests of the image of the base.** -/
theorem int_smul (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hB : B.headB R = true)
    (g : autGroup R.G) (hg : g ∈ stabUpTo (G := autGroup R.G) R.b B.j) {k : ℕ} (hk1 : B.j ≤ k) (hk2 : k < R.n)
    {t : List ℤ × ℕ} (ht : t ∈ B.intsAt k) (a : Fin R.n) :
    (t.2 : ℤ) ∣ Int.add (dotN B.j t.1 (col R.base a)) (tupSum R (t.1.drop B.j) (B.tupOf R g (k + 1 - B.j)) a) := by
  obtain ⟨hj, -, hk⟩ := headB_spec hB
  have hdiv := (hk k hk1 hk2).2.2 t ht
  set A := ((g : GL (Fin R.n) ℤ) : Matrix (Fin R.n) (Fin R.n) ℤ)
  set s : Fin R.n → ℤ := ∑ l ∈ range (k + 1), t.1.getD l 0 • R.b l with hsdef
  have hsa : ∀ a, s a = ∑ l ∈ range (k + 1), t.1.getD l 0 * lget R.base l a := fun a => by
    simp [hsdef, Finset.sum_apply, RowData.b]
  set y : Fin R.n → ℤ := fun a => s a / t.2 with hy
  have hsy : s = (t.2 : ℤ) • y := by
    funext a; simp only [hy, Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (by rw [hsa]; exact hdiv a)).symm
  -- the image of `s`
  have hAs : ∀ a, (Matrix.mulVec A s) a = dotN B.j t.1 (col R.base a) +
      tupSum R (t.1.drop B.j) (B.tupOf R g (k + 1 - B.j)) a := fun a => by
    have hsplit := Finset.sum_range_add (fun l => (Matrix.mulVec A (t.1.getD l 0 • R.b l)) a) B.j (k + 1 - B.j)
    rw [Nat.add_sub_cancel' (by omega : B.j ≤ k + 1)] at hsplit
    rw [tupSum_eq, tupOf_length, RowData.dotN_col, hsdef, Matrix.mulVec_sum, Finset.sum_apply, hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Matrix.mulVec_smul, ← aut_smul_def, hg l (Finset.mem_range.1 hl)]
      simp [RowData.b]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      have hdr : (t.1.drop B.j).getD l 0 = t.1.getD (B.j + l) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      rw [Matrix.mulVec_smul, ← aut_smul_def, tupOf_getD g hl', (img_mem hrow hinv hB g (by omega) (by omega)).2, hdr]
      simp only [Pi.smul_apply, smul_eq_mul]
  rw [show Int.add (dotN B.j t.1 (col R.base a)) (tupSum R (t.1.drop B.j) (B.tupOf R g (k + 1 - B.j)) a) =
    dotN B.j t.1 (col R.base a) + tupSum R (t.1.drop B.j) (B.tupOf R g (k + 1 - B.j)) a from rfl, ← hAs a, hsy,
    Matrix.mulVec_smul]
  exact Dvd.intro _ rfl

/-- **The tuple of an automorphism of `H_j` is a leaf of the search.** -/
theorem tup_mem_leaves (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hB : B.headB R = true)
    (g : autGroup R.G) (hg : g ∈ stabUpTo (G := autGroup R.G) R.b B.j) :
    ∀ m k, k + m = R.n → B.j ≤ k → B.tupOf R g (R.n - B.j) ∈ B.leaves R m k (B.tupOf R g (k - B.j))
  | 0, k, h1, _ => by
    obtain rfl : k = R.n := by omega
    simp [leaves]
  | m + 1, k, h1, h2 => by
    have hk : k < R.n := by omega
    have hkj : B.j + (k - B.j) = k := by omega
    obtain ⟨hXm, hXd⟩ := img_mem hrow hinv hB g h2 hk
    obtain ⟨hlvk, -, -⟩ := (headB_spec hB).2.2 k h2 hk
    set X := imgX R (B.lvAt k) (g • R.b k) with hX
    have hsucc : B.tupOf R g (k + 1 - B.j) = B.tupOf R g (k - B.j) ++ [X] := by
      rw [show k + 1 - B.j = k - B.j + 1 by omega, tupOf_succ, hkj]
    have ih := tup_mem_leaves hrow hinv hB g hg m (k + 1) (by omega) (by omega)
    rw [hsucc] at ih
    rw [leaves, List.mem_flatMap]
    refine ⟨X, List.mem_filter.2 ⟨?_, ?_⟩, ih⟩
    · have hc := level_cand hinv hlvk hXm
      refine List.mem_filter.2 ⟨hXm, List.all_eq_true.2 fun l hl => ?_⟩
      have hl' := List.mem_range.1 hl
      rw [condOK_cand hrow hc k l (by omega), hXd, ← hg l hl', aut_Bf, RowData.beta_eq hrow.hs k l (by omega)]
    · simp only [stepOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨fun l hl => ?_, fun t ht a ha => ?_⟩
      · rw [tupOf_length] at hl
        have hjl : B.j + l < R.n := by omega
        obtain ⟨hYm, hYd⟩ := img_mem hrow hinv hB g (k := B.j + l) (by omega) hjl
        obtain ⟨hlvl, -, -⟩ := (headB_spec hB).2.2 (B.j + l) (by omega) hjl
        have hY := RowData.candP_valid (level_cand hinv hlvl hYm)
        rw [tupOf_getD g hl, RowData.bfIs_iff hrow.hs hrow.hg hrow.hO hY.1 hY.2
          (RowData.candP_valid (level_cand hinv hlvk hXm)).1, hXd, hYd, aut_Bf, RowData.betaF_eq,
          RowData.beta_eq hrow.hs k (B.j + l) hjl]
      · have := int_smul hrow hinv hB g hg h2 hk ht ⟨a, ha⟩
        rw [hsucc] at this
        exact this

/-- **The pointwise stabilizer of `b_0, …, b_{j-1}` has at most as many elements as the search has leaves.** -/
theorem card_stab_le (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hB : B.headB R = true) :
    Nat.card (stabUpTo (G := autGroup R.G) R.b B.j) ≤ (B.leaves R (R.n - B.j) B.j []).length := by
  classical
  obtain ⟨hj, -, -⟩ := headB_spec hB
  have hmem : ∀ g ∈ stabUpTo (G := autGroup R.G) R.b B.j,
      B.tupOf R g (R.n - B.j) ∈ B.leaves R (R.n - B.j) B.j [] := fun g hg => by
    have := tup_mem_leaves hrow hinv hB g hg (R.n - B.j) B.j (by omega) le_rfl
    rwa [Nat.sub_self, show B.tupOf R g 0 = [] from rfl] at this
  let f : stabUpTo (G := autGroup R.G) R.b B.j → (B.leaves R (R.n - B.j) B.j []).toFinset :=
    fun g => ⟨B.tupOf R g.1 (R.n - B.j), List.mem_toFinset.2 (hmem g.1 g.2)⟩
  have hf : Function.Injective f := by
    intro g g' he
    have ht : B.tupOf R g.1 (R.n - B.j) = B.tupOf R g'.1 (R.n - B.j) := congrArg Subtype.val he
    have himg : ∀ i < R.n, g.1 • R.b i = g'.1 • R.b i := by
      intro i hi
      by_cases hij : i < B.j
      · rw [g.2 i hij, g'.2 i hij]
      · have hl : i - B.j < R.n - B.j := by omega
        have e := congrArg (fun T => R.dec (T.getD (i - B.j) 0)) ht
        simp only [tupOf_getD _ hl] at e
        rw [show B.j + (i - B.j) = i by omega] at e
        rwa [(img_mem hrow hinv hB g.1 (by omega) hi).2, (img_mem hrow hinv hB g'.1 (by omega) hi).2] at e
    have h1 : (g.1⁻¹ * g'.1 : autGroup R.G) = 1 := by
      refine aut_eq_one_of_fix (Matrix.of fun a j => lget R.base j a) (Matrix.of fun i j => lget R.adjB i j) R.δ
        hrow.hb.δne ?_ _ fun i => ?_
      · ext i i'
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [hrow.hb.adj i i']; split_ifs <;> simp
      · show (g.1⁻¹ * g'.1) • R.b i = R.b i
        rw [mul_smul, ← himg i i.2, inv_smul_smul]
    exact Subtype.ext (inv_mul_eq_one.1 h1)
  calc Nat.card (stabUpTo (G := autGroup R.G) R.b B.j) ≤ Nat.card (B.leaves R (R.n - B.j) B.j []).toFinset :=
        Nat.card_le_card_of_injective f hf
    _ = (B.leaves R (R.n - B.j) B.j []).toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ _ := List.toFinset_card_le _

/-- **The bound on `|Aut G|` with the block test.** -/
theorem card_aut_le_block (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts)
    (hB : B.headB R = true) :
    Nat.card (autGroup R.G) ≤
      (∏ i ∈ range B.j, R.Nlev lcounts kcounts i) * (B.leaves R (R.n - B.j) B.j []).length := by
  obtain ⟨hj, -, -⟩ := headB_spec hB
  have hβ : ∀ i < R.n, 0 ≤ R.beta i i := fun i hi => by have := hrow.hb.betaPos i hi; omega
  have h := card_le_of_chain_stab (G := autGroup R.G) R.b B.j R.classOf
    (fun i hi g hg => ⟨RowData.smul_mem_keyClass hrow.hs hrow.hb i (by omega) _ g hg,
      RowData.smul_intOK hrow.hint i g hg⟩)
    (fun i hi => (RowData.ncard_linClass_le hrow.hs hrow.he i (by omega) (hβ i (by omega))).2.subset
      fun v (hv : v ∈ R.classOf i) => hv.1.1)
    _ (card_stab_le hrow hinv hB)
  exact h.trans (Nat.mul_le_mul_right _ (Finset.prod_le_prod fun i hi =>
    RowData.level_bound hrow i (by have := Finset.mem_range.1 hi; omega)))

end BlkData

end KovalSRG69.Catalogue
