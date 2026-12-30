import KovalSRG69.Catalogue.InvRow
import Mathlib.Data.List.GetD

/-!
# The root-component filter

The roots (the vectors of norm 2) of a row are the candidates of an invariant level `rlev` (`InvRow.lean`: they are
exactly the vectors of norm 2, without repetitions).  A colouring certificate `C : ColData` gives for each root its
component, its parent in a spanning tree of the component and its depth there, the tree root of each component and
a colour of each component.  The kernel checks (`ColData.Facts`):

* roots of different components are orthogonal (`orthFirst`, in blocks of roots);
* a root of depth `0` is the tree root of its component; a root of depth `> 0` has a nonzero inner product with its
  parent, which lies in the same component and has depth one less (`headB`, `treeB`);
* two components of different colours have different sizes, or differ in a profile fact `(a, j, t, k, N)`: `N`
  vectors `w` of the invariant level `j` have exactly `k` roots `x` of the component `a` with `⟨w, x⟩ = t`
  (`sepB`, `factB`).

So the components are the connected components of the graph on the roots (edges: nonzero inner product), and every
automorphism maps a component onto a component (`comp_smul`) of the same size and the same profile facts
(`profCnt_smul`), hence of the same colour (`col_smul`).  At a colour level `i` (`levels`: `i`, the colour of
`b_i`, the roots of the candidates), an automorphism maps `b_i` to a root of the colour of `b_i` (`smul_colIn`), so
only candidates of this colour are counted (`NlevC`, `level_boundC`, `card_aut_le_colour`).  Lookups by index in the
lists of roots go through blocks of 32 entries (`chunkF`, `getC`): the kernel needs about `t / 32 + 32` steps for
entry `t` instead of `t` (row 659, 720 roots: 2.7 GB instead of 9.9 GB for the colour levels).
-/

namespace KovalSRG69.Catalogue

open Finset

/-- The certificate of the root-component filter of a row. -/
structure ColData where
  /-- the invariant level of the roots (norm 2) -/
  rlev : ℕ
  /-- per root, in the order of the invariant level: its component, its parent and its depth in the spanning tree
  of the component -/
  roots : List (ℕ × ℕ × ℕ)
  /-- the tree root of each component -/
  top : List ℕ
  /-- the colour of each component -/
  col : List ℕ
  /-- profile facts `(a, j, t, k, N)`: `N` vectors `w` of the invariant level `j` have exactly `k` roots `x` of the
  component `a` with `⟨w, x⟩ = t` -/
  facts : List (ℕ × ℕ × ℤ × ℕ × ℕ) := []
  /-- the colour levels `(i, colour, roots)`: the candidates of the refined level `i` are the roots with these
  indices (the first is `b_i`), and `b_i` has this colour -/
  levels : List (ℕ × ℕ × List ℕ)

/-- The list `l` in `f` blocks of `m` entries (the last ones possibly shorter or empty). -/
def chunkF {α : Type*} (m : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | f + 1, l => l.take m :: chunkF m f (l.drop m)

/-- Entry `t` of a list in blocks of `m` entries: the kernel looks up a block and then an entry, about
`t / m + m` steps instead of `t`. -/
def getC {α : Type*} (m : ℕ) (cs : List (List α)) (t : ℕ) (d : α) : α := (cs.getD (t / m) []).getD (t % m) d

theorem getC_chunkF {α : Type*} {m : ℕ} (hm : 0 < m) (d : α) :
    ∀ (f : ℕ) (l : List α), l.length ≤ f * m → ∀ t, getC m (chunkF m f l) t d = l.getD t d
  | 0, l, hl, t => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp [getC, chunkF]
  | f + 1, l, hl, t => by
    unfold getC
    by_cases ht : t < m
    · rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, chunkF, List.getD_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt ht, ← List.getD_eq_getElem?_getD]
    · have h1 := Nat.div_eq_sub_div hm (Nat.le_of_not_lt ht)
      have h2 := Nat.mod_eq_sub_mod (Nat.le_of_not_lt ht)
      have ih := getC_chunkF hm d f (l.drop m) (by rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega) (t - m)
      unfold getC at ih
      rw [h1, h2, chunkF, List.getD_cons_succ, ih, List.getD_eq_getElem?_getD, List.getElem?_drop,
        Nat.add_sub_cancel' (Nat.le_of_not_lt ht), ← List.getD_eq_getElem?_getD]

theorem length_le_chunks (L : ℕ) : L ≤ (L / 32 + 1) * 32 := by
  have := Nat.div_add_mod L 32
  have := Nat.mod_lt L (by decide : 0 < 32)
  omega

namespace ColData

variable (C : ColData) (R : RowData)

/-- The number of roots. -/
abbrev nR : ℕ := (R.invXs C.rlev).length

/-- The packed root `t` (looked up in blocks of 32). -/
def rX (t : ℕ) : ℕ := getC 32 (chunkF 32 ((R.invXs C.rlev).length / 32 + 1) (R.invXs C.rlev)) t 0

/-- The root `t`. -/
abbrev rV (t : ℕ) : Fin R.n → ℤ := R.dec (C.rX R t)

/-- The entry of root `t` (looked up in blocks of 32). -/
def entry (t : ℕ) : ℕ × ℕ × ℕ := getC 32 (chunkF 32 (C.roots.length / 32 + 1) C.roots) t (0, 0, 0)

/-- The component of root `t`. -/
def cmp (t : ℕ) : ℕ := (C.entry t).1

/-- The parent of root `t`. -/
def par (t : ℕ) : ℕ := (C.entry t).2.1

/-- The depth of root `t`. -/
def dep (t : ℕ) : ℕ := (C.entry t).2.2

/-- The number of components. -/
abbrev nC : ℕ := C.top.length

/-- The tree root of component `a`. -/
def topOf (a : ℕ) : ℕ := C.top.getD a 0

/-- The colour of component `a`. -/
def colOf (a : ℕ) : ℕ := C.col.getD a 0

/-- The packed roots with their components. -/
def rootsC : List (ℕ × ℕ) := (R.invXs C.rlev).zip (C.roots.map Prod.fst)

/-- The packed roots of component `a`. -/
def compXs (a : ℕ) : List ℕ := ((C.rootsC R).filter fun p => Nat.beq p.2 a).map Prod.fst

/-- The size of component `a`. -/
def size (a : ℕ) : ℕ := (C.compXs R a).length

/-! ### The checks -/

/-- The checks of the lists: the roots have norm 2, one entry per root, the tree roots and the parents. -/
def headB : Bool :=
  decide (C.rlev < R.invs.length) && Nat.beq (R.invAt C.rlev).1 2 && Nat.beq C.roots.length (C.nR R) &&
    Nat.beq C.col.length C.nC &&
    (List.range C.nC).all (fun a => decide (C.topOf a < C.nR R) && Nat.beq (C.cmp (C.topOf a)) a) &&
    (List.range (C.nR R)).all fun t => decide (C.cmp t < C.nC) &&
      if C.dep t = 0 then Nat.beq (C.topOf (C.cmp t)) t
      else decide (C.par t < C.nR R) && Nat.beq (C.cmp (C.par t)) (C.cmp t) &&
        Nat.beq (C.dep (C.par t) + 1) (C.dep t)

/-- The tree edges: a root of depth `> 0` and its parent have a nonzero inner product. -/
def treeB : Bool :=
  (List.range (C.nR R)).all fun t => Nat.beq (C.dep t) 0 || !R.bfIs (C.rX R t) 0 (C.rX R (C.par t))

/-- Each of the first `m` packed roots (with components) is orthogonal to the later roots of other components. -/
def orthFirst : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, p :: ps => ps.all (fun q => Nat.beq q.2 p.2 || R.bfIs p.1 0 q.1) && orthFirst m ps

/-- The orthogonality check of the roots `t ∈ [a, a + m)`. -/
def orthB (a m : ℕ) : Bool := orthFirst R m ((C.rootsC R).drop a)

/-- The number of vectors `w` of the invariant level `j` with exactly `k` roots `x` of component `a` with
`⟨w, x⟩ = tv`. -/
def factVal (a j : ℕ) (tv : ℤ) (k : ℕ) : ℕ :=
  (R.invXs j).countP fun Xw => Nat.beq ((C.compXs R a).countP fun X => R.bfIs X tv Xw) k

/-- The check of a profile fact. -/
def factB (f : ℕ × ℕ × ℤ × ℕ × ℕ) : Bool :=
  decide (f.2.1 < R.invs.length) && Nat.beq (C.factVal R f.1 f.2.1 f.2.2.1 f.2.2.2.1) f.2.2.2.2

/-- The components `a` and `b` are told apart: by their sizes, or by two profile facts with the same `(j, t, k)`
and different counts. -/
def sepAB (a b : ℕ) : Bool :=
  !(Nat.beq (C.size R a) (C.size R b)) ||
    C.facts.any fun f => Nat.beq f.1 a && C.facts.any fun f' => Nat.beq f'.1 b && Nat.beq f'.2.1 f.2.1 &&
      decide (f'.2.2.1 = f.2.2.1) && Nat.beq f'.2.2.2.1 f.2.2.2.1 && !(Nat.beq f'.2.2.2.2 f.2.2.2.2)

/-- Components of different colours are told apart. -/
def sepB : Bool :=
  (List.range C.nC).all fun a => (List.range C.nC).all fun b => Nat.beq (C.colOf a) (C.colOf b) || C.sepAB R a b

/-- The colour level of level `i`, if there is one: the colour of `b_i` and the roots of the candidates. -/
def colAt (i : ℕ) : Option (ℕ × List ℕ) := (C.levels.find? fun e => Nat.beq e.1 i).map Prod.snd

/-- The packed candidates of the refined level `ri`. -/
def candsAt (ri : ℕ) : List ℕ := (R.refines.getD ri (0, [], [])).2.1

/-- The check of a colour level: level `i` is refined, its candidates are the given roots, the first (`b_i`) has
the given colour. -/
def levOK (e : ℕ × ℕ × List ℕ) : Bool :=
  match R.refIdx e.1 with
  | none => false
  | some ri => Nat.beq e.2.2.length (candsAt R ri).length && decide (e.2.2 ≠ []) &&
      (e.2.2.zip (candsAt R ri)).all (fun p => decide (p.1 < C.nR R) && Nat.beq (C.rX R p.1) p.2) &&
      Nat.beq (C.colOf (C.cmp (e.2.2.getD 0 0))) e.2.1

/-- All the facts which the colour checks of a row give. -/
structure Facts : Prop where
  head : C.headB R = true
  tree : C.treeB R = true
  orth : ∀ t s, t < s → s < C.nR R → C.cmp s ≠ C.cmp t → R.bfIs (C.rX R t) 0 (C.rX R s) = true
  sep : C.sepB R = true
  facts : C.facts.all (C.factB R) = true
  lev : C.levels.all (C.levOK R) = true

/-! ### The bound with the colour filter -/

/-- The bound of level `i`: at a colour level, the candidates which pass the key and integrality tests and have
the colour of `b_i`. -/
def NlevC (lcounts : List (List ℕ)) (kcounts : List (List (List (List ℕ)))) (i : ℕ) : ℕ :=
  match C.colAt i, R.refIdx i with
  | some e, some ri =>
    (List.zipWith (fun b t => b && Nat.beq (C.colOf (C.cmp t)) e.1) (R.goodL kcounts i ri) e.2).countP id
  | _, _ => R.Nlev lcounts kcounts i

/-- The colour condition of level `i` on a vector. -/
def ColIn (i : ℕ) (v : Fin R.n → ℤ) : Prop :=
  ∀ e ∈ C.colAt i, ∃ t < C.nR R, C.rV R t = v ∧ C.colOf (C.cmp t) = e.1

/-- The components as sets of vectors. -/
def Comp (a : ℕ) : Set (Fin R.n → ℤ) := {v | ∃ X ∈ C.compXs R a, R.dec X = v}

/-- The semantic profile count: the vectors `w` of norm `q_j` with exactly `k` vectors `x` of component `a` with
`⟨w, x⟩ = tv`. -/
noncomputable def profCnt (a j : ℕ) (tv : ℤ) (k : ℕ) : ℕ :=
  {w : Fin R.n → ℤ | Q R.G w = (R.invAt j).1 ∧ {x | x ∈ C.Comp R a ∧ Bf R.G w x = tv}.ncard = k}.ncard

/-! ### The lists -/

theorem rX_eq (t : ℕ) : C.rX R t = (R.invXs C.rlev).getD t 0 :=
  getC_chunkF (by decide) 0 _ _ (length_le_chunks _) t

theorem entry_eq (t : ℕ) : C.entry t = C.roots.getD t (0, 0, 0) :=
  getC_chunkF (by decide) (0, 0, 0) _ _ (length_le_chunks _) t

variable {C R}

theorem headB_spec (h : C.headB R = true) :
    C.rlev < R.invs.length ∧ (R.invAt C.rlev).1 = 2 ∧ C.roots.length = C.nR R ∧ C.col.length = C.nC ∧
      (∀ a < C.nC, C.topOf a < C.nR R ∧ C.cmp (C.topOf a) = a) ∧
      ∀ t < C.nR R, C.cmp t < C.nC ∧ (C.dep t = 0 → C.topOf (C.cmp t) = t) ∧
        (C.dep t ≠ 0 → C.par t < C.nR R ∧ C.cmp (C.par t) = C.cmp t ∧ C.dep (C.par t) + 1 = C.dep t) := by
  simp only [headB, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun t ht => ?_⟩
  have h7 := h6 t ht
  by_cases hd : C.dep t = 0
  · simp only [hd, ↓reduceIte, Nat.beq_eq] at h7
    exact ⟨h7.1, fun _ => h7.2, fun h => absurd hd h⟩
  · simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h7
    exact ⟨h7.1, fun h => absurd h hd, fun _ => ⟨h7.2.1.1, h7.2.1.2, h7.2.2⟩⟩

theorem mem_roots {t : ℕ} (ht : t < C.nR R) : C.rX R t ∈ R.invXs C.rlev := by
  rw [rX_eq, List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht

theorem rootsC_getElem (hh : C.headB R = true) {t : ℕ} (ht : t < C.nR R) :
    ∃ h : t < (C.rootsC R).length, (C.rootsC R)[t] = (C.rX R t, C.cmp t) := by
  obtain ⟨-, -, hlen, -⟩ := headB_spec hh
  have ht0 : t < (R.invXs C.rlev).length := ht
  have h2 : t < C.roots.length := by rw [hlen]; exact ht
  have h1 : t < (C.rootsC R).length := by
    simp only [rootsC, List.length_zip, List.length_map]; omega
  refine ⟨h1, ?_⟩
  simp only [rootsC, List.getElem_zip, List.getElem_map, rX_eq, cmp, entry_eq, List.getD_eq_getElem _ _ ht0,
    List.getD_eq_getElem _ _ h2]

theorem mem_compXs (hC : C.Facts R) {a X : ℕ} :
    X ∈ C.compXs R a ↔ ∃ t < C.nR R, C.cmp t = a ∧ C.rX R t = X := by
  obtain ⟨-, -, hlen, -⟩ := headB_spec hC.head
  simp only [compXs, List.mem_map, List.mem_filter, Nat.beq_eq]
  constructor
  · rintro ⟨p, ⟨hp, hpa⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
    have ht' : t < (R.invXs C.rlev).length := by
      simp only [rootsC, List.length_zip, List.length_map] at ht; omega
    obtain ⟨_, he⟩ := rootsC_getElem hC.head ht'
    rw [he] at hpa ⊢
    exact ⟨t, ht', hpa, rfl⟩
  · rintro ⟨t, ht, hta, rfl⟩
    obtain ⟨h1, he⟩ := rootsC_getElem hC.head ht
    exact ⟨(C.rX R t, C.cmp t), ⟨he ▸ List.getElem_mem h1, hta⟩, rfl⟩

theorem compXs_sub (hC : C.Facts R) {a X : ℕ} (hX : X ∈ C.compXs R a) : X ∈ R.invXs C.rlev := by
  obtain ⟨t, ht, -, rfl⟩ := (mem_compXs hC).1 hX
  exact mem_roots ht

variable {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
  {ncounts : List (List ℕ)}

theorem nodup_roots (hinv : R.InvOK front ncounts) (hC : C.Facts R) : (R.invXs C.rlev).Nodup := by
  obtain ⟨hl, -⟩ := headB_spec hC.head
  have hok := hinv.hinv _ (RowData.invAt_mem hl)
  simp only [RowData.invOK, Bool.and_eq_true] at hok
  exact RowData.distinctN_nodup hok.1.2

theorem root_cand (hinv : R.InvOK front ncounts) (hC : C.Facts R) {X : ℕ} (hX : X ∈ R.invXs C.rlev) :
    R.candP 2 0 X = true := by
  obtain ⟨hl, hq, -⟩ := headB_spec hC.head
  have hok := hinv.hinv _ (RowData.invAt_mem hl)
  simp only [RowData.invOK, Bool.and_eq_true, List.all_eq_true] at hok
  have := hok.2 X hX
  rwa [hq] at this

theorem nodup_compXs (hinv : R.InvOK front ncounts) (hC : C.Facts R) (a : ℕ) : (C.compXs R a).Nodup := by
  obtain ⟨-, -, hlen, -⟩ := headB_spec hC.head
  have hs : (C.compXs R a).Sublist (R.invXs C.rlev) := by
    have := (List.filter_sublist (p := fun p : ℕ × ℕ => Nat.beq p.2 a) (l := C.rootsC R)).map Prod.fst
    rwa [rootsC, List.map_fst_zip (by simp [hlen])] at this
  exact (nodup_roots hinv hC).sublist hs

theorem Q_root (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) {X : ℕ}
    (hX : X ∈ R.invXs C.rlev) : Q R.G (R.dec X) = 2 := by
  have := (RowData.candP_spec hrow.hs hrow.hg hrow.hO hrow.hZ 2 0 X (Nat.zero_le _) (root_cand hinv hC hX)).2.2.2.2.2.1
  exact_mod_cast this

theorem dec_inj (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) {X Y : ℕ}
    (hX : X ∈ R.invXs C.rlev) (hY : Y ∈ R.invXs C.rlev) (h : R.dec X = R.dec Y) : X = Y := by
  have hx := (RowData.candP_spec hrow.hs hrow.hg hrow.hO hrow.hZ 2 0 X (Nat.zero_le _) (root_cand hinv hC hX)).2.1
  have hy := (RowData.candP_spec hrow.hs hrow.hg hrow.hO hrow.hZ 2 0 Y (Nat.zero_le _) (root_cand hinv hC hY)).2.1
  rw [← hx, ← hy]
  unfold Setup.packFrom
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ico] at ha
  have := congrFun h ⟨a, ha.2⟩
  simp only [RowData.dec, RowData.vecOf] at this
  rw [this]

theorem idx_inj (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) {t s : ℕ}
    (ht : t < C.nR R) (hs : s < C.nR R) (h : C.rV R t = C.rV R s) : t = s := by
  have hX := dec_inj hrow hinv hC (mem_roots ht) (mem_roots hs) h
  rw [rX_eq, rX_eq, List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hs] at hX
  exact (nodup_roots hinv hC).getElem_inj_iff.1 hX

theorem exists_root (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    {v : Fin R.n → ℤ} (hv : Q R.G v = 2) : ∃ t < C.nR R, C.rV R t = v := by
  classical
  obtain ⟨hl, hq, -⟩ := headB_spec hC.head
  have h := RowData.ncard_level hrow hinv C.rlev hl (fun x => x = v)
  have h1 : {x : Fin R.n → ℤ | Q R.G x = ((R.invAt C.rlev).1 : ℤ) ∧ x = v} = {v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hq]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨by rw [hv]; rfl, rfl⟩
  rw [h1, Set.ncard_singleton] at h
  obtain ⟨X, hX⟩ := List.exists_mem_of_length_pos (by omega : 0 < ((R.invXs C.rlev).filter
    fun X => decide (R.dec X = v)).length)
  rw [List.mem_filter, decide_eq_true_eq] at hX
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem hX.1
  exact ⟨t, ht, by rw [rV, rX_eq, List.getD_eq_getElem _ _ ht, he, hX.2]⟩

theorem img_root (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    (g : autGroup R.G) {t : ℕ} (ht : t < C.nR R) : ∃ t1 < C.nR R, C.rV R t1 = g • C.rV R t :=
  exists_root hrow hinv hC (by rw [aut_Q]; exact Q_root hrow hinv hC (mem_roots ht))

theorem bf_root (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) {X Xw : ℕ}
    (hX : X ∈ R.invXs C.rlev) {q : ℕ} (hw : R.candP q 0 Xw = true) (tv : ℤ) :
    R.bfIs X tv Xw = true ↔ Bf R.G (R.dec Xw) (R.dec X) = tv :=
  RowData.bfIs_iff hrow.hs hrow.hg hrow.hO (RowData.candP_valid (root_cand hinv hC hX)).1
    (RowData.candP_valid (root_cand hinv hC hX)).2 (RowData.candP_valid hw).1 tv

theorem G_symm (hs : R.StaticOK) (a b : Fin R.n) : R.G a b = R.G b a := by
  have h1 := hs.represents a b
  have h2 := hs.represents b a
  have hΛ : (0 : ℤ) < R.toSetup.Λ := by exact_mod_cast hs.valid.Λpos
  have h3 : (R.toSetup.Λ : ℤ) * R.G a b = R.toSetup.Λ * R.G b a := by
    rw [h1, h2]; exact Finset.sum_congr rfl fun k _ => by ring
  exact mul_left_cancel₀ hΛ.ne' h3

theorem Bf_comm (hs : R.StaticOK) (v w : Fin R.n → ℤ) : Bf R.G v w = Bf R.G w v := by
  have hT : Matrix.transpose R.G = R.G := by ext a b; exact G_symm hs b a
  unfold Bf
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- Roots with a nonzero inner product lie in the same component. -/
theorem cmp_eq_of_bf (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    {t s : ℕ} (ht : t < C.nR R) (hs : s < C.nR R) (h : Bf R.G (C.rV R s) (C.rV R t) ≠ 0) : C.cmp s = C.cmp t := by
  have hc := fun {X} (hX : X ∈ R.invXs C.rlev) => root_cand hinv hC hX
  by_contra hne
  rcases lt_trichotomy t s with hlt | rfl | hlt
  · exact h ((bf_root hrow hinv hC (mem_roots ht) (hc (mem_roots hs)) 0).1 (hC.orth t s hlt hs hne))
  · exact hne rfl
  · apply h
    rw [Bf_comm hrow.hs]
    exact (bf_root hrow hinv hC (mem_roots hs) (hc (mem_roots ht)) 0).1 (hC.orth s t hlt ht (Ne.symm hne))

/-- An automorphism maps the roots of a component into the component of the image of its tree root (induction on
the depth). -/
theorem cmp_smul_tree (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    (g : autGroup R.G) : ∀ d t, t < C.nR R → C.dep t = d → ∀ t1 < C.nR R, C.rV R t1 = g • C.rV R t →
      ∀ r1 < C.nR R, C.rV R r1 = g • C.rV R (C.topOf (C.cmp t)) → C.cmp t1 = C.cmp r1 := by
  obtain ⟨-, -, -, -, -, hpar⟩ := headB_spec hC.head
  intro d
  induction d with
  | zero =>
    intro t ht hd t1 ht1 h1 r1 hr1 h2
    rw [(hpar t ht).2.1 hd] at h2
    rw [idx_inj hrow hinv hC ht1 hr1 (h1.trans h2.symm)]
  | succ d ih =>
    intro t ht hd t1 ht1 h1 r1 hr1 h2
    obtain ⟨hp, hcp, hdp⟩ := (hpar t ht).2.2 (by omega)
    obtain ⟨p1, hp1, hp1e⟩ := img_root hrow hinv hC g hp
    have ih' := ih (C.par t) hp (by omega) p1 hp1 hp1e r1 hr1 (by rw [hcp]; exact h2)
    have hedge : Bf R.G (C.rV R (C.par t)) (C.rV R t) ≠ 0 := by
      have htr := List.all_eq_true.1 hC.tree t (List.mem_range.2 ht)
      rw [Bool.or_eq_true, Nat.beq_eq] at htr
      rcases htr with h | h
      · omega
      · intro h0
        have := (bf_root hrow hinv hC (mem_roots ht) (root_cand hinv hC (mem_roots hp)) 0).2 h0
        rw [this] at h
        exact absurd h (by decide)
    have : C.cmp p1 = C.cmp t1 := cmp_eq_of_bf hrow hinv hC ht1 hp1 (by rw [hp1e, h1, aut_Bf]; exact hedge)
    rw [← this, ih']

theorem mem_Comp (hC : C.Facts R) {a : ℕ} {v : Fin R.n → ℤ} :
    v ∈ C.Comp R a ↔ ∃ t < C.nR R, C.cmp t = a ∧ C.rV R t = v := by
  simp only [Comp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨t, ht, hta, rfl⟩ := (mem_compXs hC).1 hX
    exact ⟨t, ht, hta, rfl⟩
  · rintro ⟨t, ht, hta, rfl⟩
    exact ⟨C.rX R t, (mem_compXs hC).2 ⟨t, ht, hta, rfl⟩, rfl⟩

/-- **An automorphism maps a component onto a component.** -/
theorem comp_smul (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    (g : autGroup R.G) {a : ℕ} (ha : a < C.nC) : ∃ b < C.nC, (g • ·) '' C.Comp R a = C.Comp R b := by
  obtain ⟨-, -, -, -, htop, hpar⟩ := headB_spec hC.head
  obtain ⟨hr, hra⟩ := htop a ha
  obtain ⟨r1, hr1, hr1e⟩ := img_root hrow hinv hC g hr
  refine ⟨C.cmp r1, (hpar r1 hr1).1, Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hta, rfl⟩ := (mem_Comp hC).1 hx
    obtain ⟨t1, ht1, ht1e⟩ := img_root hrow hinv hC g ht
    refine (mem_Comp hC).2 ⟨t1, ht1, ?_, ht1e⟩
    exact cmp_smul_tree hrow hinv hC g _ t ht rfl t1 ht1 ht1e r1 hr1 (by rw [hta]; exact hr1e)
  · intro hv
    obtain ⟨s, hs, hsb, rfl⟩ := (mem_Comp hC).1 hv
    obtain ⟨s1, hs1, hs1e⟩ := img_root hrow hinv hC g⁻¹ hs
    obtain ⟨rb1, hrb1, hrb1e⟩ := img_root hrow hinv hC g⁻¹ (htop (C.cmp s) (hpar s hs).1).1
    have e1 := cmp_smul_tree hrow hinv hC g⁻¹ _ s hs rfl s1 hs1 hs1e rb1 hrb1 hrb1e
    have hr' : C.rV R (C.topOf (C.cmp r1)) = C.rV R (C.topOf (C.cmp s)) := by rw [hsb]
    have e2 := cmp_smul_tree hrow hinv hC g⁻¹ _ r1 hr1 rfl (C.topOf a) hr (by rw [hr1e, inv_smul_smul])
      rb1 hrb1 (by rw [hr', hrb1e])
    refine ⟨C.rV R s1, (mem_Comp hC).2 ⟨s1, hs1, by rw [e1, ← e2, hra], rfl⟩, ?_⟩
    show g • C.rV R s1 = C.rV R s
    rw [hs1e, smul_inv_smul]

/-- The size of a component is the number of its vectors. -/
theorem ncard_Comp (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) (a : ℕ)
    (P : (Fin R.n → ℤ) → Prop) [DecidablePred P] :
    {x | x ∈ C.Comp R a ∧ P x}.ncard = ((C.compXs R a).filter fun X => decide (P (R.dec X))).length := by
  classical
  have hinj : Set.InjOn R.dec ↑((C.compXs R a).filter fun X => decide (P (R.dec X))).toFinset := by
    intro X hX Y hY he
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hX hY
    exact dec_inj hrow hinv hC (compXs_sub hC hX.1) (compXs_sub hC hY.1) he
  have hset : {x | x ∈ C.Comp R a ∧ P x} = R.dec '' ↑((C.compXs R a).filter fun X => decide (P (R.dec X))).toFinset := by
    ext x
    simp only [Comp, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨X, hX, rfl⟩, hP⟩; exact ⟨X, ⟨hX, hP⟩, rfl⟩
    · rintro ⟨X, ⟨hX, hP⟩, rfl⟩; exact ⟨⟨X, hX, rfl⟩, hP⟩
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((nodup_compXs hinv hC a).filter _)]

theorem size_eq (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) (a : ℕ) :
    (C.Comp R a).ncard = C.size R a := by
  have := ncard_Comp hrow hinv hC a (fun _ => True)
  simp only [and_true, decide_true, List.filter_true] at this
  exact this

/-- The profile facts computed by the kernel are the semantic ones. -/
theorem factVal_eq (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    {a j : ℕ} (hj : j < R.invs.length) (tv : ℤ) (k : ℕ) : C.factVal R a j tv k = C.profCnt R a j tv k := by
  classical
  unfold factVal profCnt
  rw [RowData.ncard_level hrow hinv j hj (fun w => {x | x ∈ C.Comp R a ∧ Bf R.G w x = tv}.ncard = k),
    List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun Xw hXw => ?_
  have hokj := hinv.hinv _ (RowData.invAt_mem hj)
  simp only [RowData.invOK, Bool.and_eq_true, List.all_eq_true] at hokj
  have hw := hokj.2 Xw hXw
  rw [ncard_Comp hrow hinv hC a, List.countP_eq_length_filter]
  have : ((C.compXs R a).filter fun X => R.bfIs X tv Xw) =
      (C.compXs R a).filter fun X => decide (Bf R.G (R.dec Xw) (R.dec X) = tv) :=
    List.filter_congr fun X hX => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact bf_root hrow hinv hC (compXs_sub hC hX) hw tv
  rw [this, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-- Components which an automorphism maps onto each other have the same profile facts. -/
theorem profCnt_smul (g : autGroup R.G) {a b : ℕ} (hab : (g • ·) '' C.Comp R a = C.Comp R b) (j : ℕ) (tv : ℤ)
    (k : ℕ) : C.profCnt R b j tv k = C.profCnt R a j tv k := by
  have hin : ∀ w : Fin R.n → ℤ, {x | x ∈ C.Comp R b ∧ Bf R.G w x = tv} =
      (g • ·) '' {x | x ∈ C.Comp R a ∧ Bf R.G (g⁻¹ • w) x = tv} := fun w => by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hy, hb⟩
      rw [← hab] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [← hb, ← aut_Bf g⁻¹ w (g • x), inv_smul_smul]
    · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
      refine ⟨by rw [← hab]; exact ⟨x, hx, rfl⟩, ?_⟩
      rw [← hb, ← aut_Bf g⁻¹ w (g • x), inv_smul_smul]
  have hcnt : ∀ w : Fin R.n → ℤ, {x | x ∈ C.Comp R b ∧ Bf R.G w x = tv}.ncard =
      {x | x ∈ C.Comp R a ∧ Bf R.G (g⁻¹ • w) x = tv}.ncard := fun w => by
    rw [hin w, Set.ncard_image_of_injective _ (MulAction.injective g)]
  unfold profCnt
  have hout : {w : Fin R.n → ℤ | Q R.G w = (R.invAt j).1 ∧ {x | x ∈ C.Comp R b ∧ Bf R.G w x = tv}.ncard = k} =
      (g • ·) '' {w | Q R.G w = (R.invAt j).1 ∧ {x | x ∈ C.Comp R a ∧ Bf R.G w x = tv}.ncard = k} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hq, hk⟩
      refine ⟨g⁻¹ • w, ⟨by rw [aut_Q]; exact hq, by rw [← hcnt w]; exact hk⟩, smul_inv_smul g w⟩
    · rintro ⟨w', ⟨hq, hk⟩, rfl⟩
      refine ⟨by rw [aut_Q]; exact hq, ?_⟩
      rw [hcnt, inv_smul_smul]; exact hk
  rw [hout, Set.ncard_image_of_injective _ (MulAction.injective g)]

/-- **An automorphism preserves the colour of a root.** -/
theorem col_smul (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    (g : autGroup R.G) {t t1 : ℕ} (ht : t < C.nR R) (ht1 : t1 < C.nR R) (h : C.rV R t1 = g • C.rV R t) :
    C.colOf (C.cmp t1) = C.colOf (C.cmp t) := by
  obtain ⟨-, -, -, -, -, hpar⟩ := headB_spec hC.head
  have ha := (hpar t ht).1
  obtain ⟨b, hb, hab⟩ := comp_smul hrow hinv hC g ha
  have hmem : C.rV R t1 ∈ C.Comp R b := by
    rw [← hab, h]; exact ⟨C.rV R t, (mem_Comp hC).2 ⟨t, ht, rfl, rfl⟩, rfl⟩
  obtain ⟨s, hs, hsb, hse⟩ := (mem_Comp hC).1 hmem
  rw [← idx_inj hrow hinv hC hs ht1 hse, hsb]
  by_contra hne
  have hsep := List.all_eq_true.1 (List.all_eq_true.1 hC.sep _ (List.mem_range.2 ha)) b (List.mem_range.2 hb)
  rw [Bool.or_eq_true, Nat.beq_eq] at hsep
  rcases hsep with h1 | h1
  · exact hne h1.symm
  simp only [sepAB, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true,
    Nat.beq_eq, decide_eq_true_eq] at h1
  rcases h1 with h1 | ⟨f, hf, hfa, f', hf', ⟨⟨⟨⟨hfb, hj⟩, htv⟩, hk⟩, hv⟩⟩
  · apply Nat.ne_of_beq_eq_false h1
    rw [← size_eq hrow hinv hC, ← size_eq hrow hinv hC, ← hab,
      Set.ncard_image_of_injective _ (MulAction.injective g)]
  · have hF := List.all_eq_true.1 hC.facts f hf
    have hF' := List.all_eq_true.1 hC.facts f' hf'
    simp only [factB, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hF hF'
    apply Nat.ne_of_beq_eq_false hv
    rw [← hF.2, ← hF'.2, hfa, hfb, hj, htv, hk, factVal_eq hrow hinv hC hF.1, factVal_eq hrow hinv hC hF.1,
      profCnt_smul g hab]

/-! ### The colour levels and the bound -/

theorem colAt_spec {i : ℕ} {e : ℕ × List ℕ} (he : e ∈ C.colAt i) : ∃ e0 ∈ C.levels, e0.1 = i ∧ e0.2 = e := by
  simp only [colAt, Option.mem_def, Option.map_eq_some_iff] at he
  obtain ⟨e0, h1, rfl⟩ := he
  refine ⟨e0, List.mem_of_find?_eq_some h1, ?_, rfl⟩
  have := List.find?_some h1
  rwa [Nat.beq_eq] at this

theorem levOK_spec (hrow : R.RowOK front lcounts kcounts) {e : ℕ × ℕ × List ℕ} (h : C.levOK R e = true) :
    ∃ ri, R.refIdx e.1 = some ri ∧ e.2.2.length = (R.refAt ri).2.1.length ∧ 0 < e.2.2.length ∧
      (∀ m < e.2.2.length, e.2.2.getD m 0 < C.nR R ∧
        R.vecL ((R.refAt ri).2.1.getD m []) = C.rV R (e.2.2.getD m 0)) ∧
      C.colOf (C.cmp (e.2.2.getD 0 0)) = e.2.1 ∧ R.b e.1 = C.rV R (e.2.2.getD 0 0) := by
  unfold levOK at h
  cases hr : R.refIdx e.1 with
  | none => rw [hr] at h; simp at h
  | some ri =>
    rw [hr] at h
    dsimp only at h
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hlen, hne⟩, hz⟩, hcol⟩ := h
    have hm : ∀ m < e.2.2.length, e.2.2.getD m 0 < C.nR R ∧ C.rX R (e.2.2.getD m 0) = (candsAt R ri).getD m 0 := by
      intro m hm'
      have hmz : m < (e.2.2.zip (candsAt R ri)).length := by rw [List.length_zip, ← hlen, Nat.min_self]; exact hm'
      have := hz _ (List.getElem_mem hmz)
      rw [List.getElem_zip] at this
      rw [List.getD_eq_getElem _ _ hm', List.getD_eq_getElem _ _ (by rw [← hlen]; exact hm')]
      exact this
    obtain ⟨hri, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hr
    have hri' : ri < R.refines.length := by simpa [RowData.refinesD] using hri
    have hrat : R.refAt ri = R.decodeRef R.refines[ri] := by
      simp [RowData.refAt, RowData.refinesD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hri']
    have hr1 : (R.decodeRef R.refines[ri]).1 = e.1 := by
      have : (R.refAt ri).1 = R.refinesD[ri].1 := by
        simp [RowData.refAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri]
      rw [← hrat, this]; simpa using hp
    have hcands : candsAt R ri = R.refines[ri].2.1 := by rw [candsAt, List.getD_eq_getElem _ _ hri']
    have hok := hrow.href R.refines[ri] (List.getElem_mem hri')
    obtain ⟨-, -, -, hhead, -, -⟩ := RowData.refOK_spec hrow.hs hrow.hg hrow.hO hrow.hZ _ hok
    have hV : ∀ m < e.2.2.length, R.vecL ((R.refAt ri).2.1.getD m []) = C.rV R (e.2.2.getD m 0) := by
      intro m hm'
      have hmX : m < R.refines[ri].2.1.length := by rw [← hcands, ← hlen]; exact hm'
      have hmX' : m < (R.refines[ri].2.1.map R.candVec).length := by rw [List.length_map]; exact hmX
      rw [hrat]
      simp only [RowData.decodeRef]
      rw [List.getD_eq_getElem _ _ hmX', List.getElem_map, rV, (hm m hm').2, hcands, List.getD_eq_getElem _ _ hmX]
      funext a
      simp only [RowData.vecL, RowData.dec, RowData.vecOf]
      exact RowData.candVec_getD _ a a.2
    have hlenL : e.2.2.length = (R.refAt ri).2.1.length := by
      rw [hrat, hlen, hcands]; simp [RowData.decodeRef]
    have hpos : 0 < e.2.2.length := List.length_pos_iff.2 hne
    refine ⟨ri, rfl, hlenL, hpos, fun m hm' => ⟨(hm m hm').1, hV m hm'⟩, hcol, ?_⟩
    rw [← hV 0 hpos, hrat, hhead, hr1]

/-- **An automorphism maps `b_i` of a colour level to a root of the colour of `b_i`.** -/
theorem smul_colIn (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R) (i : ℕ)
    (g : autGroup R.G) : C.ColIn R i (g • R.b i) := by
  intro e he
  obtain ⟨e0, he0, rfl, rfl⟩ := colAt_spec he
  obtain ⟨ri, -, -, hpos, hm, hcol, hb⟩ := levOK_spec hrow (List.all_eq_true.1 hC.lev e0 he0)
  obtain ⟨h0, -⟩ := hm 0 hpos
  obtain ⟨t1, ht1, ht1e⟩ := img_root hrow hinv hC g h0
  refine ⟨t1, ht1, by rw [ht1e, hb], ?_⟩
  rw [col_smul hrow hinv hC g h0 ht1 ht1e, hcol]

/-- **The bound of a level with the colour filter.** -/
theorem level_boundC (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts) (hC : C.Facts R)
    (i : ℕ) (hi : i < R.n) :
    {v | v ∈ R.classOf i ∧ C.ColIn R i v}.ncard ≤ C.NlevC R lcounts kcounts i := by
  have hβ : 0 ≤ R.beta i i := by have := hrow.hb.betaPos i hi; omega
  have hfin : (R.classOf i).Finite :=
    (RowData.ncard_linClass_le hrow.hs hrow.he i hi.le hβ).2.subset fun v (hv : v ∈ R.classOf i) => hv.1.1
  have hplain : {v | v ∈ R.classOf i ∧ C.ColIn R i v}.ncard ≤ R.Nlev lcounts kcounts i :=
    (Set.ncard_le_ncard (fun v (hv : v ∈ {v | v ∈ R.classOf i ∧ C.ColIn R i v}) => hv.1) hfin).trans
      (RowData.level_bound hrow i hi)
  unfold NlevC
  cases hc : C.colAt i with
  | none => exact hplain
  | some e =>
    cases hr : R.refIdx i with
    | none => exact hplain
    | some ri =>
      dsimp only
      obtain ⟨e0, he0, he01, rfl⟩ := colAt_spec (show e ∈ C.colAt i from hc)
      obtain ⟨ri', hri', hlenL, -, hm, -, -⟩ := levOK_spec hrow (List.all_eq_true.1 hC.lev e0 he0)
      rw [he01, hr, Option.some.injEq] at hri'
      subst hri'
      obtain ⟨hglen, -⟩ := R.goodL_spec kcounts i ri
      have hZlen : (List.zipWith (fun b t => b && Nat.beq (C.colOf (C.cmp t)) e0.2.1) (R.goodL kcounts i ri)
          e0.2.2).length = (R.refAt ri).2.1.length := by
        rw [List.length_zipWith, hglen, ← hlenL, Nat.min_self]
      have hsub : {v | v ∈ R.classOf i ∧ C.ColIn R i v} ⊆ (fun m => R.vecL ((R.refAt ri).2.1.getD m [])) ''
          {m | m < (R.refAt ri).2.1.length ∧ (List.zipWith (fun b t => b && Nat.beq (C.colOf (C.cmp t)) e0.2.1)
            (R.goodL kcounts i ri) e0.2.2).getD m false = true} := by
        rintro v ⟨hv, hcv⟩
        obtain ⟨m, ⟨hm1, hm2⟩, rfl⟩ := RowData.classOf_sub_good hrow i hi hr hv
        refine ⟨m, ⟨hm1, ?_⟩, rfl⟩
        obtain ⟨t, ht, hte, htc⟩ := hcv e0.2 hc
        have hmL : m < e0.2.2.length := by rw [hlenL]; exact hm1
        obtain ⟨hidx, hVm⟩ := hm m hmL
        have htm : t = e0.2.2.getD m 0 := idx_inj hrow hinv hC ht hidx (hte.trans hVm)
        rw [RowData.getD_zipWith_lt _ _ _ m false 0 false (by rw [hglen]; exact hm1) hmL, hm2, Bool.true_and,
          Nat.beq_eq, ← htm, htc]
      have hMfin : {m | m < (R.refAt ri).2.1.length ∧ (List.zipWith (fun b t => b && Nat.beq (C.colOf (C.cmp t))
          e0.2.1) (R.goodL kcounts i ri) e0.2.2).getD m false = true}.Finite :=
        (Set.finite_lt_nat _).subset fun m hm => hm.1
      calc {v | v ∈ R.classOf i ∧ C.ColIn R i v}.ncard ≤ _ := Set.ncard_le_ncard hsub (hMfin.image _)
        _ ≤ _ := Set.ncard_image_le hMfin
        _ = _ := RowData.ncard_range_filter _ _
        _ = _ := by rw [RowData.countP_id_eq, hZlen]

/-- **The bound on `|Aut G|` with the colour filter.** -/
theorem card_aut_le_colour (hrow : R.RowOK front lcounts kcounts) (hinv : R.InvOK front ncounts)
    (hC : C.Facts R) : Nat.card (autGroup R.G) ≤ ∏ i ∈ range R.n, C.NlevC R lcounts kcounts i := by
  have hβ : ∀ i < R.n, 0 ≤ R.beta i i := fun i hi => by have := hrow.hb.betaPos i hi; omega
  obtain ⟨-, hle⟩ := card_le_of_chain (G := autGroup R.G) R.b R.n
    (fun i => {v | v ∈ R.classOf i ∧ C.ColIn R i v})
    (fun i hi g hg => ⟨⟨RowData.smul_mem_keyClass hrow.hs hrow.hb i hi _ g hg, RowData.smul_intOK hrow.hint i g hg⟩,
      smul_colIn hrow hinv hC i g⟩)
    (fun i hi => (RowData.ncard_linClass_le hrow.hs hrow.he i hi.le (hβ i hi)).2.subset fun v hv => hv.1.1.1)
    (fun g hg => by
      refine aut_eq_one_of_fix (Matrix.of fun a j => lget R.base j a) (Matrix.of fun i j => lget R.adjB i j) R.δ
        hrow.hb.δne ?_ g fun j => ?_
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [hrow.hb.adj i j]; split_ifs <;> simp
      · exact hg j j.2)
  exact hle.trans (Finset.prod_le_prod fun i hi => level_boundC hrow hinv hC i (Finset.mem_range.1 hi))

/-! ### The checks in blocks -/

variable (R) in
theorem orthFirst_spec : ∀ (m : ℕ) (ps : List (ℕ × ℕ)), orthFirst R m ps = true →
    ∀ t s, t < m → t < s → s < ps.length → (ps.getD s (0, 0)).2 ≠ (ps.getD t (0, 0)).2 →
      R.bfIs (ps.getD t (0, 0)).1 0 (ps.getD s (0, 0)).1 = true
  | 0, _, _, _, _, ht, _, _, _ => absurd ht (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | m + 1, p :: ps, h, t, s, ht, hts, hs, hne => by
    simp only [orthFirst, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hs' : s' < ps.length := by simpa using hs
    cases t with
    | zero =>
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hne ⊢
      have := h.1 (ps.getD s' (0, 0)) (by rw [List.getD_eq_getElem _ _ hs']; exact List.getElem_mem hs')
      rw [Bool.or_eq_true, Nat.beq_eq] at this
      exact this.resolve_left hne
    | succ t =>
      simp only [List.getD_cons_succ] at hne ⊢
      exact orthFirst_spec m ps h.2 t s' (by omega) (by omega) hs' hne

theorem rootsC_getD (hh : C.headB R = true) {t : ℕ} (ht : t < C.nR R) :
    (C.rootsC R).getD t (0, 0) = (C.rX R t, C.cmp t) := by
  obtain ⟨h1, he⟩ := rootsC_getElem hh ht
  rw [List.getD_eq_getElem _ _ h1, he]

theorem rootsC_length (hh : C.headB R = true) : (C.rootsC R).length = C.nR R := by
  obtain ⟨-, -, hlen, -⟩ := headB_spec hh
  simp only [rootsC, List.length_zip, List.length_map, hlen, Nat.min_self]

/-- The orthogonality of the roots from its checks in blocks of `M` roots. -/
theorem orth_of_blocks (hh : C.headB R = true) (M K : ℕ) (hlen : C.nR R ≤ K * M)
    (hb : ∀ k < K, C.orthB R (k * M) M = true) :
    ∀ t s, t < s → s < C.nR R → C.cmp s ≠ C.cmp t → R.bfIs (C.rX R t) 0 (C.rX R s) = true := by
  intro t s hts hs hne
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.mul_zero] at hlen; omega
    · exact h
  have hk : t / M < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have e1 : t / M * M + t % M = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t M
  have hmod := Nat.mod_lt t hM
  have hlenC := rootsC_length hh
  have hgd : ∀ u, t / M * M ≤ u → ((C.rootsC R).drop (t / M * M)).getD (u - t / M * M) (0, 0) =
      (C.rootsC R).getD u (0, 0) := fun u hu => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_sub_cancel' hu]
  have h := orthFirst_spec R M _ (hb (t / M) hk) (t - t / M * M) (s - t / M * M) (by omega) (by omega)
    (by rw [List.length_drop, hlenC]; omega)
  rw [hgd t (by omega), hgd s (by omega), rootsC_getD hh (t := t) (by omega), rootsC_getD hh hs] at h
  exact h hne

theorem all_of_getD {α : Type*} (f : α → Bool) (d : α) (l : List α) (h : ∀ k < l.length, f (l.getD k d) = true) :
    l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := h k hk
  rwa [List.getD_eq_getElem _ _ hk] at this

/-- The facts of the colour checks of a row. -/
theorem facts_of_checks (hh : C.headB R = true) (ht : C.treeB R = true) (M K : ℕ) (hlen : C.nR R ≤ K * M)
    (hb : ∀ k < K, C.orthB R (k * M) M = true) (hs : C.sepB R = true) (hf : C.facts.all (C.factB R) = true)
    (hl : C.levels.all (C.levOK R) = true) : C.Facts R :=
  ⟨hh, ht, orth_of_blocks hh M K hlen hb, hs, hf, hl⟩

end ColData

end KovalSRG69.Catalogue
