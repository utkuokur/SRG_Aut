import KovalSRG69.Catalogue.Packed
import KovalSRG69.Catalogue.Integral
import Mathlib.Data.List.Chain

/-!
# The bound on `|Aut|` with linear and key tests

The class of level `i` is `keyClass i (keysOf i)`: with no keys this is the linear class.  A refined level
`(i, candidates, keys)` gives its candidates as packed vectors (`Packed.lean`); decoded (`decodeRef`) they are
`(i, vectors, G vectors, keys)`.  The candidates are exactly the linear class (they lie in it, are distinct, and are
as many as the records which pass the linear test), and the key counts of the candidates are read off the chunks
(`count_test`, `keyTest_sem`).  A chunk stores the key counts of a key only if one of its records passes the key's
base test (`candCountsS`); a chunk with many such records is checked in blocks of candidates
(`chunkFull_of_blocks`); the bound of a level adds up the key counts of the chunks once (`keyTotL`, `goodL`).  The
checks of the candidates and of the packed key tests of large refined levels are split into blocks of candidates
as well (`refs_ok_of_blocks`, `rtests_eq_of_blocks`), so that each declaration of a row file stays small.
-/

namespace KovalSRG69.Catalogue

open Finset

/-- Decidable equality of the packed key tests, declared in steps (instance search does not find it at once). -/
instance instDecEqTests1 : DecidableEq (List (ℕ × List (ℕ × ℕ × ℕ))) := inferInstance
instance instDecEqTests2 : DecidableEq (List (List (ℕ × List (ℕ × ℕ × ℕ)))) := inferInstance
instance instDecEqTests3 : DecidableEq ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)) := inferInstance
instance instDecEqTests4 : DecidableEq (List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) := inferInstance
instance instDecEqTests5 : DecidableEq (List (List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)))) := inferInstance

namespace RowData

variable {R : RowData}

theorem Q_nonneg (hs : R.StaticOK) (w : Fin R.n → ℤ) : 0 ≤ Q R.G w := by
  have h1 := T_eq' hs w
  have h2 := Setup.T_nonneg (S := R.toSetup) 0 (ext w)
  have hΛ : (0 : ℤ) < R.Λ := by exact_mod_cast hs.valid.Λpos
  by_contra h
  push Not at h
  nlinarith

/-- A list as a vector over `Fin n`. -/
def vecL (R : RowData) (l : List ℤ) : Fin R.n → ℤ := fun a => l.getD a 0

theorem condVal_ext (h : List ℤ) (w : Fin R.n → ℤ) : R.condVal h (ext w) = ∑ a : Fin R.n, w a * h.getD a 0 := by
  unfold condVal
  rw [← Fin.sum_univ_eq_sum_range (fun a => ext w a * h.getD a 0)]
  exact Finset.sum_congr rfl fun a _ => by simp [ext]

/-- The key test is the key. -/
theorem keyTest_sem (hs : R.StaticOK) (i : ℕ) (hi : i ≤ R.n) (v : Fin R.n → ℤ) (gv : List ℤ)
    (hgv : ∀ a : Fin R.n, gv.getD a 0 = (R.G.mulVec v) a) (κ : List ℤ) (w : Fin R.n → ℤ) :
    R.TestSemV (R.keyTest i gv κ) w ↔ R.KeyHolds i v κ w := by
  have hQ := Q_nonneg hs w
  have hbv : R.condVal gv (ext w) = Bf R.G w v := by
    rw [condVal_ext]; unfold Bf; simp only [dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [hgv a]
  have hbj : ∀ j < i, R.condVal (R.hvec.getD j []) (ext w) = Bf R.G w (R.b j) := fun j hj => by
    have := bf_eq hs (ext w) j (by omega)
    rw [vecOf_ext] at this
    rw [this]; rfl
  simp only [TestSemV, TestSem, keyTest, keyBase, KeyHolds, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, by rw [← hbv]; exact h2 _ (Or.inr rfl), fun j hj => ?_⟩
    rw [← hbj j hj]; exact h2 _ (Or.inl ⟨j, hj, rfl⟩)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun c hc => ?_⟩
    rcases hc with ⟨j, hj, rfl⟩ | rfl
    · rw [hbj j hj]; exact h3 j hj
    · rw [hbv]; exact h2

/-! ### The data and checks of the refined levels -/

/-- A refined level `(i, packed candidates, keys)` decoded: `(i, vectors, G vectors, keys)`. -/
def decodeRef (R : RowData) (r : ℕ × List ℕ × List (List ℤ)) :
    ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ) :=
  (r.1, r.2.1.map R.candVec, r.2.1.map R.candG, r.2.2)

/-- The refined levels, decoded. -/
def refinesD (R : RowData) : List (ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ)) := R.refines.map R.decodeRef

/-- The packed key tests of the refined levels: per key, the packed base test and the packed condition of each
candidate. -/
def refTestsOf (R : RowData) : List (List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) :=
  R.refinesD.map fun r => r.2.2.2.map fun κ =>
    (R.packTest (R.keyBase r.1 κ), r.2.2.1.map fun gv => R.packCond (gv, κ.getD 1 0))

/-- The same tests computed from the packed candidates (for the kernel; `refTestsP_eq`). -/
def refTestsP (R : RowData) : List (List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) :=
  R.refines.map fun r => r.2.2.map fun κ =>
    (R.packTest (R.keyBase r.1 κ), r.2.1.map fun X => R.packCondP X (κ.getD 1 0))

/-- The first number is not among the others, which increase strictly: a duplicate test in linear time. -/
def distinctN (l : List ℕ) : Bool := decide (l.headD 0 ∉ l.tail) && decide (List.IsChain (· < ·) l.tail)

/-- The checks of one refined level: the first candidate is `b_i`, the candidates are distinct and pass `candP`. -/
def refOK (R : RowData) (r : ℕ × List ℕ × List (List ℤ)) : Bool :=
  decide (r.1 < R.n) && decide (0 ≤ R.betaF r.1 r.1 ∧ R.betaF r.1 r.1 ≤ R.c) && decide (r.2.1 ≠ []) &&
    distinctN r.2.1 && decide (R.candVec (r.2.1.headD 0) = (List.range R.n).map fun a => lget R.base r.1 a) &&
    r.2.1.all (R.candP (R.betaF r.1 r.1).toNat r.1)

theorem distinctN_nodup {l : List ℕ} (h : distinctN l = true) : l.Nodup := by
  simp only [distinctN, Bool.and_eq_true, decide_eq_true_eq] at h
  cases l with
  | nil => exact List.nodup_nil
  | cons e l =>
    simp only [List.headD_cons, List.tail_cons] at h
    exact List.nodup_cons.2 ⟨h.1, List.Pairwise.imp ne_of_lt (List.isChain_iff_pairwise.1 h.2)⟩

theorem candP_valid {q i X : ℕ} (h : R.candP q i X = true) : R.validX X = true ∧ R.gOK X = true := by
  simp only [candP, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.2⟩

theorem refTestsP_eq (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES)
    (h : ∀ r ∈ R.refines, R.refOK r = true) : R.refTestsP = R.refTestsOf := by
  unfold refTestsP refTestsOf refinesD
  rw [List.map_map]
  refine List.map_congr_left fun r hr => ?_
  simp only [Function.comp, decodeRef, List.map_map]
  refine List.map_congr_left fun κ _ => ?_
  congr 1
  refine List.map_congr_left fun X hX => ?_
  have hc := h r hr
  simp only [refOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hv, hok⟩ := candP_valid (hc.2 X hX)
  exact packCondP_eq hs hg hO hv hok _

/-! ### The full check of a chunk -/

/-- The packed vector of a record with a sign, with the packed zero vector `Z`. -/
def packZ (Z : ℕ) (p : (ℕ × ℕ) × Bool) : ℕ := if p.2 then p.1.1 else Nat.sub (Nat.mul 2 Z) p.1.1

/-- The counts of the candidate conditions `ccs` on the records `W` (with signs) which passed the base test. -/
def candCounts (SH MOD OFF2 ONES Z : ℕ) (ccs : List (ℕ × ℕ × ℕ)) (W : List ((ℕ × ℕ) × Bool)) : List ℕ :=
  ccs.map fun cc => W.countP fun p =>
    condsOK SH MOD OFF2 (packZ Z p) (Nat.mod (Nat.div (Nat.mul (packZ Z p) ONES) SH) MOD) [cc]

/-- The counts of the candidate conditions `ccs` on the records `W`, or no counts (`[]`, all zero) when `W` is
empty: a chunk stores key counts only for the keys whose base test one of its records passes. -/
def candCountsS (SH MOD OFF2 ONES Z : ℕ) (ccs : List (ℕ × ℕ × ℕ)) (W : List ((ℕ × ℕ) × Bool)) : List ℕ :=
  cond W.isEmpty [] (candCounts SH MOD OFF2 ONES Z ccs W)

/-- The key counts of one refined level on a list of records: per key, the records (with signs) which pass the base
test are found once, then counted for each candidate (`candCountsS`). -/
def keyCountsR (SH MOD OFF2 ONES Z : ℕ) (rt : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)))
    (recs : List (ℕ × ℕ)) : List (List ℕ) :=
  rt.map fun kt => candCountsS SH MOD OFF2 ONES Z kt.2
    ((signed recs).filter fun p => linFast SH MOD OFF2 ONES kt.1 (packZ Z p) p.1.2)

/-- The full check of the records `recs` of the chunk which starts at `st`: no `bad`, the linear counts `lcs`, the
order facts, and the key counts `kcs` (per refined level, per key, per candidate). -/
def recsFull (R : RowData) (st : ℕ × ℕ) (lcs : List ℕ) (kcs : List (List (List ℕ))) (recs : List (ℕ × ℕ)) : Bool :=
  R.recsOK lcs recs && decide (List.IsChain (· < ·) (recs.map Prod.fst)) &&
  recs.all (fun r => decide (R.ZERO < r.1 ∧ st.1 ≤ r.1 ∧ r.1 < st.1 + 2 ^ (R.F * R.k0) ∧ r.2 ≤ R.c)) &&
  decide ((R.rtests.map fun rt => keyCountsR (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv R.ZERO rt recs) = kcs)

/-- The full check of the chunk which starts at `st`. -/
noncomputable def chunkFull (R : RowData) (st : ℕ × ℕ) (lcs : List ℕ) (kcs : List (List (List ℕ))) : Bool :=
  R.recsFull st lcs kcs (go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [])

/-! ### The check of a chunk in blocks of candidates

The key counts of a chunk with many records which pass base tests are checked in blocks of candidates, one
declaration each: `chunkBase` checks all but the key counts of the first `NB * M` candidates of each refined level,
`chunkKeys` the key counts of the candidates of the block `[b M, b M + M)` (`chunkFull_of_blocks`). -/

/-- The block `[a, a + M)` of a list. -/
def blkL {α : Type*} (a M : ℕ) (l : List α) : List α := (l.drop a).take M

/-- The key tests of a refined level for the candidates of the block `[a, a + M)`. -/
def blockRT (a M : ℕ) (rt : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) :
    List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)) :=
  rt.map fun kt => (kt.1, (kt.2.drop a).take M)

/-- The key tests of a refined level for the candidates from `a` on. -/
def dropRT (a : ℕ) (rt : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) :
    List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)) :=
  rt.map fun kt => (kt.1, kt.2.drop a)

/-- The checks of the records `recs` of the chunk which starts at `st`, except the key counts of the first `NM`
candidates of each refined level. -/
def recsBase (R : RowData) (st : ℕ × ℕ) (lcs : List ℕ) (kcs : List (List (List ℕ))) (NM : ℕ)
    (recs : List (ℕ × ℕ)) : Bool :=
  R.recsOK lcs recs && decide (List.IsChain (· < ·) (recs.map Prod.fst)) &&
  recs.all (fun r => decide (R.ZERO < r.1 ∧ st.1 ≤ r.1 ∧ r.1 < st.1 + 2 ^ (R.F * R.k0) ∧ r.2 ≤ R.c)) &&
  decide ((R.rtests.map fun rt => keyCountsR (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv R.ZERO (dropRT NM rt)
    recs) = kcs.map fun x => x.map (List.drop NM))

/-- The key counts of the candidates of the block `[a, a + M)` of each refined level on the records `recs`. -/
def recsKeys (R : RowData) (kcs : List (List (List ℕ))) (a M : ℕ) (recs : List (ℕ × ℕ)) : Bool :=
  decide ((R.rtests.map fun rt => keyCountsR (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv R.ZERO
    (blockRT a M rt) recs) = kcs.map fun x => x.map (blkL a M))

/-- `recsBase` on the records of the chunk which starts at `st`. -/
noncomputable def chunkBase (R : RowData) (st : ℕ × ℕ) (lcs : List ℕ) (kcs : List (List (List ℕ))) (NM : ℕ) :
    Bool :=
  R.recsBase st lcs kcs NM
    (go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [])

/-- `recsKeys` on the records of the chunk which starts at `st`. -/
noncomputable def chunkKeys (R : RowData) (st : ℕ × ℕ) (kcs : List (List (List ℕ))) (a M : ℕ) : Bool :=
  R.recsKeys kcs a M (go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [])

/-- The order facts of the front. -/
def frontB (R : RowData) (front : List (ℕ × ℕ)) : Bool :=
  decide (List.IsChain (· < ·) (front.map Prod.fst)) && front.all fun st => decide (st.1 % 2 ^ (R.F * R.k0) = 0)

/-- The count of the packed test `ct` on the records with signs. -/
def countSigned (R : RowData) (ct : ℕ × List (ℕ × ℕ × ℕ)) (recs : List (ℕ × ℕ)) : ℕ :=
  ((signed recs).filter fun p => linFast (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv ct (R.packOf p.1 p.2) p.1.2).length

theorem chunkFull_spec (hT : R.tablesB = true) (hk : R.k0 ≤ R.n) (st : ℕ × ℕ) (lcs : List ℕ)
    (kcs : List (List (List ℕ))) (h : R.chunkFull st lcs kcs = true) :
    (∀ r ∈ R.toSetup.chunk R.fuel R.k0 st, r ≠ bad) ∧
      (∀ i < R.n, R.linCount i (R.toSetup.chunk R.fuel R.k0 st) = nget lcs i) ∧
      R.OrderOK st (R.toSetup.chunk R.fuel R.k0 st) ∧
      (R.rtests.map fun rt => keyCountsR (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv R.ZERO rt
        (R.toSetup.chunk R.fuel R.k0 st)) = kcs := by
  obtain ⟨hlv, -, -, -⟩ := tablesB_spec hT
  have hch : go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [] =
      R.toSetup.chunk R.fuel R.k0 st := by rw [levels_take hlv hk]; rfl
  unfold chunkFull recsFull at h
  rw [hch] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hrecs := chunkFast_spec hT hk st lcs (by unfold chunkFast; rw [hch]; exact h1)
  exact ⟨hrecs.1, hrecs.2, ⟨List.isChain_iff_pairwise.1 h2, h3⟩, h4⟩

theorem candCountsS_block (SH MOD OFF2 ONES Z a M : ℕ) (ccs : List (ℕ × ℕ × ℕ)) (W : List ((ℕ × ℕ) × Bool)) :
    candCountsS SH MOD OFF2 ONES Z ((ccs.drop a).take M) W = blkL a M (candCountsS SH MOD OFF2 ONES Z ccs W) := by
  cases W with
  | nil => simp [candCountsS, blkL]
  | cons p W => simp only [candCountsS, List.isEmpty_cons, Bool.cond_false, candCounts, blkL, List.map_take, List.map_drop]

theorem candCountsS_drop (SH MOD OFF2 ONES Z a : ℕ) (ccs : List (ℕ × ℕ × ℕ)) (W : List ((ℕ × ℕ) × Bool)) :
    candCountsS SH MOD OFF2 ONES Z (ccs.drop a) W = (candCountsS SH MOD OFF2 ONES Z ccs W).drop a := by
  cases W with
  | nil => simp [candCountsS]
  | cons p W => simp only [candCountsS, List.isEmpty_cons, Bool.cond_false, candCounts, List.map_drop]

theorem keyCountsR_block (SH MOD OFF2 ONES Z a M : ℕ) (rt : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)))
    (recs : List (ℕ × ℕ)) :
    keyCountsR SH MOD OFF2 ONES Z (blockRT a M rt) recs = (keyCountsR SH MOD OFF2 ONES Z rt recs).map (blkL a M) := by
  simp only [keyCountsR, blockRT, List.map_map, Function.comp_def, candCountsS_block]

theorem keyCountsR_drop (SH MOD OFF2 ONES Z a : ℕ) (rt : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)))
    (recs : List (ℕ × ℕ)) :
    keyCountsR SH MOD OFF2 ONES Z (dropRT a rt) recs = (keyCountsR SH MOD OFF2 ONES Z rt recs).map (List.drop a) := by
  simp only [keyCountsR, dropRT, List.map_map, Function.comp_def, candCountsS_drop]

/-- A list is the concatenation of its blocks `[b M, b M + M)` (`b < NB`) and its part from `NB M` on. -/
theorem flatten_blocks {α : Type*} (M : ℕ) (l : List α) : ∀ NB : ℕ,
    ((List.range NB).map fun b => blkL (b * M) M l).flatten ++ l.drop (NB * M) = l
  | 0 => by simp
  | NB + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
      List.append_assoc, blkL]
    have : (l.drop (NB * M)).take M ++ l.drop ((NB + 1) * M) = l.drop (NB * M) := by
      conv_rhs => rw [← List.take_append_drop M (l.drop (NB * M))]
      rw [List.drop_drop, Nat.succ_mul]
    rw [this, flatten_blocks M l NB]

theorem eq_of_blocks1 {α : Type*} (M NB : ℕ) {l l' : List α} (hb : ∀ b < NB, blkL (b * M) M l = blkL (b * M) M l')
    (ht : l.drop (NB * M) = l'.drop (NB * M)) : l = l' := by
  rw [← flatten_blocks M l NB, ← flatten_blocks M l' NB, ht]
  congr 2
  exact List.map_congr_left fun b hb' => hb b (List.mem_range.1 hb')

theorem eq_of_blocks2 (M NB : ℕ) : ∀ {X Y : List (List ℕ)},
    (∀ b < NB, X.map (blkL (b * M) M) = Y.map (blkL (b * M) M)) →
    X.map (List.drop (NB * M)) = Y.map (List.drop (NB * M)) → X = Y
  | [], [], _, _ => rfl
  | [], _ :: _, _, ht => by simp at ht
  | _ :: _, [], _, ht => by simp at ht
  | x :: X, y :: Y, hb, ht => by
    simp only [List.map_cons, List.cons.injEq] at hb ht
    rw [eq_of_blocks1 M NB (fun b h => (hb b h).1) ht.1, eq_of_blocks2 M NB (fun b h => (hb b h).2) ht.2]

theorem eq_of_blocks3 {α : Type*} (M NB : ℕ) (F : α → List (List ℕ)) :
    ∀ {rts : List α} {B : List (List (List ℕ))},
    (∀ b < NB, (rts.map fun rt => (F rt).map (blkL (b * M) M)) = B.map fun x => x.map (blkL (b * M) M)) →
    ((rts.map fun rt => (F rt).map (List.drop (NB * M))) = B.map fun x => x.map (List.drop (NB * M))) →
    rts.map F = B
  | [], [], _, _ => rfl
  | [], _ :: _, _, ht => by simp at ht
  | _ :: _, [], _, ht => by simp at ht
  | rt :: rts, x :: B, hb, ht => by
    simp only [List.map_cons, List.cons.injEq] at hb ht ⊢
    exact ⟨eq_of_blocks2 M NB (fun b h => (hb b h).1) ht.1, eq_of_blocks3 M NB F (fun b h => (hb b h).2) ht.2⟩

/-- The full check of a chunk from its checks in blocks of candidates. -/
theorem chunkFull_of_blocks (st : ℕ × ℕ) (lcs : List ℕ) (kcs : List (List (List ℕ))) (M NB : ℕ)
    (h0 : R.chunkBase st lcs kcs (NB * M) = true) (hb : ∀ b < NB, R.chunkKeys st kcs (b * M) M = true) :
    R.chunkFull st lcs kcs = true := by
  unfold chunkFull recsFull
  unfold chunkBase recsBase at h0
  unfold chunkKeys recsKeys at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 hb ⊢
  refine ⟨h0.1, eq_of_blocks3 M NB _ (fun b h => ?_) ?_⟩
  · have := hb b h
    simp only [keyCountsR_block] at this
    exact this
  · have := h0.2
    simp only [keyCountsR_drop] at this
    exact this

theorem eq_of_blocksRT1 (M NB : ℕ) : ∀ {x y : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))},
    (∀ b < NB, blockRT (b * M) M x = blockRT (b * M) M y) → dropRT (NB * M) x = dropRT (NB * M) y → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, ht => by simp [dropRT] at ht
  | _ :: _, [], _, ht => by simp [dropRT] at ht
  | kt :: x, kt' :: y, hb, ht => by
    simp only [blockRT, dropRT, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hb ht
    rw [Prod.ext ht.1.1 (eq_of_blocks1 M NB (fun b h => (hb b h).1.2) ht.1.2),
      eq_of_blocksRT1 M NB (fun b h => (hb b h).2) ht.2]

theorem eq_of_blocksRT (M NB : ℕ) : ∀ {X Y : List (List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)))},
    (∀ b < NB, X.map (blockRT (b * M) M) = Y.map (blockRT (b * M) M)) →
    X.map (dropRT (NB * M)) = Y.map (dropRT (NB * M)) → X = Y
  | [], [], _, _ => rfl
  | [], _ :: _, _, ht => by simp at ht
  | _ :: _, [], _, ht => by simp at ht
  | x :: X, y :: Y, hb, ht => by
    simp only [List.map_cons, List.cons.injEq] at hb ht
    rw [eq_of_blocksRT1 M NB (fun b h => (hb b h).1) ht.1, eq_of_blocksRT M NB (fun b h => (hb b h).2) ht.2]

/-- The packed key tests from their checks on the blocks `[b M, b M + M)` (`b < NB`) of candidates and on the
candidates from `NB M` on. -/
theorem rtests_eq_of_blocks (M NB : ℕ)
    (hb : ∀ b < NB, R.rtests.map (blockRT (b * M) M) = R.refTestsP.map (blockRT (b * M) M))
    (ht : R.rtests.map (dropRT (NB * M)) = R.refTestsP.map (dropRT (NB * M))) : R.rtests = R.refTestsP :=
  eq_of_blocksRT M NB hb ht

variable (R) in
/-- The checks of a refined level without the checks of its candidates (`refOK_eq`). -/
def refHead (r : ℕ × List ℕ × List (List ℤ)) : Bool :=
  decide (r.1 < R.n) && decide (0 ≤ R.betaF r.1 r.1 ∧ R.betaF r.1 r.1 ≤ R.c) && decide (r.2.1 ≠ []) &&
    distinctN r.2.1 && decide (R.candVec (r.2.1.headD 0) = (List.range R.n).map fun a => lget R.base r.1 a)

variable (R) in
/-- The checks of the candidates of the block `drop a, take m` of the refined level `ri`. -/
def refCandsOKr (ri a m : ℕ) : Bool :=
  (((R.refines.getD ri (0, [], [])).2.1.drop a).take m).all
    (R.candP (R.betaF (R.refines.getD ri (0, [], [])).1 (R.refines.getD ri (0, [], [])).1).toNat
      (R.refines.getD ri (0, [], [])).1)

theorem refOK_eq (r : ℕ × List ℕ × List (List ℤ)) :
    R.refOK r = (R.refHead r && r.2.1.all (R.candP (R.betaF r.1 r.1).toNat r.1)) := rfl

/-- A test holds on a list if it holds on its blocks of size `M`. -/
theorem all_blocks (f : ℕ → Bool) (M : ℕ) : ∀ (K : ℕ) (l : List ℕ), l.length ≤ K * M →
    (∀ k < K, ((l.drop (k * M)).take M).all f = true) → l.all f = true
  | 0, l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | K + 1, l, h, hb => by
    rw [← List.take_append_drop M l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (Nat.succ_pos K),
      all_blocks f M K (l.drop M) (by rw [List.length_drop]; rw [Nat.succ_mul] at h; omega) fun k hk => ?_⟩
    have := hb (k + 1) (by omega)
    rwa [List.drop_drop, show M + k * M = (k + 1) * M by rw [Nat.succ_mul, Nat.add_comm]]

/-- **The checks of the refined levels in blocks**: the checks without the candidates, and for each level the
checks of its candidates in blocks of size `M`. -/
theorem refs_ok_of_blocks (hh : R.refines.all R.refHead = true)
    (hb : ∀ ri < R.refines.length, ∃ M K, (R.refines.getD ri (0, [], [])).2.1.length ≤ K * M ∧
      ∀ k < K, R.refCandsOKr ri (k * M) M = true) :
    R.refines.all R.refOK = true := by
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hr
  have hat : R.refines.getD ri (0, [], []) = R.refines[ri] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
  obtain ⟨M, K, hlen, hk⟩ := hb ri hri
  rw [refOK_eq, Bool.and_eq_true]
  refine ⟨List.all_eq_true.1 hh _ (List.getElem_mem hri), ?_⟩
  rw [← hat]
  exact all_blocks _ M K _ hlen fun k hk' => hk k hk'

/-! ### The bound of each level -/

/-- The index of the refined level `i`, if there is one. -/
def refIdx (R : RowData) (i : ℕ) : Option ℕ := R.refinesD.findIdx? fun r => decide (r.1 = i)

/-- The refined level with index `ri`. -/
def refAt (R : RowData) (ri : ℕ) : ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ) :=
  R.refinesD.getD ri (0, [], [], [])

/-- The keys of level `i`. -/
def keysOf (R : RowData) (i : ℕ) : List (List ℤ) :=
  match R.refIdx i with
  | some ri => (R.refAt ri).2.2.2
  | none => []

/-- The linear total of level `i`. -/
def linTot (lcounts : List (List ℕ)) (i : ℕ) : ℕ := (lcounts.map fun c => nget c i).sum

/-- The key total of refined level `ri`, key `k`, candidate `m`. -/
def keyTot (kcounts : List (List (List (List ℕ)))) (ri k m : ℕ) : ℕ :=
  (kcounts.map fun c => ((c.getD ri []).getD k []).getD m 0).sum

/-! The bound of a refined level is computed in time linear in the number of key counts: the key totals of each key
are added up once, element by element, over the chunks (`keyTotL`), and compared with those of candidate `0` in one
pass (`eqFlags`, `keyFlags`, `goodL`). -/

/-- The element-wise sum of two lists (zero beyond the shorter one). -/
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => Nat.add a b :: addL l l'

/-- The key totals of refined level `ri`, key `k`, per candidate: the key counts of the chunks added up. -/
def keyTotL (kcounts : List (List (List (List ℕ)))) (ri k : ℕ) : List ℕ :=
  kcounts.foldr (fun c acc => addL ((c.getD ri []).getD k []) acc) []

/-- The flags `t_m = t0` for `m < L` (zero beyond the list `t`). -/
def eqFlags (t0 : ℕ) : ℕ → List ℕ → List Bool
  | 0, _ => []
  | L + 1, [] => Nat.beq 0 t0 :: eqFlags t0 L []
  | L + 1, a :: t => Nat.beq a t0 :: eqFlags t0 L t

/-- The flags of the `L` candidates of refined level `ri` with `K` keys: candidate `m` has the key totals of
candidate `0` (`keyFlags_spec`). -/
def keyFlags (kcounts : List (List (List (List ℕ)))) (ri K L : ℕ) : List Bool :=
  (List.range K).foldr
    (fun k acc => List.zipWith and (eqFlags ((keyTotL kcounts ri k).headD 0) L (keyTotL kcounts ri k)) acc)
    (List.replicate L true)

/-- The flags of the candidates of the refined level `ri` (of level `i`) which pass the key tests and the
integrality tests (`goodL_spec`). -/
def goodL (R : RowData) (kcounts : List (List (List (List ℕ)))) (i ri : ℕ) : List Bool :=
  List.zipWith (fun b v => b && R.intOKL i v)
    (keyFlags kcounts ri (R.refAt ri).2.2.2.length (R.refAt ri).2.1.length) (R.refAt ri).2.1

/-- The bound of level `i`. -/
def Nlev (R : RowData) (lcounts : List (List ℕ)) (kcounts : List (List (List (List ℕ)))) (i : ℕ) : ℕ :=
  match R.refIdx i with
  | none => linTot lcounts i
  | some ri => (R.goodL kcounts i ri).countP id

theorem addL_getD : ∀ (l l' : List ℕ) (m : ℕ), (addL l l').getD m 0 = l.getD m 0 + l'.getD m 0
  | [], l', m => by simp [addL]
  | a :: l, [], m => by simp [addL]
  | a :: l, b :: l', 0 => by simp [addL]
  | a :: l, b :: l', m + 1 => by simp only [addL, List.getD_cons_succ]; exact addL_getD l l' m

theorem keyTotL_getD (kcounts : List (List (List (List ℕ)))) (ri k m : ℕ) :
    (keyTotL kcounts ri k).getD m 0 = keyTot kcounts ri k m := by
  induction kcounts with
  | nil => simp [keyTotL, keyTot]
  | cons c cs ih =>
    simp only [keyTotL, keyTot] at ih ⊢
    rw [List.foldr_cons, addL_getD, ih, List.map_cons, List.sum_cons]

theorem eqFlags_length (t0 : ℕ) : ∀ (L : ℕ) (t : List ℕ), (eqFlags t0 L t).length = L
  | 0, _ => rfl
  | L + 1, [] => by simp [eqFlags, eqFlags_length t0 L []]
  | L + 1, a :: t => by simp [eqFlags, eqFlags_length t0 L t]

theorem eqFlags_getD (t0 : ℕ) : ∀ (L : ℕ) (t : List ℕ) (m : ℕ), m < L →
    (eqFlags t0 L t).getD m false = Nat.beq (t.getD m 0) t0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, [], 0, _ => by simp [eqFlags]
  | L + 1, a :: t, 0, _ => by simp [eqFlags]
  | L + 1, [], m + 1, h => by
    simp only [eqFlags, List.getD_cons_succ]; rw [eqFlags_getD t0 L [] m (by omega)]; simp
  | L + 1, a :: t, m + 1, h => by
    simp only [eqFlags, List.getD_cons_succ]; exact eqFlags_getD t0 L t m (by omega)

theorem getD_zipWith_lt {α β γ : Type*} (f : α → β → γ) : ∀ (a : List α) (b : List β) (m : ℕ) (da : α) (db : β)
    (dc : γ), m < a.length → m < b.length → (List.zipWith f a b).getD m dc = f (a.getD m da) (b.getD m db)
  | x :: a, y :: b, 0, _, _, _, _, _ => rfl
  | x :: a, y :: b, m + 1, da, db, dc, h1, h2 => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact getD_zipWith_lt f a b m da db dc (by simpa using h1) (by simpa using h2)
  | [], _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)

theorem foldr_flags (L : ℕ) (f : ℕ → List Bool) (hf : ∀ k, (f k).length = L) : ∀ ks : List ℕ,
    (ks.foldr (fun k acc => List.zipWith and (f k) acc) (List.replicate L true)).length = L ∧
    ∀ m < L, ((ks.foldr (fun k acc => List.zipWith and (f k) acc) (List.replicate L true)).getD m false = true ↔
      ∀ k ∈ ks, (f k).getD m false = true)
  | [] => ⟨by simp, fun m hm => by simp [List.getD_eq_getElem?_getD, hm]⟩
  | k :: ks => by
    obtain ⟨h1, h2⟩ := foldr_flags L f hf ks
    refine ⟨by simp [List.length_zipWith, hf k, h1], fun m hm => ?_⟩
    rw [List.foldr_cons, getD_zipWith_lt _ _ _ m false false false (by rw [hf k]; exact hm) (by rw [h1]; exact hm),
      Bool.and_eq_true, h2 m hm]
    simp

theorem headD_eq_getD (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

theorem keyFlags_spec (kcounts : List (List (List (List ℕ)))) (ri K L : ℕ) : (keyFlags kcounts ri K L).length = L ∧
    ∀ m < L, ((keyFlags kcounts ri K L).getD m false = true ↔
      ∀ k < K, keyTot kcounts ri k m = keyTot kcounts ri k 0) := by
  obtain ⟨h1, h2⟩ := foldr_flags L (fun k => eqFlags ((keyTotL kcounts ri k).headD 0) L (keyTotL kcounts ri k))
    (fun k => eqFlags_length _ _ _) (List.range K)
  refine ⟨h1, fun m hm => ?_⟩
  rw [keyFlags, h2 m hm]
  simp only [List.mem_range, eqFlags_getD _ L _ m hm, Nat.beq_eq, keyTotL_getD, headD_eq_getD]

theorem goodL_spec (kcounts : List (List (List (List ℕ)))) (i ri : ℕ) :
    (R.goodL kcounts i ri).length = (R.refAt ri).2.1.length ∧
    ∀ m < (R.refAt ri).2.1.length, ((R.goodL kcounts i ri).getD m false = true ↔
      (∀ k < (R.refAt ri).2.2.2.length, keyTot kcounts ri k m = keyTot kcounts ri k 0) ∧
        R.intOKL i ((R.refAt ri).2.1.getD m []) = true) := by
  obtain ⟨h1, h2⟩ := keyFlags_spec kcounts ri (R.refAt ri).2.2.2.length (R.refAt ri).2.1.length
  refine ⟨by simp [goodL, List.length_zipWith, h1], fun m hm => ?_⟩
  rw [← h2 m hm, goodL, getD_zipWith_lt _ _ _ m false [] false (by rw [h1]; exact hm) hm, Bool.and_eq_true]

theorem countP_id_eq : ∀ l : List Bool,
    l.countP id = ((List.range l.length).filter fun m => l.getD m false).length
  | [] => rfl
  | b :: l => by
    rw [List.countP_cons, countP_id_eq l, List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    cases b <;> simp [Function.comp_def]

/-- The class of level `i`: the key class, cut by the integrality tests. -/
def classOf (R : RowData) (i : ℕ) : Set (Fin R.n → ℤ) := {v | v ∈ R.keyClass i (R.keysOf i) ∧ R.IntOK i v}

/-- All the facts which the checks of a row give. -/
structure RowOK (R : RowData) (front : List (ℕ × ℕ)) (lcounts : List (List ℕ))
    (kcounts : List (List (List (List ℕ)))) : Prop where
  hs : R.StaticOK
  hb : R.BaseOK
  he : R.EnumOK
  hO : R.ONESv = R.ONES
  hZ : R.ZERO = R.toSetup.zeroPack
  hg : R.GramBound
  hint : R.intsB = true
  hrt : R.rtests = R.refTestsOf
  href : ∀ r ∈ R.refines, R.refOK r = true
  hfront : R.toSetup.front R.fuel R.k0 R.E0 = front
  ho : R.AllOrder front
  lin : ∀ i < R.n, R.linCount i (R.allRecs front) = linTot lcounts i
  key : ∀ ri < R.refinesD.length, ∀ m < (R.refAt ri).2.1.length, ∀ k < (R.refAt ri).2.2.2.length,
    R.countSigned (R.packTest (R.keyTest (R.refAt ri).1 ((R.refAt ri).2.2.1.getD m []) ((R.refAt ri).2.2.2.getD k [])))
      (R.allRecs front) = keyTot kcounts ri k m
  hlin : ∀ ri < R.refinesD.length, linTot lcounts (R.refAt ri).1 = (R.refAt ri).2.1.length

theorem refOK_spec (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES) (hZ : R.ZERO = R.toSetup.zeroPack)
    (r0 : ℕ × List ℕ × List (List ℤ)) (h : R.refOK r0 = true) :
    (R.decodeRef r0).1 < R.n ∧ (R.decodeRef r0).2.1.length = (R.decodeRef r0).2.2.1.length ∧
      (R.decodeRef r0).2.1 ≠ [] ∧ R.vecL ((R.decodeRef r0).2.1.getD 0 []) = R.b (R.decodeRef r0).1 ∧
      (∀ m < (R.decodeRef r0).2.1.length, ∀ m' < (R.decodeRef r0).2.1.length,
        R.vecL ((R.decodeRef r0).2.1.getD m []) = R.vecL ((R.decodeRef r0).2.1.getD m' []) → m = m') ∧
      ∀ m < (R.decodeRef r0).2.1.length,
        (∀ a : Fin R.n, ((R.decodeRef r0).2.2.1.getD m []).getD a 0 =
          (R.G.mulVec (R.vecL ((R.decodeRef r0).2.1.getD m []))) a) ∧
        R.CondBounded ((R.decodeRef r0).2.2.1.getD m [], 0) ∧
        R.vecL ((R.decodeRef r0).2.1.getD m []) ∈ R.linClass (R.decodeRef r0).1 := by
  obtain ⟨i, Xs, keys⟩ := r0
  simp only [refOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hβ⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [betaF_eq] at hβ h5
  have hvec : ∀ X, R.vecL (R.candVec X) = R.vecOf (R.toSetup.unpack X) := fun X => by
    funext a; simp only [vecL, vecOf]; exact candVec_getD X a a.2
  have hgetC : ∀ m < Xs.length, (Xs.map R.candVec).getD m [] = R.candVec (Xs.getD m 0) := fun m hm => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some,
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hgetG : ∀ m < Xs.length, (Xs.map R.candG).getD m [] = R.candG (Xs.getD m 0) := fun m hm => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some,
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hcand : ∀ m < Xs.length, R.candP (R.beta i i).toNat i (Xs.getD m 0) = true := fun m hm =>
    h5 _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]; exact List.getElem_mem hm)
  refine ⟨h1, by simp [decodeRef], by simpa [decodeRef] using h2, ?_, ?_, ?_⟩
  · have hne : 0 < Xs.length := List.length_pos_iff.2 h2
    show R.vecL ((Xs.map R.candVec).getD 0 []) = R.b i
    rw [hgetC 0 hne]
    have hh : Xs.headD 0 = Xs.getD 0 0 := by cases Xs <;> rfl
    rw [← hh, h4]
    funext a
    simp only [vecL, b, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.2, Option.map_some,
      Option.getD_some]
  · intro m hm m' hm' he
    simp only [decodeRef, List.length_map] at hm hm'
    change R.vecL ((Xs.map R.candVec).getD m []) = R.vecL ((Xs.map R.candVec).getD m' []) at he
    rw [hgetC m hm, hgetC m' hm', hvec, hvec] at he
    obtain ⟨-, hpk, -⟩ := candP_spec hs hg hO hZ _ _ _ h1.le (hcand m hm)
    obtain ⟨-, hpk', -⟩ := candP_spec hs hg hO hZ _ _ _ h1.le (hcand m' hm')
    have hX : Xs.getD m 0 = Xs.getD m' 0 := by
      rw [← hpk, ← hpk']
      unfold Setup.packFrom
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      have := congrFun he ⟨a, ha.2⟩
      simp only [vecOf] at this
      rw [this]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some] at hX
    exact (distinctN_nodup h3).getElem_inj_iff.1 hX
  · intro m hm
    simp only [decodeRef, List.length_map] at hm
    obtain ⟨-, -, hne0, hG, hB, hQ, hBf⟩ := candP_spec hs hg hO hZ _ _ _ h1.le (hcand m hm)
    have hQ' : Q R.G (R.vecOf (R.toSetup.unpack (Xs.getD m 0))) = R.beta i i := by
      rw [hQ, Int.toNat_of_nonneg hβ.1]
    simp only [decodeRef]
    rw [hgetG m hm, hgetC m hm, hvec]
    exact ⟨hG, hB, hne0, by rw [hQ']; exact hβ.2, hQ', hBf⟩

theorem ncard_range_filter (L : ℕ) (p : ℕ → Bool) :
    {m | m < L ∧ p m = true}.ncard = ((List.range L).filter p).length := by
  classical
  have : {m | m < L ∧ p m = true} = ↑((List.range L).filter p).toFinset := by
    ext m; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

/-- At a refined level `i` (with index `ri`), every vector of the class of level `i` is a candidate which passes
the key and integrality tests (`goodL`). -/
theorem classOf_sub_good {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (h : R.RowOK front lcounts kcounts) (i : ℕ) (hi : i < R.n) {ri : ℕ} (hr : R.refIdx i = some ri) :
    R.classOf i ⊆ (fun m => R.vecL ((R.refAt ri).2.1.getD m [])) ''
      {m | m < (R.refAt ri).2.1.length ∧ (R.goodL kcounts i ri).getD m false = true} := by
  have hβ : 0 ≤ R.beta i i := by have := h.hb.betaPos i hi; omega
  obtain ⟨hlinle, hlinfin⟩ := ncard_linClass_le h.hs h.he i hi.le hβ
  rw [h.hfront, h.lin i hi] at hlinle
  obtain ⟨hri, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hr
  have hri' : ri < R.refines.length := by simpa [refinesD] using hri
  have hrat : R.refAt ri = R.decodeRef R.refines[ri] := by
    simp [refAt, refinesD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hri']
  have hr1 : (R.refAt ri).1 = i := by
    have : (R.refAt ri).1 = R.refinesD[ri].1 := by
      simp [refAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri]
    rw [this]; simpa using hp
  have hok := h.href R.refines[ri] (List.getElem_mem hri')
  obtain ⟨-, hlen, -, hhead, hinj, hcand⟩ := refOK_spec h.hs h.hg h.hO h.hZ _ hok
  obtain ⟨-, hgood⟩ := R.goodL_spec kcounts i ri
  rw [← hrat] at hlen hhead hinj hcand
  rw [hr1] at hhead hcand
  set r := R.refAt ri with hrdef
  let V : ℕ → (Fin R.n → ℤ) := fun m => R.vecL (r.2.1.getD m [])
  have hVsub : V '' {m | m < r.2.1.length} ⊆ R.linClass i := by
    rintro _ ⟨m, hm, rfl⟩; exact (hcand m hm).2.2
  have hVcard : (V '' {m | m < r.2.1.length}).ncard = r.2.1.length := by
    rw [Set.InjOn.ncard_image (fun m hm m' hm' e => hinj m hm m' hm' e)]
    have := ncard_range_filter r.2.1.length (fun _ => true)
    simpa using this
  have hlin_eq : R.linClass i = V '' {m | m < r.2.1.length} := by
    refine (Set.eq_of_subset_of_ncard_le hVsub ?_ hlinfin).symm
    rw [hVcard, ← h.hlin ri hri, hr1]; exact hlinle
  have hcnt : ∀ m < r.2.1.length, ∀ k < r.2.2.2.length,
      R.cntTrue i (V m) (r.2.2.2.getD k []) = keyTot kcounts ri k m := by
    intro m hm k hk
    have hkey := h.key ri hri m hm k hk
    rw [← hrdef, hr1] at hkey
    rw [← hkey, countSigned, count_test h.hs h.he h.hO h.hZ h.hfront h.ho]
    · unfold cntTrue
      congr 1
      ext w
      simp only [Set.mem_ofPred_eq]
      exact and_congr Iff.rfl (keyTest_sem h.hs i hi.le (V m) _ (hcand m hm).1 _ w).symm
    · intro c hc
      simp only [keyTest, keyBase, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hc
      rcases hc with ⟨j, hj, rfl⟩ | rfl
      · exact fun a ha => h.hs.hvecBound j (by omega) a ha
      · exact (hcand m hm).2.1
  have hsub : R.classOf i ⊆ V '' {m | m < r.2.1.length ∧ (R.goodL kcounts i ri).getD m false = true} := by
    rintro v ⟨⟨hv, hkeys⟩, hint⟩
    rw [hlin_eq] at hv
    obtain ⟨m, hm, rfl⟩ := hv
    change m < r.2.1.length at hm
    refine ⟨m, ⟨hm, (hgood m hm).2 ⟨fun k hk => ?_, (intOKL_iff i _).2 fun t ht a => hint t ht a⟩⟩, rfl⟩
    have hne : 0 < r.2.1.length := by omega
    have := hkeys (r.2.2.2.getD k []) (by
      simp only [keysOf, hr, hrdef]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk)
    rw [hcnt m hm k hk, ← hhead, hcnt 0 hne k hk] at this
    exact this
  exact hsub

theorem level_bound {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (h : R.RowOK front lcounts kcounts) (i : ℕ) (hi : i < R.n) :
    (R.classOf i).ncard ≤ R.Nlev lcounts kcounts i := by
  have hβ : 0 ≤ R.beta i i := by have := h.hb.betaPos i hi; omega
  obtain ⟨hlinle, hlinfin⟩ := ncard_linClass_le h.hs h.he i hi.le hβ
  rw [h.hfront, h.lin i hi] at hlinle
  unfold Nlev
  cases hr : R.refIdx i with
  | none =>
    have hsub : R.classOf i ⊆ R.linClass i := fun v hv => by
      have h1 := hv.1
      simp only [keysOf, hr] at h1
      exact h1.1
    exact (Set.ncard_le_ncard hsub hlinfin).trans hlinle
  | some ri =>
    simp only
    have hsub := classOf_sub_good h i hi hr
    obtain ⟨hglen, -⟩ := R.goodL_spec kcounts i ri
    set r := R.refAt ri
    set V : ℕ → (Fin R.n → ℤ) := fun m => R.vecL (r.2.1.getD m [])
    set M := {m | m < r.2.1.length ∧ (R.goodL kcounts i ri).getD m false = true} with hM
    have hMfin : M.Finite := (Set.finite_lt_nat r.2.1.length).subset fun m hm => hm.1
    calc (R.classOf i).ncard ≤ (V '' M).ncard := Set.ncard_le_ncard hsub (hMfin.image V)
      _ ≤ M.ncard := Set.ncard_image_le hMfin
      _ = ((List.range r.2.1.length).filter fun m => (R.goodL kcounts i ri).getD m false).length :=
        ncard_range_filter _ _
      _ = _ := by rw [countP_id_eq, hglen]

/-- The bound on `|Aut G|` from the facts of a row. -/
theorem card_aut_le_rowOK {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)}
    {kcounts : List (List (List (List ℕ)))} (h : R.RowOK front lcounts kcounts) :
    Nat.card (autGroup R.G) ≤ ∏ i ∈ range R.n, R.Nlev lcounts kcounts i := by
  have hβ : ∀ i < R.n, 0 ≤ R.beta i i := fun i hi => by have := h.hb.betaPos i hi; omega
  obtain ⟨-, hle⟩ := card_le_of_chain (G := autGroup R.G) R.b R.n (fun i => R.classOf i)
    (fun i hi g hg => ⟨smul_mem_keyClass h.hs h.hb i hi _ g hg, smul_intOK h.hint i g hg⟩)
    (fun i hi => (ncard_linClass_le h.hs h.he i hi.le (hβ i hi)).2.subset fun v hv => hv.1.1)
    (fun g hg => by
      refine aut_eq_one_of_fix (Matrix.of fun a j => lget R.base j a) (Matrix.of fun i j => lget R.adjB i j) R.δ
        h.hb.δne ?_ g fun j => ?_
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [h.hb.adj i j]; split_ifs <;> simp
      · exact hg j j.2)
  exact hle.trans (Finset.prod_le_prod fun i hi => level_bound h i (Finset.mem_range.1 hi))

theorem countSigned_flatMap (ct : ℕ × List (ℕ × ℕ × ℕ)) (front : List (ℕ × ℕ)) (f : ℕ × ℕ → List (ℕ × ℕ)) :
    R.countSigned ct (front.flatMap f) = (front.map fun st => R.countSigned ct (f st)).sum := by
  induction front with
  | nil => rfl
  | cons st rest ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [countSigned, signed, List.flatMap_append, List.filter_append, List.length_append]

theorem sum_chunks_gen {α β : Type*} (front : List α) (counts : List β) (f : α → ℕ) (g : β → ℕ) (d : α) (e : β)
    (hlen : counts.length = front.length) (h : ∀ j < front.length, f (front.getD j d) = g (counts.getD j e)) :
    (front.map f).sum = (counts.map g).sum := by
  induction front generalizing counts with
  | nil => simp at hlen; subst hlen; rfl
  | cons st rest ih =>
    cases counts with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.map_cons, List.sum_cons]
      congr 1
      · exact h 0 (by simp)
      · exact ih cs (by simpa using hlen) (fun j hj => h (j + 1) (by simpa using hj))

theorem candCountsS_getD (SH MOD OFF2 ONES Z : ℕ) (ccs : List (ℕ × ℕ × ℕ)) (W : List ((ℕ × ℕ) × Bool)) (m : ℕ) :
    (candCountsS SH MOD OFF2 ONES Z ccs W).getD m 0 = (candCounts SH MOD OFF2 ONES Z ccs W).getD m 0 := by
  cases W with
  | nil =>
    show 0 = _
    rw [candCounts, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ccs[m]? <;> rfl
  | cons p W => rfl

theorem keyCountsR_getD (hZ : R.ZERO = R.toSetup.zeroPack) (i : ℕ) (gvs keys : List (List ℤ))
    (k : ℕ) (hk : k < keys.length) (m : ℕ) (hm : m < gvs.length) (recs : List (ℕ × ℕ)) :
    ((keyCountsR (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv R.ZERO
        (keys.map fun κ => (R.packTest (R.keyBase i κ), gvs.map fun gv => R.packCond (gv, κ.getD 1 0))) recs).getD k
        []).getD m 0 =
      R.countSigned (R.packTest (R.keyTest i (gvs.getD m []) (keys.getD k []))) recs := by
  have hpz : ∀ p : (ℕ × ℕ) × Bool, packZ R.ZERO p = R.packOf p.1 p.2 := fun p => by
    simp only [packZ, packOf, Setup.negPack, hZ]; rfl
  rw [keyCountsR, getD_map_lt _ _ k (by simpa using hk) [] ((0, []), []), candCountsS_getD, candCounts,
    getD_map_lt _ _ m (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hm]) 0 (0, 0, 0),
    countSigned, List.countP_eq_length_filter, List.filter_filter]
  congr 1
  refine List.filter_congr fun p _ => ?_
  simp only [hpz, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some, linFast, packTest, keyTest, condsOK,
    List.map_append, List.all_append, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
  rw [Bool.and_comm, Bool.and_assoc]

/-- The facts of a row from its checks. -/
theorem rowOK_of_checks (front : List (ℕ × ℕ)) (lcounts : List (List ℕ)) (kcounts : List (List (List (List ℕ))))
    (hst : R.staticB = true) (hb : R.baseB = true) (hT : R.tablesB = true) (hgr : R.gramB = true)
    (hint : R.intsB = true) (hrt : R.rtests = R.refTestsP)
    (href : R.refines.all R.refOK = true) (he : R.enumB front = true) (hfo : R.frontB front = true)
    (hfront : R.toSetup.front R.fuel R.k0 R.E0 = front) (hlenL : lcounts.length = front.length)
    (hlenK : kcounts.length = front.length)
    (hch : ∀ j < front.length,
      R.chunkFull (front.getD j (0, 0)) (lcounts.getD j []) (kcounts.getD j []) = true)
    (hlin : ∀ ri < R.refinesD.length, linTot lcounts (R.refAt ri).1 = (R.refAt ri).2.1.length) :
    R.RowOK front lcounts kcounts := by
  have hs := staticB_spec hst
  have hbase := baseB_spec hb
  obtain ⟨hlv, ht, hO, hZ⟩ := tablesB_spec hT
  have hg := gramB_spec hgr
  have href' : ∀ r ∈ R.refines, R.refOK r = true := fun r hr => List.all_eq_true.1 href r hr
  have hrt' : R.rtests = R.refTestsOf := hrt.trans (refTestsP_eq hs hg hO href')
  simp only [enumB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
  have hchk := fun j hj => chunkFull_spec hT h2 _ _ _ (hch j hj)
  have hmem : ∀ st ∈ front, ∃ j < front.length, front.getD j (0, 0) = st := by
    intro st hst
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]⟩
  have henum : R.EnumOK := by
    refine ⟨h1, h2, h3, ?_, ?_, h4⟩
    · rw [hfront]; intro hb'; exact h5 bad hb' rfl
    · rw [hfront]; intro st hst hb'
      obtain ⟨j, hj, rfl⟩ := hmem st hst
      exact (hchk j hj).1 bad hb' rfl
  simp only [frontB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfo
  have ho : R.AllOrder front := by
    refine ⟨⟨List.isChain_iff_pairwise.1 hfo.1, hfo.2⟩, fun st hst => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hmem st hst
    exact (hchk j hj).2.2.1
  refine ⟨hs, hbase, henum, hO, hZ, hg, hint, hrt', href', hfront, ho, ?_, ?_, hlin⟩
  · intro i hi
    rw [allRecs, linCount_flatMap]
    exact sum_chunks front lcounts _ i (0, 0) hlenL fun j hj => (hchk j hj).2.1 i hi
  · intro ri hri m hm k hk
    have hri2 : ri < R.refines.length := by simpa [refinesD] using hri
    have hrat : R.refAt ri = R.decodeRef R.refines[ri] := by
      simp [refAt, refinesD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hri2]
    have hlen2 : (R.refAt ri).2.1.length = (R.refAt ri).2.2.1.length := by
      rw [hrat]; exact (refOK_spec hs hg hO hZ _ (href' _ (List.getElem_mem hri2))).2.1
    have hrt_ri : R.rtests.getD ri [] = (R.refAt ri).2.2.2.map fun κ =>
        (R.packTest (R.keyBase (R.refAt ri).1 κ), (R.refAt ri).2.2.1.map fun gv => R.packCond (gv, κ.getD 1 0)) := by
      rw [hrt', refTestsOf, getD_map_lt _ _ ri hri [] (0, [], [], [])]; rfl
    rw [allRecs, countSigned_flatMap]
    refine sum_chunks_gen front kcounts _ (fun c => ((c.getD ri []).getD k []).getD m 0) (0, 0) [] hlenK
      fun j hj => ?_
    have h4 := (hchk j hj).2.2.2
    have hri' : ri < R.rtests.length := by rw [hrt', refTestsOf, List.length_map]; exact hri
    rw [← h4, getD_map_lt _ _ ri hri' [] [], hrt_ri, keyCountsR_getD hZ _ _ _ k hk m (by omega)]

end RowData

/-! ### Packed data of the generated row files

Large lists of numbers are written as single natural numbers (base `2^32`): Lean elaborates long literal lists of
integers very slowly.  These functions only produce data; every check runs on the decoded values. -/

/-- The first `m` digits (base `2^32`) of `X`. -/
def unpackN (m : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih X => Nat.mod X 4294967296 :: ih (Nat.div X 4294967296)) m

/-- The first `m` entries of `x` from `X = ∑_a (x_a + 2^31) 2^(32 a)`. -/
def unpackL (m X : ℕ) : List ℤ := (unpackN m X).map fun t => Int.subNatNat t 2147483648

/-- A stored big number `X * 2^64 + s` with a salt `s < 2^64` read back as `X`.  The kernel hashes number literals by
their lowest 64 bits; the packed vectors of short vectors agree there in large groups (their first coordinates are
small), which makes the kernel's caches degenerate.  With distinct salts every stored literal, and every expression
built from `unsalt` of it, has its own hash. -/
def unsalt (X : ℕ) : ℕ := Nat.div X 18446744073709551616

/-- A refined level from its packed form: the candidates are salted, a key of level `i` has `i + 2` entries. -/
def unpackRef (r : ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List (List ℤ) :=
  (r.1, r.2.1.map unsalt, r.2.2.map (unpackL (r.1 + 2)))

/-- The packed key tests of the refined levels from their stored form: the packed vectors of the candidate
conditions are salted. -/
def unpackRT (rt : List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) :
    List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ)) :=
  rt.map fun e => (e.1, e.2.map fun c => (unsalt c.1, c.2.1, c.2.2))

end KovalSRG69.Catalogue
