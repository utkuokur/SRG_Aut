import KovalSRG69.Catalogue.Final
import KovalSRG69.Catalogue.Invariants

/-!
# Isometry invariants of a row

An invariant level `(q, candidates, keys)` of a row lists all vectors of norm `q`, packed as the candidates of a
refined level.  They are exactly the vectors of norm `q`: they have norm `q`, are distinct, and are as many as the
records of norm `q`, counted in the chunks (`ncard_level`).  A key `[j, t]` counts the candidates `w` of level `j`
with `Bf w x = t` (one packed product per pair, `bfIs_iff`), so the kernel computes the profile of every candidate
(`profP`), and with it `profCount G q K p` of `Invariants.lean` for every profile `p`
(`profCount_level`).  The candidates of a level are checked in blocks (`invs_ok_of_blocks`), the histograms of the
profiles too (`profCount_blocks`).
-/

namespace KovalSRG69.Catalogue

open Finset

namespace RowData

variable (R : RowData)

/-- The invariant level `vi` (packed). -/
def invAt (vi : ℕ) : ℕ × List ℕ × List (List ℤ) := R.invs.getD vi (0, [], [])

/-- The candidates of the invariant level `j`. -/
def invXs (j : ℕ) : List ℕ := (R.invAt j).2.1

/-- An invariant level from its packed form: the candidates are salted (`unsalt`), the keys `[j, t]` have 2
entries. -/
def unpackInv (v : ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List (List ℤ) :=
  (v.1, v.2.1.map unsalt, v.2.2.map (unpackL 2))

/-- The keys of the invariant level `vi` as pairs `(q', t)` (`q'` the norm of level `j`). -/
def invKeys (vi : ℕ) : List (ℤ × ℤ) :=
  (R.invAt vi).2.2.map fun κ => (((R.invAt (κ.getD 0 0).toNat).1 : ℕ), κ.getD 1 0)

/-- `Bf w x = t` for the packed `Xw` (of `w`) and the candidate `X` (of `x`): one packed product. -/
def bfIs (X : ℕ) (t : ℤ) (Xw : ℕ) : Bool :=
  Nat.beq (Nat.add (R.fieldOf (R.packCondP X t).1 Xw) (R.packCondP X t).2.2)
    (Nat.add (Nat.mul R.OFF2 (R.fieldOf R.ONESv Xw)) (R.packCondP X t).2.1)

/-- The profile of the candidate `X` for the keys `[j, t]`: the numbers of candidates `w` of level `j` with
`Bf w x = t`. -/
def profP (keys : List (List ℤ)) (X : ℕ) : List ℕ :=
  keys.map fun κ => (R.invXs (κ.getD 0 0).toNat).countP (R.bfIs X (κ.getD 1 0))

/-- The checks of an invariant level: `1 ≤ q ≤ c`, keys `[j, t]` with `j` a level, the candidates distinct and of
norm `q`. -/
def invOK (v : ℕ × List ℕ × List (List ℤ)) : Bool :=
  decide (1 ≤ v.1 ∧ v.1 ≤ R.c) &&
    v.2.2.all (fun κ => decide (κ.length = 2 ∧ 0 ≤ κ.getD 0 0 ∧ (κ.getD 0 0).toNat < R.invs.length)) &&
    distinctN v.2.1 && v.2.1.all (R.candP v.1 0)

/-- The histogram `H` of the block `drop a, take m` of the candidates of the invariant level `vi`. -/
def histOKr (vi a m : ℕ) (H : List (List ℕ × ℕ)) : Bool :=
  decide ((H.map Prod.fst).Nodup) &&
    H.all (fun e => decide ((((R.invXs vi).drop a).take m).countP
      (fun X => decide (R.profP (R.invAt vi).2.2 X = e.1)) = e.2)) &&
    decide ((H.map Prod.snd).sum = (((R.invXs vi).drop a).take m).length)

/-- The checks of an invariant level without the checks of its candidates (`invOK_eq`). -/
def invHead (v : ℕ × List ℕ × List (List ℤ)) : Bool :=
  decide (1 ≤ v.1 ∧ v.1 ≤ R.c) &&
    v.2.2.all (fun κ => decide (κ.length = 2 ∧ 0 ≤ κ.getD 0 0 ∧ (κ.getD 0 0).toNat < R.invs.length)) &&
    distinctN v.2.1

/-- The checks of the candidates of the block `drop a, take m` of the invariant level `vi`. -/
def candsOKr (vi a m : ℕ) : Bool := (((R.invXs vi).drop a).take m).all (R.candP (R.invAt vi).1 0)

/-- The number of records with signs of norm `q`. -/
def normCount (q : ℕ) (recs : List (ℕ × ℕ)) : ℕ := Nat.mul 2 (recs.countP fun r => Nat.beq r.2 q)

/-- The norm counts of the invariant levels on the records of the chunk which starts at `st`. -/
noncomputable def chunkInv (st : ℕ × ℕ) (ncs : List ℕ) : Bool :=
  decide ((R.invs.map fun v => normCount v.1
    (go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [])) = ncs)

/-- All the facts which the invariant checks of a row give. -/
structure InvOK (front : List (ℕ × ℕ)) (ncounts : List (List ℕ)) : Prop where
  hinv : ∀ v ∈ R.invs, R.invOK v = true
  norm : ∀ vi < R.invs.length, normCount (R.invAt vi).1 (R.allRecs front) = (ncounts.map fun c => nget c vi).sum
  ncnt : ∀ vi < R.invs.length, (ncounts.map fun c => nget c vi).sum = (R.invXs vi).length

variable {R}

theorem invAt_mem {vi : ℕ} (hvi : vi < R.invs.length) : R.invAt vi ∈ R.invs := by
  rw [invAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi

theorem normCount_append (q : ℕ) (a b : List (ℕ × ℕ)) : normCount q (a ++ b) = normCount q a + normCount q b := by
  simp only [normCount, Nat.mul_eq, List.countP_append]; ring

theorem normCount_flatMap (q : ℕ) (front : List (ℕ × ℕ)) (f : ℕ × ℕ → List (ℕ × ℕ)) :
    normCount q (front.flatMap f) = (front.map fun st => normCount q (f st)).sum := by
  induction front with
  | nil => rfl
  | cons st rest ih => rw [List.flatMap_cons, normCount_append, ih, List.map_cons, List.sum_cons]

theorem chunkInv_spec (hT : R.tablesB = true) (hk : R.k0 ≤ R.n) (st : ℕ × ℕ) (ncs : List ℕ)
    (h : R.chunkInv st ncs = true) :
    (R.invs.map fun v => normCount v.1 (R.toSetup.chunk R.fuel R.k0 st)) = ncs := by
  obtain ⟨hlv, -, -, -⟩ := tablesB_spec hT
  have hch : go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [] =
      R.toSetup.chunk R.fuel R.k0 st := by rw [levels_take hlv hk]; rfl
  unfold chunkInv at h
  rw [hch] at h
  exact of_decide_eq_true h

theorem Q_decode (hs : R.StaticOK) (he : R.EnumOK) {front : List (ℕ × ℕ)}
    (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) {p : (ℕ × ℕ) × Bool} (hp : p ∈ signed (R.allRecs front)) :
    Q R.G (R.decode p) = p.1.2 := by
  obtain ⟨x, hin, -, h1, h2⟩ := rec_genuine hs he hfr p.1 (mem_signed.1 hp)
  obtain ⟨r, s⟩ := p
  cases s
  · rw [decode_false he x hin r h1, Q_neg]; exact h2.symm
  · rw [decode_true he x hin r h1]; exact h2.symm

/-- The short vectors of norm `q` are counted by the records of norm `q`. -/
theorem ncard_norm (hs : R.StaticOK) (he : R.EnumOK) (hZ : R.ZERO = R.toSetup.zeroPack) {front : List (ℕ × ℕ)}
    (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) (ho : R.AllOrder front) (q : ℕ) :
    {w | w ∈ R.short ∧ Q R.G w = q}.ncard = normCount q (R.allRecs front) := by
  classical
  rw [ncard_short_filter hs he hZ hfr ho (fun w => Q R.G w = q)]
  have : ((signed (R.allRecs front)).filter fun p => decide (Q R.G (R.decode p) = q)) =
      (signed (R.allRecs front)).filter fun p => Nat.beq p.1.2 q := List.filter_congr fun p hp => by
    rw [Q_decode hs he hfr hp]
    cases h : Nat.beq p.1.2 q
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]
  rw [this, length_filter_signed, normCount, List.countP_eq_length_filter]
  simp only [Nat.mul_eq]
  ring

/-- The short vectors are finite in number. -/
theorem short_finite (hs : R.StaticOK) (he : R.EnumOK) : R.short.Finite := by
  classical
  refine (List.finite_toSet ((signed (R.allRecs (R.toSetup.front R.fuel R.k0 R.E0))).map R.decode)).subset ?_
  intro w ⟨hw0, hwc⟩
  obtain ⟨r, hr, s, x, hin, hpack, hvec, -⟩ := cover hs he w hw0 hwc
  have hdec : R.decode (r, s) = w := by
    rw [← hvec]; funext a
    simp only [decode, hpack, vecOf]
    exact Setup.unpack_packFrom (S := R.toSetup) he.digits x hin a a.2
  exact List.mem_map.2 ⟨(r, s), mem_signed.2 hr, hdec⟩

/-- The invariant facts of a row from its checks. -/
theorem invOK_of_checks {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (hrow : R.RowOK front lcounts kcounts) (hT : R.tablesB = true) (ncounts : List (List ℕ))
    (hinv : R.invs.all R.invOK = true) (hlenN : ncounts.length = front.length)
    (hch : ∀ j < front.length, R.chunkInv (front.getD j (0, 0)) (ncounts.getD j []) = true)
    (hncnt : ∀ vi < R.invs.length, (ncounts.map fun c => nget c vi).sum = (R.invXs vi).length) :
    R.InvOK front ncounts := by
  refine ⟨fun v hv => List.all_eq_true.1 hinv v hv, fun vi hvi => ?_, hncnt⟩
  rw [allRecs, normCount_flatMap]
  refine sum_chunks front ncounts _ vi (0, 0) hlenN fun j hj => ?_
  rw [← chunkInv_spec hT hrow.he.k0 _ _ (hch j hj), nget, getD_map_lt _ _ vi hvi 0 (0, [], [])]
  rfl

/-- The vector of a packed vector. -/
def dec (R : RowData) (X : ℕ) : Fin R.n → ℤ := R.vecOf (R.toSetup.unpack X)

/-- The candidates of an invariant level are exactly the vectors of its norm: a property of the vectors of norm `q`
is counted on the candidates. -/
theorem ncard_level {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (hrow : R.RowOK front lcounts kcounts) {ncounts : List (List ℕ)} (hinv : R.InvOK front ncounts) (j : ℕ)
    (hj : j < R.invs.length) (P : (Fin R.n → ℤ) → Prop) [DecidablePred P] :
    {x | Q R.G x = (R.invAt j).1 ∧ P x}.ncard = ((R.invXs j).filter fun X => decide (P (R.dec X))).length := by
  classical
  have hok := hinv.hinv _ (invAt_mem hj)
  simp only [invOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hq1, hqc⟩, -⟩, hdist⟩, hcand⟩ := hok
  set q := (R.invAt j).1
  set Xs := R.invXs j
  have hspec := fun X (hX : X ∈ Xs) =>
    candP_spec hrow.hs hrow.hg hrow.hO hrow.hZ q 0 X (Nat.zero_le _) (hcand X hX)
  have hnd : Xs.Nodup := distinctN_nodup hdist
  have hinj : Set.InjOn R.dec ↑Xs.toFinset := by
    intro X hX Y hY he
    simp only [Finset.mem_coe, List.mem_toFinset] at hX hY
    rw [← (hspec X hX).2.1, ← (hspec Y hY).2.1]
    unfold Setup.packFrom
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have := congrFun he ⟨a, ha.2⟩
    simp only [dec, vecOf] at this
    rw [this]
  have hshort : {x : Fin R.n → ℤ | Q R.G x = q} = {w | w ∈ R.short ∧ Q R.G w = q} := by
    ext w
    simp only [Set.mem_ofPred_eq, short]
    constructor
    · intro hw
      refine ⟨⟨fun h0 => ?_, by rw [hw]; exact_mod_cast hqc⟩, hw⟩
      have hQ0 : Q R.G w = 0 := by rw [h0]; simp [Q]
      omega
    · exact fun h => h.2
  have hcard : {x : Fin R.n → ℤ | Q R.G x = q}.ncard = Xs.length := by
    rw [hshort, ncard_norm hrow.hs hrow.he hrow.hZ hrow.hfront hrow.ho, hinv.norm j hj, hinv.ncnt j hj]
  have hfin : {x : Fin R.n → ℤ | Q R.G x = q}.Finite := by
    rw [hshort]; exact (short_finite hrow.hs hrow.he).subset fun w hw => hw.1
  have hcov : R.dec '' ↑Xs.toFinset = {x : Fin R.n → ℤ | Q R.G x = q} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfin
    · rintro _ ⟨X, hX, rfl⟩
      simp only [Finset.mem_coe, List.mem_toFinset] at hX
      exact (hspec X hX).2.2.2.2.2.1
    · rw [hcard, hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  have hset : {x | Q R.G x = q ∧ P x} = R.dec '' ↑(Xs.filter fun X => decide (P (R.dec X))).toFinset := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hxq, hxP⟩
      have : x ∈ R.dec '' ↑Xs.toFinset := by rw [hcov]; exact hxq
      obtain ⟨X, hX, rfl⟩ := this
      simp only [Finset.mem_coe, List.mem_toFinset] at hX
      exact ⟨X, ⟨hX, hxP⟩, rfl⟩
    · rintro ⟨X, ⟨hX, hP⟩, rfl⟩
      exact ⟨(hspec X hX).2.2.2.2.2.1, hP⟩
  rw [hset, (hinj.mono (by
      intro X hX
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hX ⊢
      exact hX.1)).ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnd.filter _)]

/-- `bfIs` is the inner product condition. -/
theorem bfIs_iff (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES) {X Xw : ℕ}
    (hv : R.validX X = true) (hok : R.gOK X = true) (hw : R.validX Xw = true) (t : ℤ) :
    R.bfIs X t Xw = true ↔ Bf R.G (R.dec Xw) (R.dec X) = t := by
  obtain ⟨hG, hB, -⟩ := candG_spec hs hg hO hv hok
  obtain ⟨hin, hpk⟩ := validX_spec hw
  have hc := condFast_iff hs (R.toSetup.unpack Xw) hin (R.candG X, t) hB
  rw [hpk, ← packCondP_eq hs hg hO hv hok] at hc
  unfold bfIs
  rw [Nat.beq_eq, hO]
  have hfo : ∀ M, R.fieldOf M Xw = Nat.mod (Nat.div (Nat.mul Xw M) (2 ^ (R.F * (R.n - 1)))) (2 ^ R.F) :=
    fun M => rfl
  rw [hfo, hc]
  unfold condVal Bf
  simp only [dotProduct]
  rw [← Fin.sum_univ_eq_sum_range (fun a => R.toSetup.unpack Xw a * (R.candG X).getD a 0)]
  constructor <;> intro h <;> rw [← h] <;> exact Finset.sum_congr rfl fun a _ => by rw [hG a]; rfl

/-- The profile of a candidate, computed from the lists of the levels. -/
theorem profile_eq {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (hrow : R.RowOK front lcounts kcounts) {ncounts : List (List ℕ)} (hinv : R.InvOK front ncounts) (vi : ℕ)
    (hvi : vi < R.invs.length) {X : ℕ} (hv : R.validX X = true) (hok : R.gOK X = true) :
    profile R.G (R.invKeys vi) (R.dec X) = R.profP (R.invAt vi).2.2 X := by
  classical
  have hok' := hinv.hinv _ (invAt_mem hvi)
  simp only [invOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok'
  have hkeys := hok'.1.1.2
  unfold profile invKeys profP
  rw [List.map_map]
  refine List.map_congr_left fun κ hκ => ?_
  obtain ⟨-, -, hj⟩ := hkeys κ hκ
  set j := (κ.getD 0 0).toNat
  simp only [Function.comp]
  unfold keyCount
  have hl := ncard_level hrow hinv j hj (fun w => Bf R.G w (R.dec X) = κ.getD 1 0)
  rw [hl, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun Xw hXw => ?_
  have hokj := hinv.hinv _ (invAt_mem hj)
  simp only [invOK, Bool.and_eq_true, List.all_eq_true] at hokj
  obtain ⟨hvw, -⟩ := candP_valid (hokj.2 Xw hXw)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, bfIs_iff hrow.hs hrow.hg hrow.hO hv hok hvw]

/-- **The invariant of a row**: the number of vectors of norm `q` with profile `p` for the keys of the invariant
level `vi` is counted on its candidates. -/
theorem profCount_level {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (hrow : R.RowOK front lcounts kcounts) {ncounts : List (List ℕ)} (hinv : R.InvOK front ncounts) (vi : ℕ)
    (hvi : vi < R.invs.length) (p : List ℕ) :
    profCount R.G ((R.invAt vi).1 : ℤ) (R.invKeys vi) p =
      (R.invXs vi).countP fun X => decide (R.profP (R.invAt vi).2.2 X = p) := by
  classical
  unfold profCount
  rw [ncard_level hrow hinv vi hvi (fun x => profile R.G (R.invKeys vi) x = p), List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun X hX => ?_
  have hok := hinv.hinv _ (invAt_mem hvi)
  simp only [invOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hv, hgk⟩ := candP_valid (hok.2 X hX)
  rw [profile_eq hrow hinv vi hvi hv hgk]

theorem countP_split (Xs : List ℕ) (g : ℕ → List ℕ) (p : List ℕ) (P : List (List ℕ)) (hp : p ∉ P) :
    (Xs.countP fun X => decide (g X = p)) + (Xs.countP fun X => decide (g X ∈ P)) =
      Xs.countP fun X => decide (g X ∈ p :: P) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    have e3 : decide (g X ∈ p :: P) = (decide (g X = p) || decide (g X ∈ P)) := by
      by_cases h : g X = p <;> simp [h]
    rw [List.countP_cons, List.countP_cons, List.countP_cons, e3]
    cases d1 : decide (g X = p) <;> cases d2 : decide (g X ∈ P)
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false]; omega
    · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true]; omega
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false, ite_true]; omega
    · exfalso; exact hp ((of_decide_eq_true d1) ▸ of_decide_eq_true d2)

theorem sum_countP (Xs : List ℕ) (g : ℕ → List ℕ) (P : List (List ℕ)) (hP : P.Nodup) :
    (P.map fun p => Xs.countP fun X => decide (g X = p)).sum = Xs.countP fun X => decide (g X ∈ P) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.nodup_cons] at hP
    rw [List.map_cons, List.sum_cons, ih hP.2, countP_split Xs g p P hP.1]

theorem lookup_of_mem {H : List (List ℕ × ℕ)} (hnd : (H.map Prod.fst).Nodup) {e : List ℕ × ℕ} (he : e ∈ H) :
    H.lookup e.1 = some e.2 := by
  induction H with
  | nil => simp at he
  | cons e' H ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 he with rfl | he'
    · simp [List.lookup]
    · have hne : e.1 ≠ e'.1 := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨e, he', rfl⟩)
      have hb : (e.1 == e'.1) = false := beq_false_of_ne hne
      simp only [List.lookup, hb]; exact ih hnd.2 he'

theorem lookup_of_not_mem {H : List (List ℕ × ℕ)} {p : List ℕ} (hp : p ∉ H.map Prod.fst) : H.lookup p = none := by
  induction H with
  | nil => rfl
  | cons e H ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hp
    have hb : (p == e.1) = false := beq_false_of_ne hp.1
    simp only [List.lookup, hb]; exact ih hp.2

/-- The count of a profile on a list from its histogram. -/
theorem countP_hist (Xs : List ℕ) (g : ℕ → List ℕ) (H : List (List ℕ × ℕ)) (hnd : (H.map Prod.fst).Nodup)
    (hcnt : ∀ e ∈ H, (Xs.countP fun X => decide (g X = e.1)) = e.2) (hsum : (H.map Prod.snd).sum = Xs.length)
    (p : List ℕ) : (Xs.countP fun X => decide (g X = p)) = (H.lookup p).getD 0 := by
  have hall : ((H.map Prod.fst).map fun p => Xs.countP fun X => decide (g X = p)).sum = Xs.length := by
    rw [← hsum, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => hcnt e he
  by_cases hp : p ∈ H.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    rw [lookup_of_mem hnd he, Option.getD_some]
    exact hcnt e he
  · rw [lookup_of_not_mem hp, Option.getD_none]
    have h1 := countP_split Xs g p (H.map Prod.fst) hp
    rw [← sum_countP Xs g _ hnd, hall] at h1
    have h2 := List.countP_le_length (p := fun X => decide (g X ∈ p :: H.map Prod.fst)) (l := Xs)
    omega

/-- A count over a list is the sum of the counts over its blocks of size `M`. -/
theorem countP_blocks (f : ℕ → Bool) (M : ℕ) : ∀ (K : ℕ) (l : List ℕ), l.length ≤ K * M →
    l.countP f = ((List.range K).map fun k => ((l.drop (k * M)).take M).countP f).sum
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | K + 1, l, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have ih := countP_blocks f M K (l.drop M) (by rw [List.length_drop]; rw [Nat.succ_mul] at h; omega)
    have hl : l = l.take M ++ l.drop M := (List.take_append_drop M l).symm
    conv_lhs => rw [hl]
    rw [List.countP_append, ih]
    congr 1
    · simp
    · congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, List.drop_drop]
      congr 2
      rw [Nat.succ_mul, Nat.add_comm]

theorem map_range_getD {α β : Type*} (l : List α) (d : α) (g : α → β) :
    (List.range l.length).map (fun k => g (l.getD k d)) = l.map g := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < l.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- **The invariant of a row from block histograms**: the number of vectors of norm `q` with profile `p` is the sum
of the counts of `p` in the histograms of the blocks of size `M` of the candidates. -/
theorem profCount_blocks {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
    (hrow : R.RowOK front lcounts kcounts) {ncounts : List (List ℕ)} (hinv : R.InvOK front ncounts) (vi : ℕ)
    (hvi : vi < R.invs.length) (M : ℕ) (Hs : List (List (List ℕ × ℕ)))
    (hlen : (R.invXs vi).length ≤ Hs.length * M)
    (hH : ∀ k < Hs.length, R.histOKr vi (k * M) M (Hs.getD k []) = true) (p : List ℕ) :
    profCount R.G ((R.invAt vi).1 : ℤ) (R.invKeys vi) p = (Hs.map fun H => (H.lookup p).getD 0).sum := by
  rw [profCount_level hrow hinv vi hvi p, countP_blocks _ M Hs.length _ hlen,
    ← map_range_getD Hs [] (fun H => (H.lookup p).getD 0)]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have := hH k (List.mem_range.1 hk)
  simp only [histOKr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact countP_hist _ _ _ this.1.1 this.1.2 this.2 p

theorem invOK_eq (v : ℕ × List ℕ × List (List ℤ)) :
    R.invOK v = (R.invHead v && v.2.1.all (R.candP v.1 0)) := rfl

/-- **The checks of the invariant levels in blocks**: the checks without the candidates, and for each level the
checks of its candidates in blocks of size `M`. -/
theorem invs_ok_of_blocks (hh : R.invs.all R.invHead = true)
    (hb : ∀ vi < R.invs.length, ∃ M K, (R.invXs vi).length ≤ K * M ∧ ∀ k < K, R.candsOKr vi (k * M) M = true) :
    R.invs.all R.invOK = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨vi, hvi, rfl⟩ := List.getElem_of_mem hv
  have hat : R.invAt vi = R.invs[vi] := by
    rw [invAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]
  obtain ⟨M, K, hlen, hk⟩ := hb vi hvi
  rw [invOK_eq, Bool.and_eq_true]
  refine ⟨List.all_eq_true.1 hh _ (List.getElem_mem hvi), ?_⟩
  rw [← hat]
  exact all_blocks _ M K _ hlen fun k hk' => hk k hk'

end RowData

end KovalSRG69.Catalogue
