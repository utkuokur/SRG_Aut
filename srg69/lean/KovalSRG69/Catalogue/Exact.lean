import KovalSRG69.Catalogue.Tests

/-!
# Exact counts over the short vectors

If the records of the chunks are strictly increasing (within each chunk, and the chunks lie in disjoint intervals
`[st, st + 2^(F k0))` of the front states, which are increasing multiples of `2^(F k0)`), above the packed zero vector,
and have norms at most `c`, then the records with both signs correspond one to one to the short vectors
`{w ≠ 0 | Q w ≤ c}` (`ncard_short_filter`): any property of short vectors is counted exactly by counting records.
-/

namespace KovalSRG69.Catalogue

open Finset

namespace RowData

variable {R : RowData}

/-- The short nonzero vectors. -/
def short (R : RowData) : Set (Fin R.n → ℤ) := {w | w ≠ 0 ∧ Q R.G w ≤ R.c}

/-- The order facts of one chunk. -/
def OrderOK (R : RowData) (st : ℕ × ℕ) (recs : List (ℕ × ℕ)) : Prop :=
  (recs.map Prod.fst).Pairwise (· < ·) ∧
    ∀ r ∈ recs, R.ZERO < r.1 ∧ st.1 ≤ r.1 ∧ r.1 < st.1 + 2 ^ (R.F * R.k0) ∧ r.2 ≤ R.c

/-- The order facts of the front. -/
def FrontOrder (R : RowData) (front : List (ℕ × ℕ)) : Prop :=
  (front.map Prod.fst).Pairwise (· < ·) ∧ ∀ st ∈ front, st.1 % 2 ^ (R.F * R.k0) = 0

theorem allRecs_sorted (front : List (ℕ × ℕ)) (hf : R.FrontOrder front)
    (hc : ∀ st ∈ front, R.OrderOK st (R.toSetup.chunk R.fuel R.k0 st)) :
    ((R.allRecs front).map Prod.fst).Pairwise (· < ·) := by
  unfold allRecs
  rw [List.map_flatMap, List.pairwise_flatMap]
  refine ⟨fun st hst => (hc st hst).1, ?_⟩
  have hp := hf.1
  rw [List.pairwise_map] at hp
  refine hp.imp_of_mem fun {a b} ha hb hab x hx y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
  have h1 := (hc a ha).2 r hr
  have h2 := (hc b hb).2 r' hr'
  have hma := hf.2 a ha
  have hmb := hf.2 b hb
  -- `a.1 < b.1`, both multiples of `2^(F k0)`, so `a.1 + 2^(F k0) ≤ b.1`
  have hpos : 0 < 2 ^ (R.F * R.k0) := Nat.two_pow_pos _
  have : a.1 + 2 ^ (R.F * R.k0) ≤ b.1 := by
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hma
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hmb
    rw [hu, hv] at hab ⊢
    have : u < v := Nat.lt_of_mul_lt_mul_left hab
    calc 2 ^ (R.F * R.k0) * u + 2 ^ (R.F * R.k0) = 2 ^ (R.F * R.k0) * (u + 1) := by ring
      _ ≤ 2 ^ (R.F * R.k0) * v := Nat.mul_le_mul_left _ this
  omega

/-- The order facts of all chunks, with no `bad` records. -/
structure AllOrder (R : RowData) (front : List (ℕ × ℕ)) : Prop where
  frontOK : R.FrontOrder front
  chunksOK : ∀ st ∈ front, R.OrderOK st (R.toSetup.chunk R.fuel R.k0 st)

theorem vecOf_neg (x : ℕ → ℤ) : R.vecOf (fun j => -x j) = -R.vecOf x := by funext a; simp [vecOf]

/-- A record of a chunk is the record of a nonzero vector in range. -/
theorem rec_genuine (hs : R.StaticOK) (he : R.EnumOK) {front : List (ℕ × ℕ)}
    (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) (r : ℕ × ℕ) (hr : r ∈ R.allRecs front) :
    ∃ x : ℕ → ℤ, R.toSetup.InRange 0 x ∧ R.vecOf x ≠ 0 ∧ r.1 = R.toSetup.packFrom 0 x ∧
      (r.2 : ℤ) = Q R.G (R.vecOf x) := by
  obtain ⟨st, hst, hrc⟩ := List.mem_flatMap.1 hr
  rw [← hfr] at hst
  rcases hs.valid.chunks_sound R.fuel R.k0 R.E0 he.k0 he.E0 he.badFront st hst r hrc with h | ⟨x, hin, ⟨j, hj, hxj⟩, h1, h2⟩
  · exact absurd (h ▸ hrc) (he.badChunks st hst)
  · refine ⟨x, hin, fun h0 => hxj (by have := congrFun h0 ⟨j, hj⟩; simpa [vecOf] using this), h1, ?_⟩
    have hT := T_eq' hs (R.vecOf x)
    have hx : ext (R.vecOf x) = fun a => if a < R.n then x a else 0 := by funext a; simp [ext, vecOf]
    have hTe : R.toSetup.T 0 (ext (R.vecOf x)) = R.toSetup.T 0 x :=
      hs.valid.T_congr 0 _ _ fun a ha => by
        have : a < R.n := (Finset.mem_Ico.1 ha).2
        rw [hx]; simp [this]
    have hΛ : (0 : ℤ) < R.Λ := by exact_mod_cast hs.valid.Λpos
    simp only [toSetup_Λ] at h2 hT
    rw [hTe] at hT
    exact mul_right_cancel₀ hΛ.ne' (by rw [mul_comm] at hT; linarith)

theorem decode_true (he : R.EnumOK) (x : ℕ → ℤ) (hin : R.toSetup.InRange 0 x) (r : ℕ × ℕ)
    (h1 : r.1 = R.toSetup.packFrom 0 x) : R.decode (r, true) = R.vecOf x := by
  funext a
  simp only [decode, packOf, ite_true, h1, vecOf]
  exact Setup.unpack_packFrom (S := R.toSetup) he.digits x hin a a.2

theorem decode_false (he : R.EnumOK) (x : ℕ → ℤ) (hin : R.toSetup.InRange 0 x) (r : ℕ × ℕ)
    (h1 : r.1 = R.toSetup.packFrom 0 x) : R.decode (r, false) = -R.vecOf x := by
  obtain ⟨hn, hin'⟩ := Setup.negPack_packFrom (S := R.toSetup) x hin
  funext a
  simp only [decode, packOf, Bool.false_eq_true, ite_false, h1, hn, vecOf, Pi.neg_apply]
  exact Setup.unpack_packFrom (S := R.toSetup) he.digits _ hin' a a.2

theorem packFrom_eq_of_vecOf (x y : ℕ → ℤ) (h : R.vecOf x = R.vecOf y) :
    R.toSetup.packFrom 0 x = R.toSetup.packFrom 0 y :=
  Setup.packFrom_congr 0 x y fun a ha => by
    have := congrFun h ⟨a, (Finset.mem_Ico.1 ha).2⟩; simpa [vecOf] using this

/-- Decoding is one to one on the records with signs. -/
theorem decode_inj (hs : R.StaticOK) (he : R.EnumOK) (hZ : R.ZERO = R.toSetup.zeroPack) {front : List (ℕ × ℕ)}
    (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) (ho : R.AllOrder front)
    (p p' : (ℕ × ℕ) × Bool) (hp : p.1 ∈ R.allRecs front) (hp' : p'.1 ∈ R.allRecs front)
    (h : R.decode p = R.decode p') : p = p' := by
  obtain ⟨r, s⟩ := p
  obtain ⟨r', s'⟩ := p'
  change r ∈ R.allRecs front at hp
  change r' ∈ R.allRecs front at hp'
  obtain ⟨x, hin, -, h1, h2⟩ := rec_genuine hs he hfr r hp
  obtain ⟨x', hin', -, h1', h2'⟩ := rec_genuine hs he hfr r' hp'
  have hZr : R.ZERO < r.1 := by
    obtain ⟨st, hst, hrc⟩ := List.mem_flatMap.1 hp; exact (ho.chunksOK st hst).2 r hrc |>.1
  have hZr' : R.ZERO < r'.1 := by
    obtain ⟨st, hst, hrc⟩ := List.mem_flatMap.1 hp'; exact (ho.chunksOK st hst).2 r' hrc |>.1
  have same : R.vecOf x = R.vecOf x' → (r, s) = (r', s) := by
    intro hv
    have e1 : r.1 = r'.1 := by rw [h1, h1', packFrom_eq_of_vecOf x x' hv]
    have e2 : r.2 = r'.2 := by have := h2.trans (h2'.trans (by rw [hv])).symm; exact_mod_cast this
    exact Prod.ext (Prod.ext e1 e2) rfl
  have opp : ∀ (a b : ℕ × ℕ) (xa xb : ℕ → ℤ), R.ZERO < a.1 → R.ZERO < b.1 → R.toSetup.InRange 0 xb →
      a.1 = R.toSetup.packFrom 0 xa → b.1 = R.toSetup.packFrom 0 xb → R.vecOf xa = -R.vecOf xb → False := by
    intro a b xa xb ha hb hinb ha1 hb1 hv
    have hv' : R.vecOf xa = R.vecOf (fun j => -xb j) := by rw [hv, vecOf_neg]
    have e1 : a.1 = R.toSetup.negPack b.1 := by
      rw [ha1, packFrom_eq_of_vecOf xa _ hv', hb1, (Setup.negPack_packFrom (S := R.toSetup) xb hinb).1]
    unfold Setup.negPack at e1
    rw [← hZ] at e1
    omega
  cases s <;> cases s'
  · simp only [decode_false he x hin r h1, decode_false he x' hin' r' h1', neg_inj] at h
    exact same h
  · simp only [decode_false he x hin r h1, decode_true he x' hin' r' h1'] at h
    exact (opp r' r x' x hZr' hZr hin h1' h1 h.symm).elim
  · simp only [decode_true he x hin r h1, decode_false he x' hin' r' h1'] at h
    exact (opp r r' x x' hZr hZr' hin' h1 h1' h).elim
  · simp only [decode_true he x hin r h1, decode_true he x' hin' r' h1'] at h
    exact same h

theorem signed_nodup (recs : List (ℕ × ℕ)) (h : recs.Nodup) : (signed recs).Nodup := by
  unfold signed
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => by simp, ?_⟩
  refine List.Pairwise.imp (fun {a b} hab => ?_) h
  simp [Ne.symm hab]

theorem mem_signed {recs : List (ℕ × ℕ)} {p : (ℕ × ℕ) × Bool} : p ∈ signed recs ↔ p.1 ∈ recs := by
  obtain ⟨r, s⟩ := p
  simp only [signed, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ <;> exact hr'
  · intro hr; exact ⟨r, hr, by cases s <;> simp⟩

/-- Exact counting: a property of short vectors is counted by the records with signs. -/
theorem ncard_short_filter (hs : R.StaticOK) (he : R.EnumOK) (hZ : R.ZERO = R.toSetup.zeroPack)
    {front : List (ℕ × ℕ)} (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) (ho : R.AllOrder front)
    (P : (Fin R.n → ℤ) → Prop) [DecidablePred P] :
    {w | w ∈ R.short ∧ P w}.ncard =
      ((signed (R.allRecs front)).filter fun p => decide (P (R.decode p))).length := by
  classical
  have hsorted := allRecs_sorted front ho.frontOK ho.chunksOK
  have hnodR : (R.allRecs front).Nodup := List.Nodup.of_map Prod.fst (hsorted.imp ne_of_lt)
  set L := (signed (R.allRecs front)).filter fun p => decide (P (R.decode p)) with hL
  have hnodL : L.Nodup := (signed_nodup _ hnodR).filter _
  have himage : {w | w ∈ R.short ∧ P w} = R.decode '' ↑L.toFinset := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset, hL, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw0, hwc⟩, hP⟩
      obtain ⟨r, hr, s, x, hin, hpack, hvec, -⟩ := cover hs he w hw0 hwc
      rw [hfr] at hr
      have hdec : R.decode (r, s) = w := by
        rw [← hvec]; funext a
        simp only [decode, hpack, vecOf]
        exact Setup.unpack_packFrom (S := R.toSetup) he.digits x hin a a.2
      exact ⟨(r, s), ⟨mem_signed.2 hr, by rw [hdec]; exact hP⟩, hdec⟩
    · rintro ⟨p, ⟨hp, hP⟩, rfl⟩
      refine ⟨?_, hP⟩
      have hp1 := mem_signed.1 hp
      obtain ⟨x, hin, hx0, h1, h2⟩ := rec_genuine hs he hfr p.1 hp1
      have hc : p.1.2 ≤ R.c := by
        obtain ⟨st, hst, hrc⟩ := List.mem_flatMap.1 hp1; exact ((ho.chunksOK st hst).2 _ hrc).2.2.2
      obtain ⟨r, s⟩ := p
      cases s
      · rw [decode_false he x hin r h1]
        refine ⟨neg_ne_zero.2 hx0, ?_⟩
        rw [Q_neg, ← h2]; exact_mod_cast hc
      · rw [decode_true he x hin r h1]
        exact ⟨hx0, by rw [← h2]; exact_mod_cast hc⟩
  have hinj : Set.InjOn R.decode ↑L.toFinset := by
    intro p hp p' hp' h
    simp only [Finset.mem_coe, List.mem_toFinset, hL, List.mem_filter] at hp hp'
    exact decode_inj hs he hZ hfr ho p p' (mem_signed.1 hp.1) (mem_signed.1 hp'.1) h
  rw [himage, hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodL]

end RowData

end KovalSRG69.Catalogue
