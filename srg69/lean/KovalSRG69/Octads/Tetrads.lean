import KovalSRG69.Octads.Through
import KovalSRG69.Octads.Data.All

/-!
# Levels 1 and 2: the bisections and the tetrads of `B₀` which the members meet

For a design with the member `B₀ = S k₀` and `x k = S k ∩ B₀` (as a mask): the tetrads which members meet (`tUsed`)
and the bisections which members meet (`dUsed`) give the assignments `tassign S`, `dassign S` of the variables of
`compO r` and `compS` (`kassign`, `literalSum_keyTerms`).  The members meeting `B₀` in four points are the
neighbours of `B₀`, and their tetrads lie in `tetsB0` (`mem_tetsB0_iff`: the 70 entries are all tetrads of `B₀`).
Each bisection is met by at most one member (`nbr_bisection`), so a count of tetrads or bisections met is a count
of members (`card_used`).  Hence the constraints: twenty met (`card_nbrs`), four bisections in each parallel class
of hyperplanes (`nbr_disjoint`, with the four octads through a tetrad, `mem_through`), and N3 (`nbr_N3`).
-/

namespace KovalSRG69.Octads

open Finset GraphCert.PB KovalSRG69.Octads.Data
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-! ### Formulas over keys -/

/-- The assignment over a list of keys: `y_{i+1}` is true when `keys[i]` is used. -/
def kassign (keys : List ℕ) (used : ℕ → Bool) (n : ℕ) : Bool := decide (0 < n) && used (keys.getD (n - 1) 0)

theorem literalSum_map' (a : ℕ → Bool) (L : List ℕ) (f : ℕ → ℤ) :
    literalSum a (L.map fun i => (⟨((i + 1 : ℕ) : ℤ), f i⟩ : SignedTerm)) =
      (L.map fun i => if a (i + 1) then f i else 0).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons, literalSum, List.sum_cons, ih, litSat]
    have h1 : ¬ (((i + 1 : ℕ) : ℤ) < 0) := by omega
    have h2 : (((i + 1 : ℕ) : ℤ)).natAbs = i + 1 := by omega
    simp only [h1, h2, ite_false]

theorem literalSum_keyTerms {keys : List ℕ} (hnd : keys.Nodup) (used : ℕ → Bool) (q : ℕ → ℤ) :
    literalSum (kassign keys used) (keyTerms keys q) = ∑ a ∈ keys.toFinset, if used a then q a else 0 := by
  rw [keyTerms, literalSum_map', sum_map_filter_of_zero _ _ _ fun i h => by
    have h0 : q (keys.getD i 0) = 0 := by simpa using h
    simp only [h0, ite_self], List.sum_toFinset _ hnd]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < keys.length := by simpa using h1
  simp [kassign, List.getElem?_eq_getElem hi]

theorem pbSat_kEq {keys : List ℕ} (hnd : keys.Nodup) (used : ℕ → Bool) (q : ℕ → ℤ) (b : ℤ) :
    pbSat (kassign keys used) (kEq keys q b) ↔ ∑ a ∈ keys.toFinset, (if used a then q a else 0) = b := by
  simp [pbSat, kEq, literalSum_keyTerms hnd]

theorem pbSat_kGe {keys : List ℕ} (hnd : keys.Nodup) (used : ℕ → Bool) (q : ℕ → ℤ) (b : ℤ) :
    pbSat (kassign keys used) (kGe keys q b) ↔ b ≤ ∑ a ∈ keys.toFinset, (if used a then q a else 0) := by
  simp [pbSat, kGe, literalSum_keyTerms hnd]

/-- A sum of indicators over the keys used is a count. -/
theorem sum_ite_ind (A : Finset ℕ) (u p : ℕ → Bool) :
    ∑ a ∈ A, (if u a then ind (p a) else 0) = ((A.filter fun a => u a = true ∧ p a = true).card : ℤ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold ind
  cases u a <;> cases p a <;> simp

/-! ### Counting -/

variable {V : Type*} [Fintype V]

/-- **Counting through fibres of size at most one**: the keys of `A` which `f` hits are as many as the `k` with
`f k ∈ A`. -/
theorem card_used {f : V → ℕ} {A : Finset ℕ} (hfib : ∀ a ∈ A, (univ.filter fun k => f k = a).card ≤ 1) :
    (A.filter fun a => ∃ k, f k = a).card = (univ.filter fun k => f k ∈ A).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter fun k => f k ∈ A) (f := f) (t := A)
    (fun k hk => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2), Finset.card_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hset : ((univ.filter fun k => f k ∈ A).filter fun k => f k = a) = univ.filter fun k => f k = a := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
  rw [hset]
  have h1 := hfib a ha
  split_ifs with hex
  · obtain ⟨k, hk⟩ := hex
    have : 0 < (univ.filter fun k => f k = a).card := Finset.card_pos.2 ⟨k, by simp [hk]⟩
    omega
  · push Not at hex
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ => hex k

/-! ### The tetrads of `B₀` -/

theorem b0_lt : b0 < 2 ^ 24 := by decide

theorem tetsB0_spec {a : ℕ} (ha : a ∈ tetsB0) : (ofMask a).card = 4 ∧ ofMask a ⊆ ofMask b0 ∧ a < 2 ^ 24 := by
  have h := List.all_eq_true.1 tets_ok a ha
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨by rw [card_ofMask, h.1], ?_, ?_⟩
  · rw [← h.2, ofMask_land]; exact Finset.inter_subset_right
  · rw [← h.2]; exact Nat.and_lt_two_pow _ b0_lt

theorem tetsB0_nodup : tetsB0.Nodup := tets_struct.1.1

theorem xor_mem_tetsB0 {a : ℕ} (ha : a ∈ tetsB0) : b0 ^^^ a ∈ tetsB0 := by
  have h := List.all_eq_true.1 tets_struct.2 a ha
  simp only [Bool.and_eq_true] at h
  exact List.contains_iff_mem.1 h.1

theorem dirOf_mem_dirs {a : ℕ} (ha : a ∈ tetsB0) : dirOf a ∈ dirs := by
  have h := List.all_eq_true.1 tets_struct.2 a ha
  simp only [Bool.and_eq_true] at h
  exact List.contains_iff_mem.1 h.2

theorem dirs_nodup : dirs.Nodup := tetsB0_nodup.filter _

theorem mem_tetsB0_of_dirs {d : ℕ} (hd : d ∈ dirs) : d ∈ tetsB0 := (List.mem_filter.1 hd).1

theorem dirOf_eq {m d : ℕ} (h : dirOf m = d) : m = d ∨ m = b0 ^^^ d := by
  unfold dirOf at h
  split_ifs at h
  · exact Or.inl h
  · right; rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem dirOf_xor (a : ℕ) : dirOf a = a ∨ dirOf a = b0 ^^^ a := by
  unfold dirOf; split_ifs <;> simp

theorem ofMask_xor_b0 {a : ℕ} (hsub : ofMask a ⊆ ofMask b0) : ofMask (b0 ^^^ a) = ofMask b0 \ ofMask a := by
  rw [ofMask_xor]; exact symmDiff_of_ge hsub

/-- **The 70 entries of `tetsB0` are all tetrads of `B₀`.** -/
theorem mem_tetsB0 {a : ℕ} (h4 : (ofMask a).card = 4) (hsub : ofMask a ⊆ ofMask b0) (hlt : a < 2 ^ 24) :
    a ∈ tetsB0 := by
  classical
  have hinj : Set.InjOn ofMask (tetsB0.toFinset : Set ℕ) := fun x hx y hy hxy => by
    rw [← toMask_ofMask (tetsB0_spec (List.mem_toFinset.1 (Finset.mem_coe.1 hx))).2.2, hxy,
      toMask_ofMask (tetsB0_spec (List.mem_toFinset.1 (Finset.mem_coe.1 hy))).2.2]
  have himg : tetsB0.toFinset.image ofMask = (ofMask b0).powersetCard 4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hT
      obtain ⟨h4', hsub', -⟩ := tetsB0_spec (List.mem_toFinset.1 ht)
      exact Finset.mem_powersetCard.2 ⟨hsub', h4'⟩
    · rw [Finset.card_powersetCard, card_ofMask, Finset.card_image_of_injOn hinj,
        List.toFinset_card_of_nodup tetsB0_nodup, tets_struct.1.2]
      decide
  have : ofMask a ∈ tetsB0.toFinset.image ofMask := by rw [himg]; exact Finset.mem_powersetCard.2 ⟨hsub, h4⟩
  obtain ⟨t, ht, hta⟩ := Finset.mem_image.1 this
  rw [← toMask_ofMask hlt, ← hta, toMask_ofMask (tetsB0_spec (List.mem_toFinset.1 ht)).2.2]
  exact List.mem_toFinset.1 ht

theorem length_masks (k n : ℕ) : (masks k n).length = k := by
  unfold masks
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [digits, ih]

/-! ### The octads through a tetrad -/

theorem isOctad_b0 : IsOctad (ofMask b0) := ⟨(inCodeB_iff b0).1 (by decide), by rw [card_ofMask]; decide⟩

/-- **An octad meeting `B₀` in the tetrad `a` is one of four given distinct octads through `a`** (with `B₀` they
are the five octads through `a`, `card_octads_through`). -/
theorem mem_through_of {a : ℕ} (ha : a ∈ tetsB0) {n : ℕ} {P : List ℕ} (hP : masks 4 n = P) (hPnd : P.Nodup)
    (hPoct : ∀ q ∈ P, inCodeB q = true ∧ pop24 q = 8 ∧ q &&& b0 = a) {O : Finset (Fin 24)} (hO : IsOctad O)
    (hOa : O ∩ ofMask b0 = ofMask a) : toMask O ∈ P := by
  classical
  obtain ⟨h4, hA0B, -⟩ := tetsB0_spec ha
  have hPlt : ∀ q ∈ P, q < 2 ^ 24 := by subst hP; exact fun q hq => digits_lt 24 _ 4 q hq
  have hPlen : P.length = 4 := by subst hP; exact length_masks 4 _
  obtain ⟨T, hTmem, hT⟩ : ∃ T : Finset (Finset (Fin 24)), (∀ O, O ∈ T ↔ IsOctad O ∧ ofMask a ⊆ O) ∧
      T.card = 5 :=
    ⟨_, fun O => by simp only [Finset.mem_filter, Finset.mem_univ, true_and], card_octads_through h4⟩
  have hnotin : ofMask b0 ∉ P.toFinset.image ofMask := by
    intro h
    obtain ⟨q, hq, hqb⟩ := Finset.mem_image.1 h
    have hand := (hPoct q (List.mem_toFinset.1 hq)).2.2
    have : ofMask a = ofMask b0 := by rw [← hand, ofMask_land, hqb, Finset.inter_self]
    have h8 := isOctad_b0.2
    rw [← this, h4] at h8
    omega
  have hQcard : (insert (ofMask b0) (P.toFinset.image ofMask)).card = 5 := by
    rw [Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injOn (fun x hx y hy h => by
        rw [← toMask_ofMask (hPlt x (List.mem_toFinset.1 (Finset.mem_coe.1 hx))), h,
          toMask_ofMask (hPlt y (List.mem_toFinset.1 (Finset.mem_coe.1 hy)))]),
      List.toFinset_card_of_nodup hPnd, hPlen]
  have hQT : insert (ofMask b0) (P.toFinset.image ofMask) ⊆ T := by
    intro O' hO'
    rw [Finset.mem_insert, Finset.mem_image] at hO'
    rw [hTmem]
    rcases hO' with rfl | ⟨q, hq, rfl⟩
    · exact ⟨isOctad_b0, hA0B⟩
    · obtain ⟨hc, h8, hand⟩ := hPoct q (List.mem_toFinset.1 hq)
      refine ⟨⟨(inCodeB_iff q).1 hc, by rw [card_ofMask, h8]⟩, ?_⟩
      rw [← hand, ofMask_land]; exact Finset.inter_subset_left
  have hQT' := Finset.eq_of_subset_of_card_le hQT (hT.trans hQcard.symm).le
  have hOT : O ∈ T := (hTmem _).2 ⟨hO, by rw [← hOa]; exact Finset.inter_subset_left⟩
  rw [← hQT', Finset.mem_insert, Finset.mem_image] at hOT
  rcases hOT with h | ⟨q, hq, hqk⟩
  · exfalso
    rw [h, Finset.inter_self] at hOa
    have h8 := isOctad_b0.2
    rw [hOa, h4] at h8
    omega
  · rw [← hqk, toMask_ofMask (hPlt q (List.mem_toFinset.1 hq))]
    exact List.mem_toFinset.1 hq

theorem through_spec {a : ℕ} (ha : a ∈ tetsB0) : (throughOf a).Nodup ∧
    ∀ q ∈ throughOf a, inCodeB q = true ∧ pop24 q = 8 ∧ q &&& b0 = a := by
  have h := List.all_eq_true.1 through_ok a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun q hq => ⟨(h.2 q hq).1.1, (h.2 q hq).1.2, (h.2 q hq).2⟩⟩

theorem wdir_ok {h : ℕ} (hh : h ∈ hyps) : tetsB0.all (fun a => (throughOf a).all fun q =>
    (q &&& h == 0 || q &&& cohyp h == 0) == wDir h (dirOf a)) = true := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hh
  have hj' : j < 15 := hyps_ok.1 ▸ hj
  rw [← List.getD_eq_getElem hyps 0 hj]
  interval_cases j
  exacts [wdir_0_ok, wdir_1_ok, wdir_2_ok, wdir_3_ok, wdir_4_ok, wdir_5_ok, wdir_6_ok, wdir_7_ok, wdir_8_ok,
    wdir_9_ok, wdir_10_ok, wdir_11_ok, wdir_12_ok, wdir_13_ok, wdir_14_ok]

theorem hyp_spec {h : ℕ} (hh : h ∈ hyps) : (IsOctad (ofMask h) ∧ h &&& b0 = 0) ∧
    (IsOctad (ofMask (cohyp h)) ∧ cohyp h &&& b0 = 0) := by
  have hc := List.all_eq_true.1 hyps_ok.2 h hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  exact ⟨⟨⟨(inCodeB_iff h).1 h1, by rw [card_ofMask, h2]⟩, h3⟩,
    ⟨⟨(inCodeB_iff _).1 h4, by rw [card_ofMask, h5]⟩, h6⟩⟩

/-! ### A design with the member `B₀` -/

variable {S : V → Finset (Fin 24)}

omit [Fintype V] in
theorem inter_mask {k₀ : V} (hk₀ : toMask (S k₀) = b0) (k : V) :
    ofMask (toMask (S k) &&& b0) = S k ∩ S k₀ := by
  rw [ofMask_land, ofMask_toMask, ← hk₀, ofMask_toMask]

theorem mask_ne_zero (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) (k : V) :
    toMask (S k) &&& b0 ≠ 0 := by
  intro h
  have h' := inter_mask hk₀ k
  rw [h] at h'
  have hempty : S k ∩ S k₀ = ∅ := by rw [← h']; ext i; simp [mem_ofMask]
  by_cases hk : k = k₀
  · subst hk; rw [Finset.inter_self] at hempty; have := (hS.octad k).2; rw [hempty] at this; simp at this
  · rcases inter_card_of_ne hS hk with h2 | h4 <;> rw [hempty] at * <;> simp at *

omit [Fintype V] in
theorem mem_tetsB0_iff {k₀ : V} (hk₀ : toMask (S k₀) = b0) (k : V) :
    toMask (S k) &&& b0 ∈ tetsB0 ↔ (S k₀ ∩ S k).card = 4 := by
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  constructor
  · intro h
    rw [Finset.inter_comm, ← inter_mask hk₀ k]
    exact (tetsB0_spec h).1
  · intro h
    apply mem_tetsB0
    · rw [inter_mask hk₀ k, Finset.inter_comm]; exact h
    · rw [inter_mask hk₀ k, ← hB]; exact Finset.inter_subset_right
    · exact Nat.and_lt_two_pow _ b0_lt

/-- At most one member meets `B₀` in `a` or `B₀ ∖ a`. -/
theorem fib_bis (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {a : ℕ} (ha : a ∈ tetsB0) :
    (univ.filter fun k => toMask (S k) &&& b0 = a ∨ toMask (S k) &&& b0 = b0 ^^^ a).card ≤ 1 := by
  classical
  obtain ⟨h4, hsub, -⟩ := tetsB0_spec ha
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  refine le_trans (Finset.card_le_card fun k hk => ?_) (nbr_bisection hS k₀ h4 (by rw [hB]; exact hsub))
  rw [Finset.mem_filter] at hk ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← inter_mask hk₀ k, hB]
  rcases hk.2 with h | h
  · left; rw [h]
  · right; rw [h, ofMask_xor_b0 hsub]

theorem fib_tet (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {a : ℕ} (ha : a ∈ tetsB0) :
    (univ.filter fun k => toMask (S k) &&& b0 = a).card ≤ 1 :=
  le_trans (Finset.card_le_card fun k hk => by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, Or.inl hk.2⟩) (fib_bis hS hk₀ ha)

theorem fib_dir (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {d : ℕ} (hd : d ∈ dirs) :
    (univ.filter fun k => dirOf (toMask (S k) &&& b0) = d).card ≤ 1 :=
  le_trans (Finset.card_le_card fun k hk => by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, dirOf_eq hk.2⟩) (fib_bis hS hk₀ (mem_tetsB0_of_dirs hd))

theorem dirOf_mem_dirs_iff {m : ℕ} : dirOf m ∈ dirs ↔ m ∈ tetsB0 := by
  constructor
  · intro h
    have ht := mem_tetsB0_of_dirs h
    rcases dirOf_eq (rfl : dirOf m = dirOf m) with e | e
    · rw [e]; exact ht
    · rw [e]; exact xor_mem_tetsB0 ht
  · exact dirOf_mem_dirs

/-- The member `k` is one of the four octads through its tetrad `x k`. -/
theorem mem_throughOf {k₀ : V} (hS : IsOctadDesign S) (hk₀ : toMask (S k₀) = b0) {k : V}
    (hk : toMask (S k) &&& b0 ∈ tetsB0) : toMask (S k) ∈ throughOf (toMask (S k) &&& b0) := by
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  obtain ⟨hnd, hoct⟩ := through_spec hk
  exact mem_through_of hk rfl hnd hoct (hS.octad k) (by rw [inter_mask hk₀ k, hB])

/-! ### The assignments of levels 1 and 2 -/

/-- Some member meets `B₀` in the tetrad `a`. -/
def tUsed (S : V → Finset (Fin 24)) (a : ℕ) : Bool := decide (∃ k, toMask (S k) &&& b0 = a)

/-- Some member meets `B₀` in a side of the bisection `d`. -/
def dUsed (S : V → Finset (Fin 24)) (d : ℕ) : Bool := decide (∃ k, dirOf (toMask (S k) &&& b0) = d)

/-- The assignment of the variables of `compO r`. -/
def tassign (S : V → Finset (Fin 24)) : ℕ → Bool := kassign tetsB0 (tUsed S)

/-- The assignment of the variables of `compS`. -/
def dassign (S : V → Finset (Fin 24)) : ℕ → Bool := kassign dirs (dUsed S)

/-- Tetrads met with the property `p`, as members. -/
theorem card_tUsed (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) (p : ℕ → Bool) :
    (tetsB0.toFinset.filter fun t => tUsed S t = true ∧ p t = true).card =
      (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ p (toMask (S k) &&& b0) = true).card := by
  have hA : (tetsB0.toFinset.filter fun t => tUsed S t = true ∧ p t = true) =
      (tetsB0.toFinset.filter fun t => p t = true).filter fun t => ∃ k, toMask (S k) &&& b0 = t := by
    ext t; simp only [Finset.mem_filter, List.mem_toFinset, tUsed, decide_eq_true_eq]; tauto
  have hB : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ p (toMask (S k) &&& b0) = true) =
      univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0.toFinset.filter fun t => p t = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  rw [hA, hB]
  exact card_used fun t ht => fib_tet hS hk₀ (List.mem_toFinset.1 (Finset.mem_filter.1 ht).1)

/-- Bisections met with the property `p`, as members. -/
theorem card_dUsed (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) (p : ℕ → Bool) :
    (dirs.toFinset.filter fun d => dUsed S d = true ∧ p d = true).card =
      (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ p (dirOf (toMask (S k) &&& b0)) = true).card := by
  have hA : (dirs.toFinset.filter fun d => dUsed S d = true ∧ p d = true) =
      (dirs.toFinset.filter fun d => p d = true).filter fun d => ∃ k, dirOf (toMask (S k) &&& b0) = d := by
    ext d; simp only [Finset.mem_filter, List.mem_toFinset, dUsed, decide_eq_true_eq]; tauto
  have hB : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ p (dirOf (toMask (S k) &&& b0)) = true) =
      univ.filter fun k => dirOf (toMask (S k) &&& b0) ∈ dirs.toFinset.filter fun d => p d = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, dirOf_mem_dirs_iff]
  rw [hA, hB]
  exact card_used fun d hd => fib_dir hS hk₀ (List.mem_toFinset.1 (Finset.mem_filter.1 hd).1)

/-! ### Sides of bisections -/

theorem mem_sides {b₀ x : ℕ} {L : List ℕ} : x ∈ sides b₀ L ↔ x ∈ L ∨ b₀ ^^^ x ∈ L := by
  simp only [sides, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · right; rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rintro (h | h)
    · exact Or.inl h
    · right; exact ⟨b₀ ^^^ x, h, by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩

theorem sides_xor {b₀ y : ℕ} {L : List ℕ} (h : y ∈ sides b₀ L) : b₀ ^^^ y ∈ sides b₀ L := by
  rw [mem_sides] at h ⊢
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact h.symm

theorem sides_lt {b₀ : ℕ} (hb : b₀ < 2 ^ 24) (k n : ℕ) {x : ℕ} (hx : x ∈ sides b₀ (masks k n)) : x < 2 ^ 24 := by
  rcases mem_sides.1 hx with h | h
  · exact digits_lt 24 n k x h
  · have := digits_lt 24 n k _ h
    have : b₀ ^^^ (b₀ ^^^ x) < 2 ^ 24 := Nat.xor_lt_two_pow hb this
    rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this

theorem land_eq_zero_iff (O : Finset (Fin 24)) (m : ℕ) : toMask O &&& m = 0 ↔ O ∩ ofMask m = ∅ := by
  have hlt : toMask O &&& m < 2 ^ 24 := by rw [Nat.land_comm]; exact Nat.and_lt_two_pow _ (toMask_lt O)
  have e : O ∩ ofMask m = ofMask (toMask O &&& m) := by rw [ofMask_land, ofMask_toMask]
  rw [e, ← toMask_eq_zero_iff, toMask_ofMask hlt]

/-! ### The constraints of level 2 -/

theorem tSumC_sat (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) : pbSat (tassign S) tSumC := by
  rw [tassign, tSumC, pbSat_kEq tetsB0_nodup]
  have e : ∀ t, (if tUsed S t = true then (1 : ℤ) else 0) = if tUsed S t = true then ind true else 0 :=
    fun t => by simp [ind]
  rw [Finset.sum_congr rfl fun t _ => e t, sum_ite_ind tetsB0.toFinset (tUsed S) (fun _ => true),
    card_tUsed hS hk₀]
  have : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ (fun _ => true) (toMask (S k) &&& b0) = true) =
      univ.filter fun k => (S k₀ ∩ S k).card = 4 := by
    ext k; simp [mem_tetsB0_iff hk₀ k]
  rw [this, card_nbrs hS k₀]
  rfl

theorem tBisC_sat (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {a : ℕ} (ha : a ∈ tetsB0) :
    pbSat (tassign S) (tBisC a) := by
  rw [tassign, tBisC, pbSat_kGe tetsB0_nodup]
  have e : ∀ t, (if tUsed S t = true then -ind (t == a || t == b0 ^^^ a) else 0) =
      -(if tUsed S t = true then ind (t == a || t == b0 ^^^ a) else 0) := fun t => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_neg_distrib, sum_ite_ind, card_tUsed hS hk₀]
  have : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧
      (toMask (S k) &&& b0 == a || toMask (S k) &&& b0 == b0 ^^^ a) = true).card ≤ 1 :=
    le_trans (Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, beq_iff_eq] at hk ⊢
      exact hk.2) (fib_bis hS hk₀ ha)
  omega

theorem tN3C_sat (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {x : ℕ} (hx : x ∈ tetsB0) :
    pbSat (tassign S) (tN3C x) := by
  rw [tassign, tN3C, pbSat_kEq tetsB0_nodup]
  have e : ∀ t, (if tUsed S t = true then ind (pop24 (t &&& x) == 3) - 2 * ind (t == b0 ^^^ x) else 0) =
      (if tUsed S t = true then ind (pop24 (t &&& x) == 3) else 0) -
        2 * (if tUsed S t = true then ind (t == b0 ^^^ x) else 0) := fun t => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_ind, sum_ite_ind,
    card_tUsed hS hk₀, card_tUsed hS hk₀]
  obtain ⟨h4, hsub, hlt⟩ := tetsB0_spec hx
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  have h3 : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧
      (pop24 (toMask (S k) &&& b0 &&& x) == 3) = true) = univ.filter fun k => (S k ∩ ofMask x).card = 3 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    have hc : pop24 (toMask (S k) &&& b0 &&& x) = (S k ∩ ofMask x).card := by
      rw [← card_ofMask, ofMask_land, inter_mask hk₀ k, hB, Finset.inter_assoc, Finset.inter_eq_right.2 hsub]
    rw [hc]
    refine ⟨fun h => h.2, fun h3 => ⟨(mem_tetsB0_iff hk₀ k).2 ?_, h3⟩⟩
    by_cases hkk : k = k₀
    · subst hkk
      rw [hB, Finset.inter_eq_right.2 hsub, h4] at h3
      omega
    · have hle : (S k ∩ ofMask x).card ≤ (S k₀ ∩ S k).card := Finset.card_le_card fun i hi => by
        rw [Finset.mem_inter] at hi ⊢
        exact ⟨by rw [hB]; exact hsub hi.2, hi.1⟩
      rcases inter_card_of_ne hS (Ne.symm hkk) with h2 | h4'
      · omega
      · exact h4'
  have h2' : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ (toMask (S k) &&& b0 == b0 ^^^ x) = true) =
      univ.filter fun k => S k ∩ S k₀ = S k₀ \ ofMask x := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    constructor
    · rintro ⟨-, h⟩
      rw [← inter_mask hk₀ k, h, hB, ofMask_xor_b0 hsub]
    · intro h
      have hx' : toMask (S k) &&& b0 = b0 ^^^ x := by
        rw [← toMask_ofMask (Nat.and_lt_two_pow _ b0_lt), inter_mask hk₀ k, h, hB, ← ofMask_xor_b0 hsub,
          toMask_ofMask (Nat.xor_lt_two_pow b0_lt hlt)]
      exact ⟨hx' ▸ xor_mem_tetsB0 hx, hx'⟩
  rw [h3, h2', nbr_N3 hS k₀ h4 (by rw [hB]; exact hsub)]
  push_cast
  ring

theorem tUnchosenC_sat (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {L : List ℕ}
    (hun : ∀ k, toMask (S k) &&& b0 ∈ tetsB0 → (sides b0 L).contains (toMask (S k) &&& b0) = false) :
    pbSat (tassign S) (tUnchosenC L) := by
  rw [tassign, tUnchosenC, pbSat_kEq tetsB0_nodup, sum_ite_ind, card_tUsed hS hk₀]
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro k - ⟨hk, hc⟩
  rw [hun k hk] at hc
  exact absurd hc (by decide)

theorem tBlockO_false (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {o : List ℕ}
    (h : ¬ pbSat (tassign S) (tBlockO o)) :
    20 ≤ (univ.filter fun k => o.contains (toMask (S k) &&& b0) = true).card := by
  rw [tassign, tBlockO, pbSat_kGe tetsB0_nodup] at h
  have e : ∀ t, (if tUsed S t = true then -ind (o.contains t) else 0) =
      -(if tUsed S t = true then ind (o.contains t) else 0) := fun t => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_neg_distrib, sum_ite_ind, card_tUsed hS hk₀] at h
  have : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ o.contains (toMask (S k) &&& b0) = true).card ≤
      (univ.filter fun k => o.contains (toMask (S k) &&& b0) = true).card :=
    Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.2
  omega

/-! ### The constraints of level 1 -/

theorem dSumC_sat (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) : pbSat (dassign S) dSumC := by
  rw [dassign, dSumC, pbSat_kEq dirs_nodup]
  have e : ∀ d, (if dUsed S d = true then (1 : ℤ) else 0) = if dUsed S d = true then ind true else 0 :=
    fun d => by simp [ind]
  rw [Finset.sum_congr rfl fun d _ => e d, sum_ite_ind dirs.toFinset (dUsed S) (fun _ => true),
    card_dUsed hS hk₀]
  have : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧
      (fun _ => true) (dirOf (toMask (S k) &&& b0)) = true) = univ.filter fun k => (S k₀ ∩ S k).card = 4 := by
    ext k; simp [mem_tetsB0_iff hk₀ k]
  rw [this, card_nbrs hS k₀]
  rfl

theorem dHypC_sat (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {h : ℕ} (hh : h ∈ hyps) :
    pbSat (dassign S) (dHypC h) := by
  classical
  rw [dassign, dHypC, pbSat_kEq dirs_nodup, sum_ite_ind, card_dUsed hS hk₀]
  obtain ⟨⟨hH, hHb⟩, ⟨hH', hH'b⟩⟩ := hyp_spec hh
  have hB : S k₀ = ofMask b0 := by rw [← hk₀, ofMask_toMask]
  have hdisj : ∀ m, m &&& b0 = 0 → ofMask m ∩ S k₀ = ∅ := fun m hm => by
    rw [hB, ← ofMask_land, hm]; ext i; simp [mem_ofMask]
  have hiff : ∀ k, toMask (S k) &&& b0 ∈ tetsB0 → (wDir h (dirOf (toMask (S k) &&& b0)) = true ↔
      (S k ∩ ofMask h = ∅ ∨ S k ∩ ofMask (cohyp h) = ∅)) := fun k hk => by
    have hc := List.all_eq_true.1 (List.all_eq_true.1 (wdir_ok hh) _ hk) _ (mem_throughOf hS hk₀ hk)
    rw [← land_eq_zero_iff, ← land_eq_zero_iff]
    revert hc
    cases wDir h (dirOf (toMask (S k) &&& b0)) <;> simp
  have e : (univ.filter fun k => toMask (S k) &&& b0 ∈ tetsB0 ∧ wDir h (dirOf (toMask (S k) &&& b0)) = true) =
      (univ.filter fun k => S k ∩ ofMask h = ∅ ∧ (S k ∩ S k₀).card = 4) ∪
        (univ.filter fun k => S k ∩ ofMask (cohyp h) = ∅ ∧ (S k ∩ S k₀).card = 4) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnb : toMask (S k) &&& b0 ∈ tetsB0 ↔ (S k ∩ S k₀).card = 4 := by
      rw [mem_tetsB0_iff hk₀ k, Finset.inter_comm]
    constructor
    · rintro ⟨hk, hw⟩
      rcases (hiff k hk).1 hw with h0 | h0
      · exact Or.inl ⟨h0, hnb.1 hk⟩
      · exact Or.inr ⟨h0, hnb.1 hk⟩
    · rintro (⟨h0, h4⟩ | ⟨h0, h4⟩)
      · exact ⟨hnb.2 h4, (hiff k (hnb.2 h4)).2 (Or.inl h0)⟩
      · exact ⟨hnb.2 h4, (hiff k (hnb.2 h4)).2 (Or.inr h0)⟩
  have hdj : Disjoint (univ.filter fun k => S k ∩ ofMask h = ∅ ∧ (S k ∩ S k₀).card = 4)
      (univ.filter fun k => S k ∩ ofMask (cohyp h) = ∅ ∧ (S k ∩ S k₀).card = 4) := by
    rw [Finset.disjoint_filter]
    rintro k - ⟨h1, h4⟩ ⟨h2, -⟩
    -- `S k` would lie in `B₀`: it misses both halves of the complement of `B₀`
    have hsub : S k ⊆ S k₀ := by
      intro i hi
      by_contra hni
      have hb : b0.testBit i = false := by
        rw [hB, mem_ofMask] at hni; simpa using hni
      by_cases hhi : h.testBit i = true
      · have : i ∈ S k ∩ ofMask h := Finset.mem_inter.2 ⟨hi, mem_ofMask.2 hhi⟩
        rw [h1] at this; exact absurd this (Finset.notMem_empty _)
      · have hc : (cohyp h).testBit i = true := by
          simp only [cohyp, Nat.testBit_xor, hb, Bool.not_eq_true] at hhi ⊢
          rw [hhi]
          have : (16777215 : ℕ).testBit i = true := by
            have hi24 := i.2
            interval_cases (i : ℕ) <;> decide
          simp [this]
        have : i ∈ S k ∩ ofMask (cohyp h) := Finset.mem_inter.2 ⟨hi, mem_ofMask.2 hc⟩
        rw [h2] at this; exact absurd this (Finset.notMem_empty _)
    rw [Finset.inter_eq_left.2 hsub, (hS.octad k).2] at h4
    omega
  rw [e, Finset.card_union_of_disjoint hdj, nbr_disjoint hS k₀ hH (hdisj h hHb),
    nbr_disjoint hS k₀ hH' (hdisj _ hH'b)]
  rfl

theorem dBlockS_false (hS : IsOctadDesign S) {k₀ : V} (hk₀ : toMask (S k₀) = b0) {L : List ℕ}
    (hf : ¬ pbSat (dassign S) (dBlockS L)) (k : V) (hk : toMask (S k) &&& b0 ∈ tetsB0) :
    (sides b0 L).contains (toMask (S k) &&& b0) = false := by
  rw [dassign, dBlockS, pbSat_kGe dirs_nodup, sum_ite_ind, card_dUsed hS hk₀] at hf
  cases hc : (sides b0 L).contains (toMask (S k) &&& b0)
  · rfl
  · exfalso
    apply hf
    have hmem : k ∈ univ.filter fun k' => toMask (S k') &&& b0 ∈ tetsB0 ∧
        (L.contains (dirOf (toMask (S k') &&& b0)) || L.contains (b0 ^^^ dirOf (toMask (S k') &&& b0))) = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hk, ?_⟩
      have hx := List.contains_iff_mem.1 hc
      rcases dirOf_xor (toMask (S k) &&& b0) with e | e <;> rw [e] <;>
        rcases mem_sides.1 hx with hm | hm
      all_goals simp [hm]
    exact_mod_cast Finset.card_pos.2 ⟨k, hmem⟩

end KovalSRG69.Octads
