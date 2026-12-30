import KovalSRG69.Octads.Design
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sextets of the concrete Golay code

Every 5-set of `Fin 24` lies in exactly one octad (the Steiner system S(5, 8, 24) of the vendored Sphere-Packing
files).  Hence two octads through a tetrad `x` meet exactly in `x`, and the octads through `x` cut the other 20 points
into five tetrads: with `x` they form the **sextet** of `x` (`sextet x`), six disjoint tetrads any two of which form
an octad.
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

open Classical in
/-- Octads are decidable (classically; no computation is done with this instance). -/
noncomputable instance : DecidablePred IsOctad := fun _ => Classical.dec _

theorem isOctad_iff_mem_octadsFromCode (O : Finset (Fin 24)) :
    IsOctad O ↔ O ∈ octadsFromCode extendedBinaryGolayConcrete := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨wordOf O, h1, by rw [weight_wordOf, h2], (support_wordOf O).symm⟩
  · rintro ⟨w, hw, hw8, rfl⟩
    refine ⟨by rw [wordOf_support]; exact hw, ?_⟩
    rw [← weight_wordOf, wordOf_support, hw8]

/-- **Every 5-set lies in exactly one octad.** -/
theorem existsUnique_octad_of_card_five {F : Finset (Fin 24)} (hF : F.card = 5) :
    ∃! O, IsOctad O ∧ F ⊆ O := by
  obtain ⟨St, hSt⟩ := steiner_S_5_8_24_from_isExtendedBinaryGolayCode extendedBinaryGolayConcrete
    isExtendedBinaryGolayCode_extendedBinaryGolayConcrete
  obtain ⟨O, ⟨hO, hFO⟩, huniq⟩ := St.cover_unique F hF
  rw [hSt] at hO huniq
  refine ⟨O, ⟨(isOctad_iff_mem_octadsFromCode O).2 hO, hFO⟩, fun O' ⟨hO', hFO'⟩ => ?_⟩
  exact huniq O' ⟨(isOctad_iff_mem_octadsFromCode O').1 hO', hFO'⟩

theorem octad_eq_of_card_five_le {O O' F : Finset (Fin 24)} (hO : IsOctad O) (hO' : IsOctad O')
    (hF : F.card = 5) (h : F ⊆ O) (h' : F ⊆ O') : O = O' :=
  (existsUnique_octad_of_card_five hF).unique ⟨hO, h⟩ ⟨hO', h'⟩

/-- Two distinct octads meet in at most 4 points. -/
theorem card_inter_le_four {O O' : Finset (Fin 24)} (hO : IsOctad O) (hO' : IsOctad O') (hne : O ≠ O') :
    (O ∩ O').card ≤ 4 := by
  rcases inter_card_octads hO hO' with h | h | h | h
  · omega
  · omega
  · omega
  · exact absurd h hne

/-- Two distinct octads containing a tetrad `x` meet exactly in `x`. -/
theorem inter_eq_of_tetrad {x O O' : Finset (Fin 24)} (hx : x.card = 4) (hO : IsOctad O) (hO' : IsOctad O')
    (hne : O ≠ O') (h : x ⊆ O) (h' : x ⊆ O') : O ∩ O' = x := by
  have hsub : x ⊆ O ∩ O' := Finset.subset_inter h h'
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hx]; exact card_inter_le_four hO hO' hne)).symm

/-- The octad through a tetrad `x` and a point `p` outside it. -/
noncomputable def octadThrough (x : Finset (Fin 24)) (p : Fin 24) : Finset (Fin 24) :=
  if h : (insert p x).card = 5 then (existsUnique_octad_of_card_five h).exists.choose else ∅

theorem octadThrough_spec {x : Finset (Fin 24)} (hx : x.card = 4) {p : Fin 24} (hp : p ∉ x) :
    IsOctad (octadThrough x p) ∧ insert p x ⊆ octadThrough x p := by
  have h : (insert p x).card = 5 := by rw [Finset.card_insert_of_notMem hp, hx]
  simp only [octadThrough, h, ↓reduceDIte]
  exact (existsUnique_octad_of_card_five h).exists.choose_spec

/-- The **sextet** of a tetrad `x`: `x` and the parts outside `x` of the octads through `x`. -/
noncomputable def sextet (x : Finset (Fin 24)) : Finset (Finset (Fin 24)) :=
  insert x ((univ.filter fun O => IsOctad O ∧ x ⊆ O).image fun O => O \ x)

theorem mem_sextet {x y : Finset (Fin 24)} :
    y ∈ sextet x ↔ y = x ∨ ∃ O, IsOctad O ∧ x ⊆ O ∧ y = O \ x := by
  simp only [sextet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨O, ⟨hO, hx⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨O, hO, hx, rfl⟩
  · rintro (h | ⟨O, hO, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨O, ⟨hO, hx⟩, rfl⟩

section Structure

variable {x : Finset (Fin 24)} (hx : x.card = 4)
include hx

theorem card_of_mem_sextet {y : Finset (Fin 24)} (hy : y ∈ sextet x) : y.card = 4 := by
  rcases mem_sextet.1 hy with rfl | ⟨O, hO, hxO, rfl⟩
  · exact hx
  · rw [Finset.card_sdiff_of_subset hxO, hO.2, hx]

theorem disjoint_of_mem_sextet {y y' : Finset (Fin 24)} (hy : y ∈ sextet x) (hy' : y' ∈ sextet x) (hne : y ≠ y') :
    Disjoint y y' := by
  rcases mem_sextet.1 hy with rfl | ⟨O, hO, hxO, rfl⟩ <;> rcases mem_sextet.1 hy' with rfl | ⟨O', hO', hxO', rfl⟩
  · exact absurd rfl hne
  · exact Finset.disjoint_sdiff
  · exact Finset.sdiff_disjoint
  · have hOO : O ≠ O' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro p hp hp'
    have := inter_eq_of_tetrad hx hO hO' hOO hxO hxO'
    have hpx : p ∈ O ∩ O' := Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hp).1, (Finset.mem_sdiff.1 hp').1⟩
    rw [this] at hpx
    exact (Finset.mem_sdiff.1 hp).2 hpx

theorem exists_mem_sextet (p : Fin 24) : ∃ y ∈ sextet x, p ∈ y := by
  by_cases hp : p ∈ x
  · exact ⟨x, Finset.mem_insert_self _ _, hp⟩
  · obtain ⟨hO, hsub⟩ := octadThrough_spec hx hp
    refine ⟨octadThrough x p \ x, mem_sextet.2 (Or.inr ⟨_, hO, fun q hq => hsub (Finset.mem_insert_of_mem hq), rfl⟩), ?_⟩
    exact Finset.mem_sdiff.2 ⟨hsub (Finset.mem_insert_self _ _), hp⟩

theorem sum_card_inter_sextet (B : Finset (Fin 24)) : ∑ y ∈ sextet x, (B ∩ y).card = B.card := by
  have hdisj : (sextet x : Set (Finset (Fin 24))).PairwiseDisjoint fun y => B ∩ y := by
    intro y hy y' hy' hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjoint_of_mem_sextet hx hy hy' hne))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨y, -, hpB, -⟩
    exact hpB
  · intro hpB
    obtain ⟨y, hy, hpy⟩ := exists_mem_sextet hx p
    exact ⟨y, hy, hpB, hpy⟩

theorem card_sextet : (sextet x).card = 6 := by
  have h := sum_card_inter_sextet hx univ
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun y hy => card_of_mem_sextet hx hy, Finset.sum_const, smul_eq_mul] at h
  omega

theorem isOctad_union {y y' : Finset (Fin 24)} (hy : y ∈ sextet x) (hy' : y' ∈ sextet x) (hne : y ≠ y') :
    IsOctad (y ∪ y') := by
  rcases mem_sextet.1 hy with rfl | ⟨O, hO, hxO, rfl⟩ <;> rcases mem_sextet.1 hy' with rfl | ⟨O', hO', hxO', rfl⟩
  · exact absurd rfl hne
  · rwa [Finset.union_sdiff_of_subset hxO']
  · rwa [Finset.union_comm, Finset.union_sdiff_of_subset hxO]
  · have hOO : O ≠ O' := fun h => hne (by rw [h])
    have hint := inter_eq_of_tetrad hx hO hO' hOO hxO hxO'
    have hsymm : O \ x ∪ O' \ x = symmDiff O O' := by
      rw [symmDiff_def, ← hint, Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right]
    rw [hsymm]
    refine ⟨by rw [wordOf_symmDiff]; exact extendedBinaryGolayConcrete_linear.2 _ _ hO.1 hO'.1, ?_⟩
    have hc := card_symmDiff_add O O'
    rw [hint, hO.2, hO'.2, hx] at hc
    omega

end Structure

/-! ### How an octad meets a sextet -/

/-- The possible intersection numbers of an octad with the six tetrads of a sextet (a finite check by the kernel):
`(4,4,0,0,0,0)`, `(3,1,1,1,1,1)` or `(2,2,2,2,0,0)`. -/
theorem pattern_numeric (v : Fin 6 → Fin 5) : (∑ i, (v i : ℕ)) = 8 →
    (∀ i j, i ≠ j → (v i : ℕ) + v j = 0 ∨ (v i : ℕ) + v j = 2 ∨ (v i : ℕ) + v j = 4 ∨ (v i : ℕ) + v j = 8) →
    ((∑ i, Nat.choose (v i : ℕ) 2) = 12 ∧ ∃ i j, i ≠ j ∧ (v i : ℕ) + v j = 8) ∨
    ((∑ i, Nat.choose (v i : ℕ) 2) = 3 ∧ ∀ i, (v i : ℕ) % 2 = 1) ∨
    ((∑ i, Nat.choose (v i : ℕ) 2) = 4 ∧ (∀ i, (v i : ℕ) % 2 = 0) ∧ ∀ i j, i ≠ j → (v i : ℕ) + v j ≠ 8) := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  generalize v 0 = a, v 1 = b, v 2 = c, v 3 = d, v 4 = e, v 5 = f
  revert a b c d e f
  decide +kernel

theorem two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

/-- `B` is the union of two tetrads of the sextet of `x`. -/
def IsEdge (x B : Finset (Fin 24)) : Prop := ∃ y ∈ sextet x, ∃ y' ∈ sextet x, y ≠ y' ∧ B = y ∪ y'

open Classical in
noncomputable instance (x : Finset (Fin 24)) : DecidablePred (IsEdge x) := fun _ => Classical.dec _

section Pattern

variable {x : Finset (Fin 24)} (hx : x.card = 4)
include hx

/-- **An octad meets a sextet as an edge (`Σ C(·,2) = 12`), oddly (`= 3`) or as `(2,2,2,2,0,0)` (`= 4`).** -/
theorem pattern {B : Finset (Fin 24)} (hB : IsOctad B) :
    (IsEdge x B ∧ (B ∩ x).card % 2 = 0 ∧ ∑ y ∈ sextet x, ((B ∩ y).card).choose 2 = 12) ∨
    (¬ IsEdge x B ∧ (B ∩ x).card % 2 = 1 ∧ ∑ y ∈ sextet x, ((B ∩ y).card).choose 2 = 3) ∨
    (¬ IsEdge x B ∧ (B ∩ x).card % 2 = 0 ∧ ∑ y ∈ sextet x, ((B ∩ y).card).choose 2 = 4) := by
  classical
  let es : Fin 6 ≃ sextet x := (Finset.equivFinOfCardEq (card_sextet hx)).symm
  have hle : ∀ i, (B ∩ (es i : Finset (Fin 24))).card < 5 := fun i =>
    Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_right).trans (card_of_mem_sextet hx (es i).2).le)
  let v : Fin 6 → Fin 5 := fun i => ⟨(B ∩ (es i : Finset (Fin 24))).card, hle i⟩
  have hsumv : ∀ g : ℕ → ℕ, ∑ i, g (v i : ℕ) = ∑ y ∈ sextet x, g (B ∩ y).card := fun g => by
    rw [← Finset.sum_coe_sort (sextet x) fun y => g (B ∩ y).card]
    exact Equiv.sum_comp es fun y => g (B ∩ (y : Finset (Fin 24))).card
  have hne : ∀ i j, i ≠ j → (es i : Finset (Fin 24)) ≠ es j := fun i j hij h =>
    hij (es.injective (Subtype.ext h))
  have hunion : ∀ i j, i ≠ j →
      (B ∩ (es i : Finset (Fin 24))).card + (B ∩ (es j : Finset (Fin 24))).card =
        (B ∩ ((es i : Finset (Fin 24)) ∪ es j)).card := fun i j hij => by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right
        (disjoint_of_mem_sextet hx (es i).2 (es j).2 (hne i j hij)))
  have h8 : ∀ i j, i ≠ j → (v i : ℕ) + v j = 8 → B = (es i : Finset (Fin 24)) ∪ es j := fun i j hij h => by
    have hO := isOctad_union hx (es i).2 (es j).2 (hne i j hij)
    change (B ∩ (es i : Finset (Fin 24))).card + (B ∩ (es j : Finset (Fin 24))).card = 8 at h
    rw [hunion i j hij] at h
    have hsub : B ⊆ (es i : Finset (Fin 24)) ∪ es j := by
      have : B ∩ ((es i : Finset (Fin 24)) ∪ es j) = B :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, hB.2])
      rw [← this]
      exact Finset.inter_subset_right
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hO.2, hB.2])
  have hpairs : ∀ i j, i ≠ j →
      (v i : ℕ) + v j = 0 ∨ (v i : ℕ) + v j = 2 ∨ (v i : ℕ) + v j = 4 ∨ (v i : ℕ) + v j = 8 := fun i j hij => by
    change (B ∩ (es i : Finset (Fin 24))).card + (B ∩ (es j : Finset (Fin 24))).card = 0 ∨ _
    rw [hunion i j hij]
    rcases inter_card_octads hB (isOctad_union hx (es i).2 (es j).2 (hne i j hij)) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h, Finset.inter_self]; exact hB.2)))
  have hsum8 : (∑ i, (v i : ℕ)) = 8 := by
    have h := hsumv id
    simp only [id] at h
    rw [h]
    exact (sum_card_inter_sextet hx B).trans hB.2
  -- `x` is one of the six tetrads
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (es i₀ : Finset (Fin 24)) = x := ⟨es.symm ⟨x, Finset.mem_insert_self _ _⟩, by simp⟩
  have hvx : (v i₀ : ℕ) = (B ∩ x).card := by simp only [v, hi₀]
  -- an edge meets every tetrad of the sextet in 0 or 4 points
  have hedge_even : IsEdge x B → (B ∩ x).card % 2 = 0 := by
    rintro ⟨y, hy, y', hy', hyy, rfl⟩
    rw [Finset.union_inter_distrib_right]
    have hx' : x ∈ sextet x := Finset.mem_insert_self _ _
    have key : ∀ z ∈ sextet x, (z ∩ x).card = 0 ∨ (z ∩ x).card = 4 := fun z hz => by
      by_cases hzx : z = x
      · right; rw [hzx, Finset.inter_self, hx]
      · left; rw [Finset.card_eq_zero]; exact Finset.disjoint_iff_inter_eq_empty.1 (disjoint_of_mem_sextet hx hz hx' hzx)
    have hd : Disjoint (y ∩ x) (y' ∩ x) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (disjoint_of_mem_sextet hx hy hy' hyy))
    rw [Finset.card_union_of_disjoint hd]
    rcases key y hy with h | h <;> rcases key y' hy' with h' | h' <;> omega
  rcases pattern_numeric v hsum8 hpairs with ⟨hc, i, j, hij, h⟩ | ⟨hc, hodd⟩ | ⟨hc, heven, hno⟩
  · have hE : IsEdge x B := ⟨_, (es i).2, _, (es j).2, hne i j hij, h8 i j hij h⟩
    exact Or.inl ⟨hE, hedge_even hE, by rw [← hsumv fun n => n.choose 2]; exact hc⟩
  · refine Or.inr (Or.inl ⟨fun hE => ?_, by rw [← hvx]; exact hodd i₀, by rw [← hsumv fun n => n.choose 2]; exact hc⟩)
    have := hedge_even hE
    rw [← hvx, hodd i₀] at this
    exact absurd this (by decide)
  · refine Or.inr (Or.inr ⟨?_, by rw [← hvx]; exact heven i₀, by rw [← hsumv fun n => n.choose 2]; exact hc⟩)
    rintro ⟨y, hy, y', hy', hyy, hBy⟩
    obtain ⟨i, hi⟩ : ∃ i, es i = ⟨y, hy⟩ := ⟨es.symm ⟨y, hy⟩, by simp⟩
    obtain ⟨j, hj⟩ : ∃ j, es j = ⟨y', hy'⟩ := ⟨es.symm ⟨y', hy'⟩, by simp⟩
    have hij : i ≠ j := fun h => hyy (by
      have := congrArg Subtype.val (hi.symm.trans ((congrArg es h).trans hj))
      simpa using this)
    apply hno i j hij
    change (B ∩ (es i : Finset (Fin 24))).card + (B ∩ (es j : Finset (Fin 24))).card = 8
    rw [hunion i j hij, hi, hj]
    simp only
    rw [← hBy, Finset.inter_self, hB.2]

end Pattern

/-! ### The tetrad identity -/

section Identity

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

theorem sum_choose_two_tetrad (hS : IsOctadDesign S) {y : Finset (Fin 24)} (hy : y.card = 4) :
    ∑ k, ((S k ∩ y).card).choose 2 = 42 := by
  have h1 := sum_inter hS y
  have h2 := sum_inter_sq hS y
  rw [hy] at h1 h2
  have key : ∀ k, 2 * ((S k ∩ y).card).choose 2 + (y ∩ S k).card = (y ∩ S k).card ^ 2 := fun k => by
    rw [Finset.inter_comm (S k), sq]
    exact two_mul_choose_two_add _
  have := Finset.sum_congr rfl fun k (_ : k ∈ univ) => key k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2] at this
  omega

/-- **The tetrad identity.**  For a tetrad `x`, with `m₃` the members meeting `x` in 3 points, `s` those
containing `x` and `e` those which are unions of two tetrads of the sextet of `x`: `m₃ + 2 s = 2 e + 4`. -/
theorem tetrad_identity (hS : IsOctadDesign S) {x : Finset (Fin 24)} (hx : x.card = 4) :
    (univ.filter fun k => (S k ∩ x).card = 3).card + 2 * (univ.filter fun k => (S k ∩ x).card = 4).card =
      2 * (univ.filter fun k => IsEdge x (S k)).card + 4 := by
  classical
  have h252 : ∑ k, ∑ y ∈ sextet x, ((S k ∩ y).card).choose 2 = 252 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun y hy => sum_choose_two_tetrad hS (card_of_mem_sextet hx hy),
      Finset.sum_const, card_sextet hx, smul_eq_mul]
  have hblock : ∀ k, ∑ y ∈ sextet x, ((S k ∩ y).card).choose 2 =
      12 * (if IsEdge x (S k) then 1 else 0) + 3 * (if (S k ∩ x).card % 2 = 1 then 1 else 0) +
        4 * (if ¬ IsEdge x (S k) ∧ (S k ∩ x).card % 2 = 0 then 1 else 0) ∧
      (if IsEdge x (S k) then 1 else 0) + (if (S k ∩ x).card % 2 = 1 then 1 else 0) +
        (if ¬ IsEdge x (S k) ∧ (S k ∩ x).card % 2 = 0 then 1 else 0) = 1 := fun k => by
    rcases pattern hx (hS.octad k) with ⟨hE, he, hc⟩ | ⟨hE, ho, hc⟩ | ⟨hE, he, hc⟩
    · simp [hE, he, hc]
    · simp [hE, ho, hc]
    · simp [hE, he, hc]
  have hsum1 := Finset.sum_congr rfl fun k (_ : k ∈ univ) => (hblock k).1
  have hsum2 := Finset.sum_congr rfl fun k (_ : k ∈ univ) => (hblock k).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, h252] at hsum1
  simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, Finset.card_univ,
    card_eq_69 hS, smul_eq_mul, mul_one] at hsum2
  -- the moments of `|S k ∩ x|`
  have hval : ∀ k, (S k ∩ x).card ≤ 4 := fun k => hx ▸ Finset.card_le_card Finset.inter_subset_right
  have key : ∀ g : ℕ → ℕ, ∑ k, g (S k ∩ x).card =
      ∑ i ∈ Finset.range 5, g i * (univ.filter fun k => (S k ∩ x).card = i).card := fun g => by
    have : ∀ k, g (S k ∩ x).card = ∑ i ∈ Finset.range 5, g i * (if (S k ∩ x).card = i then 1 else 0) := fun k => by
      rw [Finset.sum_eq_single (S k ∩ x).card]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hval k))) h
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.card_filter]
  have m0 := key fun _ => 1
  have m1 := key id
  have m2 := key fun i => i ^ 2
  have mo := key fun i => if i % 2 = 1 then 1 else 0
  have e1 := sum_inter hS x
  have e2 := sum_inter_sq hS x
  simp only [Finset.inter_comm x] at e1 e2
  rw [hx] at e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, id] at m0 m1 m2 mo
  simp only [Finset.sum_const, Finset.card_univ, card_eq_69 hS, smul_eq_mul, mul_one] at m0
  rw [e1] at m1
  rw [e2] at m2
  have hodd : (univ.filter fun k => (S k ∩ x).card % 2 = 1).card = ∑ k, (if (S k ∩ x).card % 2 = 1 then 1 else 0) :=
    Finset.card_filter _ _
  rw [hodd, mo] at hsum1 hsum2
  norm_num at m0 m1 m2 hsum1 hsum2
  omega

end Identity

/-! ### A sextet is the sextet of each of its tetrads -/

theorem sextet_eq_of_mem {x z : Finset (Fin 24)} (hx : x.card = 4) (hz : z ∈ sextet x) : sextet z = sextet x := by
  have hz4 := card_of_mem_sextet hx hz
  have hsub : sextet z ⊆ sextet x := by
    intro w hw
    rcases mem_sextet.1 hw with rfl | ⟨O, hO, hzO, rfl⟩
    · exact hz
    · -- a point of `O ∖ z` lies in a tetrad `y` of the sextet of `x`; then `O = z ∪ y`
      have hne : (O \ z).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
        intro h
        have := Finset.card_le_card h
        rw [hO.2, hz4] at this
        omega
      obtain ⟨p, hp⟩ := hne
      obtain ⟨y, hy, hpy⟩ := exists_mem_sextet hx p
      have hyz : y ≠ z := fun h => (Finset.mem_sdiff.1 hp).2 (h ▸ hpy)
      have hOy := isOctad_union hx hz hy hyz.symm
      have h5 : (insert p z).card = 5 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hp).2, hz4]
      have hOeq : O = z ∪ y := octad_eq_of_card_five_le hO hOy h5
        (Finset.insert_subset (Finset.mem_sdiff.1 hp).1 hzO)
        (Finset.insert_subset (Finset.mem_union_right _ hpy) Finset.subset_union_left)
      rw [hOeq, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint
        (disjoint_of_mem_sextet hx hy hz hyz)]
      exact hy
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_sextet hx, card_sextet hz4])

/-- Two distinct octads which are both unions of two tetrads of the sextet of `x` share exactly one of its
tetrads, and `x` lies in the sextet of their intersection. -/
theorem common_edge {x B B' : Finset (Fin 24)} (hx : x.card = 4) (hE : IsEdge x B) (hE' : IsEdge x B')
    (hne : B ≠ B') : (B ∩ B').card = 0 ∨ ((B ∩ B').card = 4 ∧ x ∈ sextet (B ∩ B')) := by
  obtain ⟨y1, hy1, y2, hy2, h12, rfl⟩ := hE
  obtain ⟨y3, hy3, y4, hy4, h34, rfl⟩ := hE'
  have hdisj : ∀ a ∈ sextet x, ∀ b ∈ sextet x, a ≠ b → a ∩ b = ∅ := fun a ha b hb hab =>
    Finset.disjoint_iff_inter_eq_empty.1 (disjoint_of_mem_sextet hx ha hb hab)
  have hx' : x ∈ sextet x := Finset.mem_insert_self _ _
  have key : ∀ a ∈ sextet x, x ∈ sextet a := fun a ha => by
    rw [sextet_eq_of_mem hx ha]; exact hx'
  have expand : (y1 ∪ y2) ∩ (y3 ∪ y4) = (y1 ∩ y3) ∪ (y1 ∩ y4) ∪ ((y2 ∩ y3) ∪ (y2 ∩ y4)) := by
    rw [Finset.union_inter_distrib_right, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
  have c4 : ∀ a ∈ sextet x, (a.card = 4 ∧ x ∈ sextet a) := fun a ha => ⟨card_of_mem_sextet hx ha, key a ha⟩
  rw [expand]
  by_cases a13 : y1 = y3
  · subst a13
    have a24 : y2 ≠ y4 := fun h => hne (by rw [h])
    rw [Finset.inter_self, hdisj y1 hy1 y4 hy4 h34, hdisj y2 hy2 y1 hy1 (Ne.symm h12), hdisj y2 hy2 y4 hy4 a24]
    simp only [Finset.union_empty]
    exact Or.inr (c4 y1 hy1)
  by_cases a14 : y1 = y4
  · subst a14
    have a23 : y2 ≠ y3 := fun h => hne (by rw [h, Finset.union_comm])
    rw [Finset.inter_self, hdisj y1 hy1 y3 hy3 (Ne.symm h34), hdisj y2 hy2 y3 hy3 a23,
      hdisj y2 hy2 y1 hy1 (Ne.symm h12)]
    simp only [Finset.union_empty, Finset.empty_union]
    exact Or.inr (c4 y1 hy1)
  rw [hdisj y1 hy1 y3 hy3 a13, hdisj y1 hy1 y4 hy4 a14]
  by_cases a23 : y2 = y3
  · subst a23
    rw [Finset.inter_self, hdisj y2 hy2 y4 hy4 h34]
    simp only [Finset.union_empty, Finset.empty_union]
    exact Or.inr (c4 y2 hy2)
  by_cases a24 : y2 = y4
  · subst a24
    rw [Finset.inter_self, hdisj y2 hy2 y3 hy3 a23]
    simp only [Finset.union_empty, Finset.empty_union]
    exact Or.inr (c4 y2 hy2)
  rw [hdisj y2 hy2 y3 hy3 a23, hdisj y2 hy2 y4 hy4 a24]
  simp

end KovalSRG69.Octads
