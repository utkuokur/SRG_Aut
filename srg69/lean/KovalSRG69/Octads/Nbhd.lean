import KovalSRG69.Octads.Fourier

/-!
# The neighbourhood of a member

For a member `B₀ = S k₀` of a 2-(24, 8, 7) design of octads:
* `nbr_bisection`: at most one member meets `B₀` in `a` or in `B₀ ∖ a` (a tetrad `a ⊆ B₀`);
* `nbr_N3`: for a tetrad `x ⊆ B₀`, the members meeting `x` in three points number `4 + 2·#{k : S k ∩ B₀ = B₀ ∖ x}`;
* `nbr_disjoint`: an octad `H` disjoint from `B₀` is disjoint from exactly two members meeting `B₀` in four points;
* `card_nbrs`: `B₀` has 20 neighbours (in `Fourier.lean`).
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-- Two octads disjoint from an octad do not meet in two points. -/
theorem inter_ne_two_of_disjoint {H O O' : Finset (Fin 24)} (hH : IsOctad H) (hO : IsOctad O) (hO' : IsOctad O')
    (h1 : O ∩ H = ∅) (h2 : O' ∩ H = ∅) : (O ∩ O').card ≠ 2 := by
  intro h
  have hD : wordOf (symmDiff (symmDiff O O') H) ∈ extendedBinaryGolayConcrete :=
    mem_concrete_symmDiff (mem_concrete_symmDiff hO.1 hO'.1) hH.1
  have hc1 := card_symmDiff_add O O'
  have hdisj : symmDiff O O' ∩ H = ∅ := by
    rw [inf_symmDiff_distrib_right, h1, h2]
    rfl
  have hc2 := card_symmDiff_add (symmDiff O O') H
  rw [hdisj, Finset.card_empty] at hc2
  rw [hO.2, hO'.2, h] at hc1
  rw [hH.2] at hc2
  rcases card_mem_concrete hD with h' | h' | h' | h' | h' <;> omega

/-- An octad containing a tetrad `a` is a union of two tetrads of the sextet of `a`. -/
theorem isEdge_of_subset {a O : Finset (Fin 24)} (ha : a.card = 4) (hO : IsOctad O) (haO : a ⊆ O) : IsEdge a O := by
  refine ⟨a, Finset.mem_insert_self _ _, O \ a, mem_sextet.2 (Or.inr ⟨O, hO, haO, rfl⟩), fun h => ?_,
    (Finset.union_sdiff_of_subset haO).symm⟩
  have : a ∩ (O \ a) = a := by rw [← h, Finset.inter_self]
  rw [Finset.inter_sdiff_self] at this
  rw [← this] at ha
  simp at ha

/-- An octad containing the complement `B ∖ a` of a tetrad in an octad `B` is an edge of the sextet of `a`. -/
theorem isEdge_of_subset_compl {a B O : Finset (Fin 24)} (ha : a.card = 4) (hB : IsOctad B) (haB : a ⊆ B)
    (hO : IsOctad O) (hsub : B \ a ⊆ O) : IsEdge a O := by
  have hc : (B \ a).card = 4 := by rw [Finset.card_sdiff_of_subset haB, hB.2, ha]
  have hmem : B \ a ∈ sextet a := mem_sextet.2 (Or.inr ⟨B, hB, haB, rfl⟩)
  have hs := sextet_eq_of_mem ha hmem
  obtain ⟨y, hy, y', hy', hne, hO'⟩ := isEdge_of_subset hc hO hsub
  exact ⟨y, hs ▸ hy, y', hs ▸ hy', hne, hO'⟩

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

/-- **At most one member meets `B₀` in `a` or in its complement.** -/
theorem nbr_bisection (hS : IsOctadDesign S) (k₀ : V) {a : Finset (Fin 24)} (ha : a.card = 4)
    (haB : a ⊆ S k₀) :
    (univ.filter fun k => S k ∩ S k₀ = a ∨ S k ∩ S k₀ = S k₀ \ a).card ≤ 1 := by
  classical
  have hB := hS.octad k₀
  -- these members and `B₀` are edges of the sextet of `a`
  have hsub : insert k₀ (univ.filter fun k => S k ∩ S k₀ = a ∨ S k ∩ S k₀ = S k₀ \ a) ⊆
      univ.filter fun k => IsEdge a (S k) := by
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact isEdge_of_subset ha hB haB
    · rcases (Finset.mem_filter.1 hk).2 with h | h
      · exact isEdge_of_subset ha (hS.octad k) (h ▸ Finset.inter_subset_left)
      · exact isEdge_of_subset_compl ha hB haB (hS.octad k) (h ▸ Finset.inter_subset_left)
  have hk₀ : k₀ ∉ univ.filter fun k => S k ∩ S k₀ = a ∨ S k ∩ S k₀ = S k₀ \ a := by
    intro h
    rcases (Finset.mem_filter.1 h).2 with h | h
    · rw [Finset.inter_self] at h
      have := hB.2
      rw [h, ha] at this
      omega
    · rw [Finset.inter_self] at h
      have h' : (S k₀).card = (S k₀ \ a).card := by rw [← h]
      rw [Finset.card_sdiff_of_subset haB, hB.2, ha] at h'
      omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hk₀] at this
  have h2 := edges_le_two hS ha
  unfold edges at h2
  omega

/-- A member containing a tetrad `t ⊆ B₀` is `B₀` or meets `B₀` exactly in `t`. -/
theorem eq_or_inter_eq (hS : IsOctadDesign S) (k₀ : V) {t : Finset (Fin 24)} (ht : t.card = 4)
    (htB : t ⊆ S k₀) {k : V} (h : t ⊆ S k) : k = k₀ ∨ S k ∩ S k₀ = t := by
  by_cases hk : k = k₀
  · exact Or.inl hk
  · right
    have hsub : t ⊆ S k ∩ S k₀ := Finset.subset_inter h htB
    rcases inter_card_of_ne hS hk with h2 | h4
    · have := Finset.card_le_card hsub; omega
    · exact (Finset.eq_of_subset_of_card_le hsub (by rw [h4, ht])).symm

/-- **The members meeting a tetrad `x ⊆ B₀` in three points.** -/
theorem nbr_N3 (hS : IsOctadDesign S) (k₀ : V) {x : Finset (Fin 24)} (hx : x.card = 4) (hxB : x ⊆ S k₀) :
    (univ.filter fun k => (S k ∩ x).card = 3).card = 4 + 2 * (univ.filter fun k => S k ∩ S k₀ = S k₀ \ x).card := by
  classical
  have hB := hS.octad k₀
  have hx' : (S k₀ \ x).card = 4 := by rw [Finset.card_sdiff_of_subset hxB, hB.2, hx]
  have hx'B : S k₀ \ x ⊆ S k₀ := Finset.sdiff_subset
  have hid := tetrad_identity hS hx
  set U := univ.filter fun k => S k ∩ S k₀ = x
  set W := univ.filter fun k => S k ∩ S k₀ = S k₀ \ x
  have hk₀U : k₀ ∉ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_self]
    intro h; have := hB.2; rw [h, hx] at this; omega
  have hk₀W : k₀ ∉ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_self]
    intro h; have h' : (S k₀).card = (S k₀ \ x).card := by rw [← h]
    rw [hx', hB.2] at h'; omega
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro k hU hW
    simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and] at hU hW
    rw [hU] at hW
    have : x ∩ (S k₀ \ x) = x := by rw [← hW, Finset.inter_self]
    rw [Finset.inter_sdiff_self] at this
    rw [← this] at hx; simp at hx
  -- members containing `x`
  have hs : (univ.filter fun k => (S k ∩ x).card = 4) = insert k₀ U := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, U]
    constructor
    · intro h
      have hsub : x ⊆ S k := by
        have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S k ∩ x ⊆ x) (by rw [h, hx])
        rw [← this]; exact Finset.inter_subset_left
      exact eq_or_inter_eq hS k₀ hx hxB hsub
    · rintro (rfl | h)
      · rw [Finset.inter_eq_right.2 hxB, hx]
      · rw [Finset.inter_eq_right.2 (h ▸ Finset.inter_subset_left : x ⊆ S k), hx]
  -- members which are edges of the sextet of `x`
  have he : (univ.filter fun k => IsEdge x (S k)) = insert k₀ (U ∪ W) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, U, W]
    constructor
    · rintro ⟨y, hy, y', hy', hyy, hk⟩
      have hxbar : S k₀ \ x ∈ sextet x := mem_sextet.2 (Or.inr ⟨S k₀, hB, hxB, rfl⟩)
      by_cases h1 : y = x ∨ y' = x
      · have hsub : x ⊆ S k := by
          rcases h1 with rfl | rfl
          · rw [hk]; exact Finset.subset_union_left
          · rw [hk]; exact Finset.subset_union_right
        rcases eq_or_inter_eq hS k₀ hx hxB hsub with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      by_cases h2 : y = S k₀ \ x ∨ y' = S k₀ \ x
      · have hsub : S k₀ \ x ⊆ S k := by
          rcases h2 with h | h
          · rw [hk, h]; exact Finset.subset_union_left
          · rw [hk, h]; exact Finset.subset_union_right
        rcases eq_or_inter_eq hS k₀ hx' hx'B hsub with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · -- `S k` is disjoint from `B₀ = x ∪ (B₀ ∖ x)`
        exfalso
        push Not at h1 h2
        have hd : ∀ z ∈ sextet x, z ≠ x → z ≠ S k₀ \ x → Disjoint z (S k₀) := fun z hz h1 h2 => by
          rw [← Finset.union_sdiff_of_subset hxB]
          exact Finset.disjoint_union_right.2 ⟨disjoint_of_mem_sextet hx hz (Finset.mem_insert_self _ _) h1,
            disjoint_of_mem_sextet hx hz hxbar h2⟩
        have hk₀ : k ≠ k₀ := by
          rintro rfl
          have hxk : x ⊆ y ∪ y' := hk ▸ hxB
          have := Finset.disjoint_union_left.2 ⟨hd y hy h1.1 h2.1, hd y' hy' h1.2 h2.2⟩
          rw [← hk] at this
          have h0 := (Finset.disjoint_self_iff_empty _).1 this
          rw [h0] at hB; have := hB.2; simp at this
        have hdisj : Disjoint (S k) (S k₀) := by
          rw [hk]; exact Finset.disjoint_union_left.2 ⟨hd y hy h1.1 h2.1, hd y' hy' h1.2 h2.2⟩
        rcases inter_card_of_ne hS hk₀ with h | h <;> rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj] at h <;>
          simp at h
    · rintro (rfl | h | h)
      · exact isEdge_of_subset hx hB hxB
      · exact isEdge_of_subset hx (hS.octad k) (h ▸ Finset.inter_subset_left)
      · exact isEdge_of_subset_compl hx hB hxB (hS.octad k) (h ▸ Finset.inter_subset_left)
  rw [hs, he, Finset.card_insert_of_notMem hk₀U,
    Finset.card_insert_of_notMem (by rw [Finset.mem_union]; exact fun h => h.elim hk₀U hk₀W),
    Finset.card_union_of_disjoint hUW] at hid
  omega

/-- **An octad disjoint from `B₀` is disjoint from exactly two neighbours of `B₀`.** -/
theorem nbr_disjoint (hS : IsOctadDesign S) (k₀ : V) {H : Finset (Fin 24)} (hH : IsOctad H)
    (hHB : H ∩ S k₀ = ∅) :
    (univ.filter fun k => S k ∩ H = ∅ ∧ (S k ∩ S k₀).card = 4).card = 2 := by
  classical
  have hB := hS.octad k₀
  have hnot : ∀ k, S k ≠ H := fun k h => by
    by_cases hk : k = k₀
    · subst hk; rw [h, Finset.inter_self] at hHB; have := hH.2; rw [hHB] at this; simp at this
    · rcases inter_card_of_ne hS hk with h' | h' <;> rw [h, hHB] at h' <;> simp at h'
  obtain ⟨h3, -⟩ := card_disjoint hS hH hnot
  have hset : (univ.filter fun k => (H ∩ S k).card = 0) =
      insert k₀ (univ.filter fun k => S k ∩ H = ∅ ∧ (S k ∩ S k₀).card = 4) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.card_eq_zero]
    constructor
    · intro h
      by_cases hk : k = k₀
      · exact Or.inl hk
      · right
        refine ⟨by rw [Finset.inter_comm]; exact h, ?_⟩
        rcases inter_card_of_ne hS hk with h2 | h4
        · exact absurd h2 (inter_ne_two_of_disjoint hH (hS.octad k) hB (by rw [Finset.inter_comm]; exact h)
            (by rw [Finset.inter_comm]; exact hHB))
        · exact h4
    · rintro (rfl | ⟨h, -⟩)
      · exact hHB
      · rw [Finset.inter_comm]; exact h
  have hk₀ : k₀ ∉ univ.filter fun k => S k ∩ H = ∅ ∧ (S k ∩ S k₀).card = 4 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_self, hB.2]
    omega
  rw [hset, Finset.card_insert_of_notMem hk₀] at h3
  omega

end KovalSRG69.Octads
