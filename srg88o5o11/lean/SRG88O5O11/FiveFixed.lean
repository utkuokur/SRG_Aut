import SRG88O5O11.Hoffman

/-!
# Automorphisms of order 5: the fixed vertices

For an automorphism `σ` of a strongly regular graph with parameters `(88, 27, 6, 9)` and its set
`F` of fixed vertices:

* `nbrIn_fixedSet_le`: a moved vertex has at most 9 fixed neighbours (they are common neighbours of
  the vertex and its image);
* `phi_le_thirty_three`: `|F| ≤ 33` unless `σ` is the identity (from the bound of `Hoffman.lean`
  and the count of the edges between fixed and moved vertices);
* for `σ` of order 5: a fixed vertex has `2 (mod 5)` fixed neighbours (`nbrIn_fixedSet_mod_five`),
  two non-adjacent fixed vertices have `4 (mod 5)` common fixed neighbours, so a fixed vertex with
  exactly two fixed neighbours forces `|F| = 3` (`phi_eq_three_of_nbrIn_eq_two`); otherwise every
  fixed vertex has at least 7 fixed neighbours and the bound gives `|F| ≥ 15`;
* `phi_eq_three_or_fifteen_le`: three fixed vertices, or at least 15;
  `phi_le_of_orderOf_eq_five`: at most 33.

The cases of 18, 23, 28 and 33 fixed vertices are not treated here.
-/

namespace SRG88O5O11

open Finset

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- The fixed vertices of `σ`. -/
def fixedSet (σ : G ≃g G) : Finset (Fin 88) := univ.filter fun v => σ v = v

omit [DecidableRel G.Adj] in
theorem card_fixedSet (σ : G ≃g G) : (fixedSet σ).card = phi σ := rfl

omit [DecidableRel G.Adj] in
theorem mem_fixedSet {σ : G ≃g G} {v : Fin 88} : v ∈ fixedSet σ ↔ σ v = v := by
  simp [fixedSet]

theorem nbrIn_eq_card_filter (S : Finset (Fin 88)) (z : Fin 88) :
    nbrIn G S z = (S.filter fun c => G.Adj z c).card :=
  (Finset.card_filter _ _).symm

/-- A moved vertex has at most 9 fixed neighbours (`GraphCert.card_fixed_neighbors_le`). -/
theorem nbrIn_fixedSet_le (hG : IsSRG88 G) (σ : G ≃g G) {z : Fin 88} (hz : σ z ≠ z) :
    nbrIn G (fixedSet σ) z ≤ 9 := by
  have h : ((fixedSet σ).filter fun c => G.Adj z c) = (G.neighborFinset z).filter fun w => σ w = w := by
    ext c
    simp only [Finset.mem_filter, mem_fixedSet, SimpleGraph.mem_neighborFinset]
    exact and_comm
  rw [nbrIn_eq_card_filter, h]
  exact (GraphCert.card_fixed_neighbors_le hG σ hz).trans (by decide)

/-- **At most 33 fixed vertices**, for every automorphism other than the identity. -/
theorem phi_le_thirty_three (hG : IsSRG88 G) (σ : G ≃g G) (hne : ∃ x, σ x ≠ x) : phi σ ≤ 33 := by
  set S := fixedSet σ with hS
  have hf : S.card = phi σ := rfl
  have h1 : ∑ x, nbrIn G S x = 27 * S.card := by
    rw [sum_nbrIn, Finset.sum_congr rfl fun c _ => hG.regular c, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h2 := Finset.sum_add_sum_compl S fun x => nbrIn G S x
  have h3 : ∑ x ∈ Sᶜ, nbrIn G S x ≤ Sᶜ.card * 9 := by
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    refine nbrIn_fixedSet_le hG σ ?_
    rw [Finset.mem_compl, hS, mem_fixedSet] at hx
    exact hx
  have h4 := sum_nbrIn_le hG S
  have h5 : Sᶜ.card = 88 - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have h6 : S.card < 88 := by
    obtain ⟨x, hx⟩ := hne
    have : S ⊂ univ := by
      rw [Finset.ssubset_univ_iff]
      intro h
      have hxS : x ∈ S := h ▸ Finset.mem_univ x
      rw [hS, mem_fixedSet] at hxS
      exact hx hxS
    have := Finset.card_lt_card this
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rw [← hf]
  by_contra hcon
  rw [not_le] at hcon
  rw [h5] at h3
  generalize S.card = f at *
  generalize ∑ x ∈ S, nbrIn G S x = A at *
  generalize ∑ x ∈ Sᶜ, nbrIn G S x = B at *
  have h7 : 88 - f + f = 88 := by omega
  nlinarith

section Five

variable (σ : G ≃g G) (hord : orderOf σ = 5)
include hord

omit [DecidableRel G.Adj] in
/-- A set of vertices invariant under `σ` has as many elements as fixed elements, modulo 5. -/
theorem card_filter_fixed_modEq_five (T : Finset (Fin 88)) (hT : ∀ x, x ∈ T ↔ σ x ∈ T) :
    (T.filter fun x => σ x = x).card ≡ T.card [MOD 5] :=
  GraphCert.card_filter_fixed_modEq (perm σ) Nat.prime_five (perm_pow_of_orderOf_eq 5 σ hord) T
    fun x hx => (hT x).mp hx

/-- A fixed vertex has `2 (mod 5)` fixed neighbours. -/
theorem nbrIn_fixedSet_mod_five (hG : IsSRG88 G) {a : Fin 88} (ha : σ a = a) :
    nbrIn G (fixedSet σ) a % 5 = 2 := by
  have hT : ∀ x, x ∈ (univ.filter fun x => G.Adj a x) ↔ σ x ∈ (univ.filter fun x => G.Adj a x) := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := σ.map_rel_iff (a := a) (b := x)
    rw [ha] at h
    exact h.symm
  have h := card_filter_fixed_modEq_five σ hord _ hT
  have hdeg : (univ.filter fun x => G.Adj a x).card = 27 := by
    rw [← hG.regular a, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp
  have heq : ((univ.filter fun x => G.Adj a x).filter fun x => σ x = x) =
      (fixedSet σ).filter fun c => G.Adj a c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fixedSet]
    exact and_comm
  rw [heq, hdeg, ← nbrIn_eq_card_filter] at h
  unfold Nat.ModEq at h
  omega

/-- Two non-adjacent fixed vertices have at least 4 common fixed neighbours. -/
theorem four_le_common_fixed (hG : IsSRG88 G) {a e : Fin 88} (ha : σ a = a) (he : σ e = e)
    (hne : a ≠ e) (hna : ¬G.Adj a e) :
    4 ≤ ((fixedSet σ).filter fun c => G.Adj a c ∧ G.Adj e c).card := by
  have hT : ∀ x, x ∈ (univ.filter fun x => G.Adj x a ∧ G.Adj x e) ↔
      σ x ∈ (univ.filter fun x => G.Adj x a ∧ G.Adj x e) := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := σ.map_rel_iff (a := x) (b := a)
    have h2 := σ.map_rel_iff (a := x) (b := e)
    rw [ha] at h1
    rw [he] at h2
    rw [h1, h2]
  have h := card_filter_fixed_modEq_five σ hord _ hT
  rw [card_filter_adj_not_adj hG hne hna] at h
  have heq : ((univ.filter fun x => G.Adj x a ∧ G.Adj x e).filter fun x => σ x = x) =
      (fixedSet σ).filter fun c => G.Adj a c ∧ G.Adj e c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fixedSet, G.adj_comm x]
    exact and_comm
  rw [heq] at h
  unfold Nat.ModEq at h
  omega

/-- **A fixed vertex with exactly two fixed neighbours: three fixed vertices.** -/
theorem phi_eq_three_of_nbrIn_eq_two (hG : IsSRG88 G) {a : Fin 88} (ha : σ a = a)
    (h2 : nbrIn G (fixedSet σ) a = 2) : phi σ = 3 := by
  have hadj : ∀ e ∈ fixedSet σ, e ≠ a → G.Adj a e := by
    intro e he hea
    by_contra hna
    have h4 := four_le_common_fixed σ hord hG ha (mem_fixedSet.1 he) (Ne.symm hea) hna
    have hsub : ((fixedSet σ).filter fun c => G.Adj a c ∧ G.Adj e c) ⊆
        (fixedSet σ).filter fun c => G.Adj a c := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.1⟩
    have := Finset.card_le_card hsub
    rw [← nbrIn_eq_card_filter, h2] at this
    omega
  have heq : fixedSet σ = insert a ((fixedSet σ).filter fun c => G.Adj a c) := by
    ext e
    rw [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro he
      by_cases hea : e = a
      · exact Or.inl hea
      · exact Or.inr ⟨he, hadj e he hea⟩
    · rintro (rfl | h)
      · exact mem_fixedSet.2 ha
      · exact h.1
  have hnot : a ∉ (fixedSet σ).filter fun c => G.Adj a c := by
    rw [Finset.mem_filter]
    exact fun h => G.irrefl h.2
  rw [← card_fixedSet, heq, Finset.card_insert_of_notMem hnot, ← nbrIn_eq_card_filter, h2]

/-- **Three fixed vertices, or at least fifteen.** -/
theorem phi_eq_three_or_fifteen_le (hG : IsSRG88 G) : phi σ = 3 ∨ 15 ≤ phi σ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_cases hex : ∃ a ∈ fixedSet σ, nbrIn G (fixedSet σ) a = 2
  · obtain ⟨a, ha, h2⟩ := hex
    exact Or.inl (phi_eq_three_of_nbrIn_eq_two σ hord hG (mem_fixedSet.1 ha) h2)
  · right
    push Not at hex
    have h7 : ∀ a ∈ fixedSet σ, 7 ≤ nbrIn G (fixedSet σ) a := by
      intro a ha
      have h1 := nbrIn_fixedSet_mod_five σ hord hG (mem_fixedSet.1 ha)
      have h2 := hex a ha
      omega
    have hsum : (fixedSet σ).card * 7 ≤ ∑ a ∈ fixedSet σ, nbrIn G (fixedSet σ) a :=
      Finset.card_nsmul_le_sum _ _ _ h7
    have hb := sum_nbrIn_le hG (fixedSet σ)
    have hmod := phi_modEq 5 σ (perm_pow_of_orderOf_eq 5 σ hord)
    unfold Nat.ModEq at hmod
    rw [← card_fixedSet] at hmod ⊢
    generalize (fixedSet σ).card = f at *
    generalize ∑ a ∈ fixedSet σ, nbrIn G (fixedSet σ) a = A at *
    by_contra hcon
    rw [not_le] at hcon
    interval_cases f <;> omega

/-- The fixed-point cutoff for order 5. -/
theorem phi_le_of_orderOf_eq_five (hG : IsSRG88 G) : phi σ ≤ 33 :=
  phi_le_thirty_three hG σ (exists_moved σ Nat.prime_five hord)

end Five

end SRG88O5O11
