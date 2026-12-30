import SRG88O5O11.FixedPoints
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# No clique of size five

A strongly regular graph with parameters `(88, 27, 6, 9)` has no clique of size 5 (Efimov and
Makhnev 2012, Lemma 3 (2)).  For a clique `C` of size 5 let `a x` be the number of neighbours of
`x` in `C`.  Counting edges and paths of length 2,

  `Σ_x a x = 5 · 27 = 135`,   `Σ_x (a x)² = 5 · (27 + 4 · 6) = 255`,

and `a x = 4` on `C`; so over the 83 vertices outside `C` the sums are 115 and 175, and
`Σ ((a x)² + 2 − 3 a x) = 175 + 166 − 345 < 0`, although every term `(a − 1)(a − 2)` is
non-negative.

Consequence for an automorphism `σ` of order 5: the orbit of a moved vertex is not a clique, that
is, no moved vertex is adjacent to both its image under `σ` and under `σ²`
(`not_adj_and_adj_of_orderOf_eq_five`).  So the connection set of an orbit has at most two
elements: the diagonal entries of the orbit matrix are 0 or 2.
-/

namespace SRG88O5O11

open Finset

section Clique

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of neighbours of `x` in `C`. -/
def nbrIn (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (x : V) : ℕ :=
  ∑ c ∈ C, if G.Adj x c then 1 else 0

omit [DecidableEq V] in
theorem sum_nbrIn (C : Finset V) : ∑ x, nbrIn G C x = ∑ c ∈ C, G.degree c := by
  unfold nbrIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp [G.adj_comm]

omit [DecidableEq V] in
theorem sum_nbrIn_sq (C : Finset V) :
    ∑ x, nbrIn G C x * nbrIn G C x =
      ∑ c ∈ C, ∑ c' ∈ C, (univ.filter fun x => G.Adj x c ∧ G.Adj x c').card := by
  unfold nbrIn
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : G.Adj x c <;> by_cases h2 : G.Adj x c' <;> simp [h1, h2]

omit [DecidableEq V] in
theorem card_filter_adj_adj {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) {c c' : V}
    (h : G.Adj c c') : (univ.filter fun x => G.Adj x c ∧ G.Adj x c').card = ℓ := by
  rw [← hG.of_adj c c' h, ← Set.toFinset_card]
  congr 1
  ext x
  simp [SimpleGraph.mem_commonNeighbors, G.adj_comm]

omit [DecidableEq V] in
theorem card_filter_adj_self {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (c : V) :
    (univ.filter fun x => G.Adj x c ∧ G.Adj x c).card = k := by
  rw [← hG.regular c, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp [G.adj_comm]

omit [DecidableEq V] in
/-- **No clique of size 5.** -/
theorem not_isNClique_five (hG : G.IsSRGWith 88 27 6 9) (C : Finset V) : ¬G.IsNClique 5 C := by
  classical
  rintro ⟨hcl, hcard⟩
  have hdeg : ∑ c ∈ C, G.degree c = 135 := by
    rw [Finset.sum_congr rfl fun c _ => hG.regular c, Finset.sum_const, hcard]
    rfl
  have h1 : ∑ x, nbrIn G C x = 135 := (sum_nbrIn C).trans hdeg
  have hin : ∀ c ∈ C,
      ∑ c' ∈ C, (univ.filter fun x => G.Adj x c ∧ G.Adj x c').card = 27 + 4 * 6 := by
    intro c hc
    rw [← Finset.add_sum_erase C _ hc, card_filter_adj_self hG c]
    congr 1
    rw [Finset.sum_congr rfl fun c' hc' => card_filter_adj_adj hG
      (hcl hc (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc').symm),
      Finset.sum_const, Finset.card_erase_of_mem hc, hcard]
    rfl
  have h2 : ∑ x, nbrIn G C x * nbrIn G C x = 255 := by
    rw [sum_nbrIn_sq, Finset.sum_congr rfl hin, Finset.sum_const, hcard]
    rfl
  have h4 : ∀ x ∈ C, nbrIn G C x = 4 := by
    intro x hx
    unfold nbrIn
    rw [← Finset.card_filter]
    have herase : C.filter (fun c => G.Adj x c) = C.erase x := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hc, hadj⟩
        exact ⟨fun h => G.irrefl (h ▸ hadj), hc⟩
      · rintro ⟨hne, hc⟩
        exact ⟨hc, hcl hx hc (Ne.symm hne)⟩
    rw [herase, Finset.card_erase_of_mem hx, hcard]
  have s1 := Finset.sum_add_sum_compl C fun x => nbrIn G C x
  have s2 := Finset.sum_add_sum_compl C fun x => nbrIn G C x * nbrIn G C x
  rw [h1, Finset.sum_congr rfl h4, Finset.sum_const, hcard] at s1
  rw [h2, Finset.sum_congr rfl fun x hx => by rw [h4 x hx], Finset.sum_const, hcard] at s2
  have hcompl : Cᶜ.card = 83 := by
    rw [Finset.card_compl, hG.card, hcard]
  have hpt : ∀ x ∈ Cᶜ, 3 * nbrIn G C x ≤ nbrIn G C x * nbrIn G C x + 2 := by
    intro x _
    generalize nbrIn G C x = a
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a <;> simp
    · nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hcompl] at hsum
  simp only [smul_eq_mul] at s1 s2 hsum
  omega

end Clique

section OrderFive

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **Order 5: an orbit is not a clique.**  No moved vertex is adjacent to both its image under
`σ` and its image under `σ²`. -/
theorem not_adj_and_adj_of_orderOf_eq_five (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    {x : Fin 88} (hx : σ x ≠ x) : ¬(G.Adj x (σ x) ∧ G.Adj x ((σ ^ 2) x)) := by
  rintro ⟨h1, h2⟩
  have hpow : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  have comp : ∀ a b : ℕ, (σ ^ a) ((σ ^ b) x) = (σ ^ (a + b)) x := by
    intro a b
    rw [pow_add, RelIso.coe_mul, Function.comp_apply]
  have h1' : G.Adj x ((σ ^ 1) x) := by rwa [pow_one]
  have h3 : G.Adj x ((σ ^ 3) x) := by
    have h := ((σ ^ 3).map_rel_iff (a := x) (b := (σ ^ 2) x)).2 h2
    rw [comp, hpow, RelIso.one_apply] at h
    exact h.symm
  have h4 : G.Adj x ((σ ^ 4) x) := by
    have h := ((σ ^ 4).map_rel_iff (a := x) (b := (σ ^ 1) x)).2 h1'
    rw [comp, hpow, RelIso.one_apply] at h
    exact h.symm
  have hd : ∀ d : ℕ, 0 < d → d < 5 → G.Adj x ((σ ^ d) x) := by
    intro d h0 h5
    interval_cases d
    · exact h1'
    · exact h2
    · exact h3
    · exact h4
  have hlt : ∀ i j : ℕ, i < j → j < 5 → G.Adj ((σ ^ i) x) ((σ ^ j) x) := by
    intro i j hij hj
    have h := ((σ ^ i).map_rel_iff (a := x) (b := (σ ^ (j - i)) x)).2 (hd (j - i) (by omega) (by omega))
    rw [comp] at h
    have e : i + (j - i) = j := by omega
    rwa [e] at h
  refine not_isNClique_five hG (orb σ 5 x) ⟨?_, card_orb σ Nat.prime_five hord hx⟩
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  rw [Finset.mem_range] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact hlt i j h hj
  · exact absurd (by rw [h]) huv
  · exact (hlt j i h hi).symm

end OrderFive

end SRG88O5O11
