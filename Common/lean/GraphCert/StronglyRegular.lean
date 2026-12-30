import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Transport of strong regularity; common and fixed neighbours

The parameter tuple in `SimpleGraph.IsSRGWith` is invariant under graph
isomorphism (`isSRGWith_of_iso`).

Isomorphic graphs also have equally many automorphisms (`card_aut_congr`).  So a number which divides
no `|Aut H|` for the strongly regular graphs `H` on `Fin n` divides no `|Aut G|` for those on any type
with `n` vertices (`not_dvd_card_aut_of_fin`).  The proofs of SRG88O5O11 work on `Fin 88`;
this lemma gives its main theorems for every finite vertex type.

Two distinct vertices have at most `max λ μ` common neighbours
(`card_commonNeighbors_le_max`); so a vertex moved by an automorphism has at most `max λ μ`
fixed neighbours, which are common neighbours of the vertex and its image
(`card_fixed_neighbors_le`).  SRG88O5O11 uses the second for the fixed vertices of an
automorphism of prime order.
-/

namespace GraphCert

open SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Strong regularity, with all four parameters unchanged, is invariant under
graph isomorphism. -/
theorem isSRGWith_of_iso (e : G ≃g H) {n k l mu : Nat}
    (hG : G.IsSRGWith n k l mu) : H.IsSRGWith n k l mu := by
  have hcn : forall u w : W, Fintype.card (H.commonNeighbors u w) =
      Fintype.card (G.commonNeighbors (e.symm u) (e.symm w)) := by
    intro u w
    refine Fintype.card_congr (Equiv.subtypeEquiv e.symm.toEquiv fun z => ?_)
    simp only [SimpleGraph.mem_commonNeighbors]
    exact and_congr e.symm.map_adj_iff.symm e.symm.map_adj_iff.symm
  refine ⟨e.card_eq.symm.trans hG.card, fun w => ?_, fun u w h => ?_,
    fun u w hne h => ?_⟩
  · rw [← SimpleGraph.card_neighborSet_eq_degree,
      Fintype.card_congr (e.symm.mapNeighborSet w),
      SimpleGraph.card_neighborSet_eq_degree]
    exact hG.regular _
  · rw [hcn]
    exact hG.of_adj _ _ (e.symm.map_adj_iff.mpr h)
  · rw [hcn]
    exact hG.of_not_adj (fun hc => hne (e.symm.toEquiv.injective hc))
      (fun hc => h (e.symm.map_adj_iff.mp hc))

omit [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- Isomorphic graphs have equally many automorphisms: conjugation by the isomorphism is a bijection. -/
theorem card_aut_congr (e : G ≃g H) : Nat.card (G ≃g G) = Nat.card (H ≃g H) :=
  Nat.card_congr
    { toFun := fun s => (e.symm.trans s).trans e
      invFun := fun s => (e.trans s).trans e.symm
      left_inv := fun s => by ext v; simp
      right_inv := fun s => by ext v; simp }

/-- If `p` does not divide the order of the automorphism group of any strongly regular graph on `Fin n` with
parameters `(n, k, l, mu)`, then the same holds for the graphs with these parameters on every finite vertex type. -/
theorem not_dvd_card_aut_of_fin {n k l mu p : Nat}
    (h : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.IsSRGWith n k l mu → ¬ p ∣ Nat.card (H ≃g H))
    (hG : G.IsSRGWith n k l mu) : ¬ p ∣ Nat.card (G ≃g G) := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hG.card
  let i : G ≃g G.comap e.symm.toEmbedding := (SimpleGraph.Iso.comap e.symm G).symm
  rw [card_aut_congr i]
  exact h _ (isSRGWith_of_iso i hG)

/-- Two distinct vertices have at most `max λ μ` common neighbours. -/
theorem card_commonNeighbors_le_max {n k l mu : Nat} (hG : G.IsSRGWith n k l mu) {v w : V}
    (h : v ≠ w) : Fintype.card (G.commonNeighbors v w) ≤ max l mu := by
  by_cases hadj : G.Adj v w
  · rw [hG.of_adj v w hadj]; exact le_max_left _ _
  · rw [hG.of_not_adj h hadj]; exact le_max_right _ _

/-- A vertex moved by an automorphism has at most `max λ μ` fixed neighbours: they are common
neighbours of the vertex and its image. -/
theorem card_fixed_neighbors_le [DecidableEq V] {n k l mu : Nat} (hG : G.IsSRGWith n k l mu)
    (σ : G ≃g G) {v : V} (hv : σ v ≠ v) :
    ((G.neighborFinset v).filter fun w => σ w = w).card ≤ max l mu := by
  have hsub : ((G.neighborFinset v).filter fun w => σ w = w) ⊆
      (G.commonNeighbors v (σ v)).toFinset := by
    intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    have hσadj : G.Adj (σ v) w := by
      have := σ.map_adj_iff.mpr hw.1
      rwa [hw.2] at this
    simpa [SimpleGraph.mem_commonNeighbors] using ⟨hw.1, hσadj⟩
  exact (Finset.card_le_card hsub).trans
    ((Set.toFinset_card _).trans_le (card_commonNeighbors_le_max hG (Ne.symm hv)))

end GraphCert
