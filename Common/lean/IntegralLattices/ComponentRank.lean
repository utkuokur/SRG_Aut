import IntegralLattices.RootComponentGram

/-! Ranks of the root-diagram components. A path component has `n+1`
vertices, a three-arm component has `len 0 + len 1 + len 2 + 1`, and the
component ranks sum to the number of simple roots. Combined with the
component Gram models this fixes the rank of every component lattice. -/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open scoped BigOperators

theorem card_threeArmVertex (len : Fin 3 → ℕ) :
    Fintype.card (ThreeArmCartan.Vertex len) = len 0 + len 1 + len 2 + 1 := by
  simp [ThreeArmCartan.Vertex, Fin.sum_univ_three]

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

/-- Each component is a path or a three-arm diagram, with its vertex count and Gram model. -/
theorem component_rank_model (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    (∃ n : ℕ, Nat.card c = n + 1 ∧
      IntegralGramCoordinates.HasModel B (componentLattice B L hsym hpos hint b c)
        (PathCartanHarmonic.pathCartan (n+1))) ∨
    (∃ len : Fin 3 → ℕ, (∀ r, 0 < len r) ∧
      PositiveDiagramCover.AllowedUnordered (len 0) (len 1) (len 2) ∧
      Nat.card c = len 0 + len 1 + len 2 + 1 ∧
      IntegralGramCoordinates.HasModel B (componentLattice B L hsym hpos hint b c)
        (ThreeArmCartan.matrix len)) := by
  classical
  rcases dynkin_component_hasModel B L hsym hpos hint b c with ⟨n, ⟨e⟩⟩ | ⟨len, hlen, ha, ⟨e⟩⟩
  · refine Or.inl ⟨n, ?_, ?_⟩
    · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
    · simpa only [PositiveGraphCartan.path_cartan] using
        component_hasModel_of_iso B L hsym hpos hint b c _ e
  · refine Or.inr ⟨len, hlen, ha, ?_, ?_⟩
    · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_threeArmVertex]
    · simpa only [ThreeArmCartan.graph_cartan] using
        component_hasModel_of_iso B L hsym hpos hint b c _ e

/-- The component supports partition the simple roots. -/
theorem sum_component_card [Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent] :
    ∑ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent, Nat.card c =
      b.support.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset b.support))
    (t := (Finset.univ : Finset (dynkinDiagram B L hsym hpos hint b).ConnectedComponent))
    (f := (dynkinDiagram B L hsym hpos hint b).connectedComponentMk)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_coe] at h
  rw [h]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

end IntegralLattices.IntegralLatticeRoots
