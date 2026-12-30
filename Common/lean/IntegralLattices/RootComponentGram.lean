import IntegralLattices.EvenUnimodularDiagramCover
import IntegralLattices.IntegralRootCoordinates

/-! Exact integral Gram models for each root-diagram component.
These model the component-generated sublattices, not their saturations. -/

namespace IntegralLattices.PositiveGraphCartan

theorem embedding_cartan {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ↪g H) : (cartan H).submatrix e e = cartan G := by
  ext i j
  simp [cartan, Matrix.submatrix, SimpleGraph.adjMatrix_apply, Matrix.one_apply,
    e.injective.eq_iff, e.map_adj_iff]

theorem path_cartan (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    cartan (SimpleGraph.pathGraph n) = PathCartanHarmonic.pathCartan n := by
  ext i j
  simp only [cartan, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
    PathCartanHarmonic.pathCartan, smul_eq_mul]
  split_ifs <;> norm_num at * <;> omega

end IntegralLattices.PositiveGraphCartan

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

abbrev componentVector (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (i : c.supp) : E := simpleVector B L hsym hpos hint b i.val

def componentLattice (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    Submodule ℤ E := Submodule.span ℤ (Set.range (componentVector B L hsym hpos hint b c))

theorem componentVector_independent
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    LinearIndependent ℚ (componentVector B L hsym hpos hint b c) :=
  (simpleVector_independent B L hsym hpos hint b).comp _ Subtype.val_injective

theorem componentLattice_le
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    componentLattice B L hsym hpos hint b c ≤ rootLattice B L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span i.val.val.property

theorem simpleVector_pairing [DecidableEq b.support] (i j : b.support) :
    B (simpleVector B L hsym hpos hint b i) (simpleVector B L hsym hpos hint b j) =
      PositiveGraphCartan.cartan (dynkinDiagram B L hsym hpos hint b) i j := by
  unfold dynkinDiagram
  have h := SimplyLacedDiagram.diagram_cartan_eq _ (cartan_symm B L hsym hpos hint b)
    (cartan_diagonal B L hsym hpos hint b) (cartan_off_diagonal B L hsym hpos hint b)
  exact (cartan_eq_pairing B L hsym hpos hint b i j).symm.trans (congrFun (congrFun h i) j).symm

theorem componentVector_pairing
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    [DecidableEq b.support] [DecidableRel c.toSimpleGraph.Adj]
    (i j : c.supp) :
    B (componentVector B L hsym hpos hint b c i) (componentVector B L hsym hpos hint b c j) =
      PositiveGraphCartan.cartan c.toSimpleGraph i j := by
  rw [componentVector, componentVector, simpleVector_pairing]
  exact congrFun (congrFun (PositiveDiagramCover.component_cartan _ c) i) j

/-- Every graph isomorphism of a component induces integer Gram coordinates. -/
theorem component_hasModel_of_iso
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (e : H ≃g c.toSimpleGraph) :
    IntegralGramCoordinates.HasModel B (componentLattice B L hsym hpos hint b c)
      (PositiveGraphCartan.cartan H) := by
  classical
  let v := componentVector B L hsym hpos hint b c
  have hi := (componentVector_independent B L hsym hpos hint b c).comp e e.injective
  have hm := IntegralGramCoordinates.span_hasModel B (v ∘ e) hi
  rw [e.surjective.range_comp v] at hm
  have hg : (fun i j => B (v (e i)) (v (e j))) = PositiveGraphCartan.cartan H := by
    ext i j
    rw [componentVector_pairing]
    exact congrFun (congrFun (PositiveGraphCartan.embedding_cartan H c.toSimpleGraph
      e.toEmbedding) i) j
  simpa only [Function.comp_apply, hg] using! hm

/-- All possible component Gram matrices; the three arms are unordered. -/
def HasComponentGramModel (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) : Prop :=
  (∃ n : ℕ, IntegralGramCoordinates.HasModel B (componentLattice B L hsym hpos hint b c)
    (PathCartanHarmonic.pathCartan (n+1))) ∨
  ∃ len : Fin 3 → ℕ, (∀ r, 0 < len r) ∧
    PositiveDiagramCover.AllowedUnordered (len 0) (len 1) (len 2) ∧
    IntegralGramCoordinates.HasModel B (componentLattice B L hsym hpos hint b c)
      (ThreeArmCartan.matrix len)

theorem component_gram_model
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    HasComponentGramModel B L hsym hpos hint b c := by
  classical
  rcases dynkin_component_hasModel B L hsym hpos hint b c with
    ⟨n, ⟨e⟩⟩ | ⟨len, hlen, ha, ⟨e⟩⟩
  · refine Or.inl ⟨n, ?_⟩
    simpa only [PositiveGraphCartan.path_cartan] using
      component_hasModel_of_iso B L hsym hpos hint b c _ e
  · refine Or.inr ⟨len, hlen, ha, ?_⟩
    simpa only [ThreeArmCartan.graph_cartan] using
      component_hasModel_of_iso B L hsym hpos hint b c _ e

theorem distinct_component_vectors_orthogonal
    (c d : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) (hcd : c ≠ d)
    (i : c.supp) (j : d.supp) :
    B (componentVector B L hsym hpos hint b c i) (componentVector B L hsym hpos hint b d j) = 0 := by
  classical
  have hc := (SimpleGraph.ConnectedComponent.mem_supp_iff c i.val).mp i.property
  have hd := (SimpleGraph.ConnectedComponent.mem_supp_iff d j.val).mp j.property
  have hij : i.val ≠ j.val := by
    intro he
    exact hcd (hc.symm.trans ((congrArg _ he).trans hd))
  have hn : ¬ (dynkinDiagram B L hsym hpos hint b).Adj i.val j.val := by
    intro ha
    exact hcd (hc.symm.trans
      ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ha).trans hd))
  rw [componentVector, componentVector, simpleVector_pairing]
  simp [PositiveGraphCartan.cartan, SimpleGraph.adjMatrix_apply, hij, hn]

theorem distinct_component_lattices_orthogonal
    (c d : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) (hcd : c ≠ d)
    {x y : E} (hx : x ∈ componentLattice B L hsym hpos hint b c)
    (hy : y ∈ componentLattice B L hsym hpos hint b d) : B x y = 0 := by
  classical
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    distinct_component_vectors_orthogonal B L hsym hpos hint b c d hcd,
    smul_zero, Finset.sum_const_zero]

/-- The component sublattices together generate every root, integrally. -/
theorem rootLattice_eq_iSup_components : rootLattice B L =
    ⨆ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent,
      componentLattice B L hsym hpos hint b c := by
  apply le_antisymm
  · rw [← span_simple_eq_rootLattice B L hsym hpos hint b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (le_iSup (componentLattice B L hsym hpos hint b)
      ((dynkinDiagram B L hsym hpos hint b).connectedComponentMk i))
    exact Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩
  · exact iSup_le (componentLattice_le B L hsym hpos hint b)

end IntegralLattices.IntegralLatticeRoots
