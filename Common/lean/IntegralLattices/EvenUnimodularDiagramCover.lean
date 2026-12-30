import IntegralLattices.EvenUnimodularArmLengths
import IntegralLattices.PositiveDiagramCover

/-!
Every connected component of the diagram of simple roots of a positive integral lattice is a path or
a diagram with three arms of allowed lengths (`dynkin_component_hasModel`; for a positive definite
even unimodular lattice: `PositiveEvenUnimodular.covered_diagram_exists`).
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

theorem dynkin_component_hasModel
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    PositiveDiagramCover.HasModel c.toSimpleGraph := by
  classical
  apply PositiveDiagramCover.component_hasModel
  unfold dynkinDiagram
  have h := cartan_posDef B L hsym hpos hint b
  rw [← SimplyLacedDiagram.diagram_cartan_eq _ (cartan_symm B L hsym hpos hint b)
    (cartan_diagonal B L hsym hpos hint b) (cartan_off_diagonal B L hsym hpos hint b)] at h
  exact h

end IntegralLattices.IntegralLatticeRoots

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots

theorem PositiveEvenUnimodular.covered_diagram_exists
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}
    (h : PositiveEvenUnimodular B L n) :
    letI := h.finite_roots
    ∃ b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base,
      b.support.card ≤ n ∧
      ∀ c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent,
        PositiveDiagramCover.HasModel c.toSimpleGraph := by
  let := h.finite_roots
  obtain ⟨b, hb, _⟩ := h.arm_restricted_diagram_exists
  exact ⟨b, hb, dynkin_component_hasModel _ _ _ _ _ b⟩

end IntegralLattices.EvenUnimodular
