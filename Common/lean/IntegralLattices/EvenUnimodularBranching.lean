import IntegralLattices.EvenUnimodularDiagram
import IntegralLattices.RootDiagramBranching

/-!
`PositiveEvenUnimodular.single_branch_diagram_exists`: in the diagram of simple roots of a positive
definite even unimodular lattice, every component has at most one vertex of degree three.
-/

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

theorem PositiveEvenUnimodular.single_branch_diagram_exists {B : BilinForm ℚ E}
    {L : Submodule ℤ E} {n : ℕ} (h : PositiveEvenUnimodular B L n) :
    letI := h.finite_roots
    ∃ b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base,
      b.support.card ≤ n ∧
      (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).IsAcyclic ∧
      (∀ i, (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).degree i ≤ 3) ∧
      ∀ c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent,
        {v | v ∈ c.supp ∧ 3 ≤ (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).degree v}.Subsingleton := by
  let := h.finite_roots
  obtain ⟨b, hb, ha, hd⟩ := h.root_diagram_exists
  exact ⟨b, hb, ha, hd, dynkin_component_branching_subsingleton _ _ _ _ _ b⟩

end IntegralLattices.EvenUnimodular
