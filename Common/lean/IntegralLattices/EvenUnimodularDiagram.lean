import IntegralLattices.EvenUnimodularCartan
import IntegralLattices.SimplyLacedDiagram

/-!
`PositiveEvenUnimodular.root_diagram_exists`: the diagram of simple roots of a positive definite
even unimodular lattice of rank `n` is a forest of maximum degree three on at most `n` vertices.
-/

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

theorem PositiveEvenUnimodular.root_diagram_exists {B : BilinForm ℚ E}
    {L : Submodule ℤ E} {n : ℕ} (h : PositiveEvenUnimodular B L n) :
    letI := h.finite_roots
    ∃ b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base,
      b.support.card ≤ n ∧
      (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).IsAcyclic ∧
      ∀ i, (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).degree i ≤ 3 := by
  let := h.finite_roots
  obtain ⟨b, hb, _⟩ := h.root_base_exists
  exact ⟨b, hb, dynkin_isAcyclic _ _ _ _ _ b, dynkin_degree_le_three _ _ _ _ _ b⟩

end IntegralLattices.EvenUnimodular
