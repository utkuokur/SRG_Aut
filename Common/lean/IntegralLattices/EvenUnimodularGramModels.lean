import IntegralLattices.RootComponentGram

/-!
`PositiveEvenUnimodular.root_gram_models`: for a positive definite even unimodular lattice, the
simple roots of every component of the root diagram are an integral basis of the lattice they
generate, with the Cartan matrix of the component as Gram matrix.
-/

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots

theorem PositiveEvenUnimodular.root_gram_models
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}
    (h : PositiveEvenUnimodular B L n) :
    letI := h.finite_roots
    ∃ b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base,
      b.support.card ≤ n ∧
      IntegralGramCoordinates.HasModel B (rootLattice B L)
        (b.cartanMatrix.map (Int.cast : ℤ → ℚ)) ∧
      ∀ c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent,
        HasComponentGramModel B L h.2.1 h.2.2.1 h.integral b c := by
  let := h.finite_roots
  obtain ⟨b, hb, _⟩ := h.covered_diagram_exists
  exact ⟨b, hb, rootLattice_hasModel _ _ _ _ _ b, component_gram_model _ _ _ _ _ b⟩

end IntegralLattices.EvenUnimodular
