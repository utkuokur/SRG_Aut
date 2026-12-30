import IntegralLattices.EvenUnimodularRoots
import IntegralLattices.IntegralLatticeCartan

/-!
`PositiveEvenUnimodular.root_base_exists`: the roots (vectors of norm 2) of a positive definite even
unimodular lattice of rank `n` have a base of at most `n` simple roots.
-/

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots LatticeDoubleDual

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

theorem PositiveEvenUnimodular.root_base_exists {B : BilinForm ℚ E}
    {L : Submodule ℤ E} {n : ℕ} (h : PositiveEvenUnimodular B L n) :
    letI := h.finite_roots
    ∃ b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base,
      b.support.card ≤ n ∧ b.cartanMatrix.IsSymm ∧
      (b.cartanMatrix.map (Int.cast : ℤ → ℚ)).PosDef ∧
      (∀ i : b.support, b.cartanMatrix i i = 2) ∧
      (∀ i j : b.support, i ≠ j → b.cartanMatrix i j = -1 ∨ b.cartanMatrix i j = 0) := by
  let := h.finite_roots
  obtain ⟨m, basis, _⟩ := exists_rational_basis L h.1.fg h.1.span_eq_top
  let := Module.Finite.of_basis basis
  obtain ⟨b⟩ := IntegralLatticeRoots.root_base_exists B L h.2.1 h.2.2.1 h.integral
  refine ⟨b, ?_, cartan_symm _ _ _ _ _ b, cartan_posDef _ _ _ _ _ b,
    cartan_diagonal _ _ _ _ _ b, cartan_off_diagonal _ _ _ _ _ b⟩
  calc b.support.card ≤ Module.finrank ℚ E := root_base_card_le_dim _ _ _ _ _ b
       _ = n := (integer_finrank L h.1).symm.trans h.2.2.2.2.2

end IntegralLattices.EvenUnimodular
