import IntegralLattices.EvenUnimodular
import IntegralLattices.IntegralLatticeRootFinite

/-!
`PositiveEvenUnimodular.finite_roots`: a positive definite even unimodular lattice has finitely many
vectors of norm 2.
-/

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

theorem PositiveEvenUnimodular.finite_roots {B : BilinForm ℚ E}
    {L : Submodule ℤ E} {n : ℕ} (h : PositiveEvenUnimodular B L n) :
    Finite (Root B L) :=
  IntegralLatticeRoots.finite_roots B L h.2.1 h.2.2.1 h.integral h.1

end IntegralLattices.EvenUnimodular
