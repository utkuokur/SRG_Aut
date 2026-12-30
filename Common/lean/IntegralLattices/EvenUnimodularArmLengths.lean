import IntegralLattices.EvenUnimodularBranching
import IntegralLattices.ThreeArmDiagram

/-!
The arm lengths at a vertex of degree three in the diagram of simple roots of a positive integral
lattice are those of `D_m`, `E6`, `E7` or `E8` (`dynkin_arm_lengths_restricted`; for a positive
definite even unimodular lattice: `PositiveEvenUnimodular.arm_restricted_diagram_exists`).
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

theorem dynkin_arm_lengths_restricted
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base) :
    ThreeArmCartan.ArmLengthsRestricted (dynkinDiagram B L hsym hpos hint b) := by
  classical
  apply ThreeArmCartan.armLengthsRestricted_of_posDef
  unfold dynkinDiagram
  have h := cartan_posDef B L hsym hpos hint b
  rw [← SimplyLacedDiagram.diagram_cartan_eq _ (cartan_symm B L hsym hpos hint b)
    (cartan_diagonal B L hsym hpos hint b) (cartan_off_diagonal B L hsym hpos hint b)] at h
  exact h

end IntegralLattices.IntegralLatticeRoots

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open IntegralLatticeRoots

theorem PositiveEvenUnimodular.arm_restricted_diagram_exists
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}
    (h : PositiveEvenUnimodular B L n) :
    letI := h.finite_roots
    ∃ b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base,
      b.support.card ≤ n ∧
      ThreeArmCartan.ArmLengthsRestricted (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b) := by
  let := h.finite_roots
  obtain ⟨b, hb, _⟩ := h.single_branch_diagram_exists
  exact ⟨b, hb, dynkin_arm_lengths_restricted _ _ _ _ _ b⟩

end IntegralLattices.EvenUnimodular
