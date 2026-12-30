import IntegralLattices.DThreeArmReindex

/-!
`HasModel.dShape_root_count`: a lattice whose Gram model is the Cartan matrix of the diagram with
three arms of lengths `1, 1, k` (the diagram `D_{k+3}`) has `2 (k+3)(k+2)` roots.
-/

namespace IntegralLattices.DThreeArm

open LinearMap (BilinForm)
open IntegralGramCoordinates IntegralLatticeRoots ThreeArmCartan

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}

/-- A lattice with the three-arm Gram model with two short arms has exactly
`2m(m-1)` roots, `m = k+3` the number of vertices. -/
theorem HasModel.dShape_root_count (len : Fin 3 → ℕ) (r₀ : Fin 3)
    (hD : ∀ r, r ≠ r₀ → len r = 1) (hk : 0 < len r₀) (h : HasModel B L (matrix len)) :
    Nat.card (Root B L) = 2 * (len r₀ + 3) * (len r₀ + 2) := by
  obtain ⟨e⟩ := h.root_equiv
  rw [← Nat.card_congr e, code_card_eq_dCartan len r₀ hD hk,
    DSimpleRoots.dCartan_code_count (len r₀ + 3) (by omega)]
  rw [show len r₀ + 3 - 1 = len r₀ + 2 by omega]

end IntegralLattices.DThreeArm

