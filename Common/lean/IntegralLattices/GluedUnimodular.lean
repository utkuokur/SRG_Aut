import IntegralLattices.EvenUnimodular
import IntegralLattices.RootLatticeFinite
import IntegralLattices.SelfDualOverlattice

/-!
# Gluing two positive lattices into an even unimodular one

An even self-dual overlattice `Λ` of `L₁ × L₂` (`SelfDualOverlattice.IsEvenSelfDualOver`, as
`SelfDualOverlattice.realizes_opposite_glue` produces it) for two positive definite forms is a positive
even unimodular lattice of the total rank, as soon as it contains a full lattice of `E₁ × E₂`
(`positiveEvenUnimodular_of_glue`; `prod_isFullLattice` gives one when `L₁` and `L₂` are full).
SRG88O5O11 glues the lattice of an automorphism to its complement in this way.
-/

namespace IntegralLattices.GluedUnimodular

open LinearMap (BilinForm)
open RootLatticeFinite SelfDualOverlattice EvenUnimodular LatticeProduct

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]

/-- The product of two full lattices is a full lattice. -/
theorem prod_isFullLattice {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    (h₁ : Submodule.IsFullLattice ℚ L₁) (h₂ : Submodule.IsFullLattice ℚ L₂) :
    Submodule.IsFullLattice ℚ (L₁.prod L₂) :=
  { toIsLattice := Submodule.IsLattice.of_fg ℚ (prod_fg _ _ h₁.fg h₂.fg),
    span_eq_top := prod_span _ _ h₁.span_eq_top h₂.span_eq_top }

/-- An even self-dual overlattice of `L₁ × L₂` which contains a full lattice is positive even unimodular
of the total rank. -/
theorem positiveEvenUnimodular_of_glue (B₁ : BilinForm ℚ E₁) (B₂ : BilinForm ℚ E₂)
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) (hsym₁ : B₁.IsSymm) (hsym₂ : B₂.IsSymm)
    (hpos₁ : B₁.toQuadraticMap.PosDef) (hpos₂ : B₂.toQuadraticMap.PosDef)
    (Λ : Submodule ℤ (E₁ × E₂)) (hΛ : IsEvenSelfDualOver B₁ B₂ L₁ L₂ Λ)
    {K : Submodule ℤ (E₁ × E₂)} (hK : Submodule.IsFullLattice ℚ K) (hKΛ : K ≤ Λ)
    {n : ℕ} (hn : Module.finrank ℚ (E₁ × E₂) = n) :
    PositiveEvenUnimodular (prodForm B₁ B₂) Λ n := by
  have hlat := selfDual_isLattice _ (prodForm_nondegenerate _ _
    (LatticeDoubleDual.nondegenerate_of_posDef B₁ hpos₁)
    (LatticeDoubleDual.nondegenerate_of_posDef B₂ hpos₂)) K Λ hK hKΛ hΛ.2.2.2
  exact ⟨hlat, prodForm_isSymm _ _ hsym₁ hsym₂, prodForm_posDef _ _ hpos₁ hpos₂, hΛ.2.2.1,
    hΛ.2.2.2, (integer_finrank Λ hlat).trans hn⟩

end IntegralLattices.GluedUnimodular
