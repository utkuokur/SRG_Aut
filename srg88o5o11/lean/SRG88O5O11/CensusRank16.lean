import SRG88O5O11.CensusGlue
import IntegralLattices.Rank16Identification
import IntegralLattices.EvenUnimodularGramModels
import IntegralLattices.Rank16RootCount

/-!
# The census lattice inside `E₈ ⊕ E₈` or `D₁₆⁺`

`identify16`: every positive definite even unimodular lattice of rank 16 is the orthogonal sum of two
`E₈` model sublattices, or a rational isometry carries it onto `D₁₆⁺` or its mirror image.  This is
`IntegralLattices.Rank16Identification.identify` with its hypotheses discharged in general (a base of the
root system with at most 16 simple roots, `PositiveEvenUnimodular.root_gram_models`; 480 roots by
the theta series, `Rank16RootCount.root_count`).

`Census.identification`: for an automorphism `σ` of order 5 and a maximal even overlattice `M` of the
census lattice without elements of order 5 in its discriminant group, the glued lattice of
`Census.exists_unimodular` is of one of these two kinds.  It contains `M × 0` and
`0 × (E₆ ⊕ A₁)`.
-/

namespace SRG88O5O11

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots
  IntegralLattices.IntegralGramCoordinates IntegralLattices.ThreeArmCartan
  IntegralLattices.DSimpleRoots IntegralLattices.D16Overlattice IntegralLattices.LatticeProduct

/-- **Positive definite even unimodular lattices of rank 16**: `E₈ ⊕ E₈` or `D₁₆⁺`. -/
theorem identify16 {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}
    {Λ : Submodule ℤ E} (hΛ : PositiveEvenUnimodular B Λ 16) :
    (∃ R₁ R₂ : Submodule ℤ E, R₁ ≤ Λ ∧ R₂ ≤ Λ ∧ Λ = R₁ ⊔ R₂ ∧
      HasModel B Λ (Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4]))) ∨
    (∃ R : Submodule ℤ E, R ≤ Λ ∧ HasModel B R (dCartan 16) ∧
      ∃ φ : E ≃ₗ[ℚ] RootLatticeD.E 16,
        (∀ x y, RootLatticeD.dotForm 16 (φ x) (φ y) = B x y) ∧
        (∀ x, x ∈ R ↔ φ x ∈ RootLatticeD.dLattice 16) ∧
        (Λ.map (zmap φ) = d16plus ∨
          Λ.map (zmap φ) = d16minus)) := by
  let := hΛ.finite_roots
  obtain ⟨b, h16, -, -⟩ := hΛ.root_gram_models
  exact Rank16Identification.identify hΛ b
    (hasRank16Shape_of_480 _ Λ _ _ _ b hΛ.2.2.2.1 h16 (Rank16RootCount.root_count hΛ))

namespace Census

open IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **The census lattice lies in `E₈ ⊕ E₈` or in `D₁₆⁺`**, orthogonal to a copy of `E₆ ⊕ A₁`. -/
theorem identification (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) :
    ∃ Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ)),
      PositiveEvenUnimodular (prodForm (form σ) ComplementE6A1.form) Λ 16 ∧
      (∀ x ∈ M, ((x, 0) : Space σ × (Fin 7 → ℚ)) ∈ Λ) ∧
      (∀ y ∈ ComplementE6A1.lattice, ((0, y) : Space σ × (Fin 7 → ℚ)) ∈ Λ) ∧
      ((∃ R₁ R₂ : Submodule ℤ (Space σ × (Fin 7 → ℚ)), R₁ ≤ Λ ∧ R₂ ≤ Λ ∧ Λ = R₁ ⊔ R₂ ∧
          HasModel (prodForm (form σ) ComplementE6A1.form) Λ
            (Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4]))) ∨
        (∃ R : Submodule ℤ (Space σ × (Fin 7 → ℚ)), R ≤ Λ ∧
          HasModel (prodForm (form σ) ComplementE6A1.form) R (dCartan 16) ∧
          ∃ φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] RootLatticeD.E 16,
            (∀ x y, RootLatticeD.dotForm 16 (φ x) (φ y) =
              prodForm (form σ) ComplementE6A1.form x y) ∧
            (∀ x, x ∈ R ↔ φ x ∈ RootLatticeD.dLattice 16) ∧
            (Λ.map (zmap φ) = d16plus ∨
              Λ.map (zmap φ) = d16minus))) := by
  obtain ⟨Λ, hΛ, h1, h2⟩ := exists_unimodular hG σ hord M hM hmax h5
  exact ⟨Λ, hΛ, h1, h2, identify16 hΛ⟩

end Census

end SRG88O5O11
