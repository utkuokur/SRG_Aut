import SRG88O5O11.CensusGenus
import IntegralLattices.GluedUnimodular
import SRG88O5O11.ComplementE6A1

/-!
# The census lattice inside an even unimodular lattice of rank 16

Let `σ` be an automorphism of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)`
and `M` a maximal even overlattice of its census lattice whose discriminant group has no element of
order 5.  Then the discriminant form of `M` is `x²/12` on `ℤ/6` (`Census.disc_realizes_or_five`), the
opposite of the form of `E₆ ⊕ A₁` (`ComplementE6A1.oppositeRealizes`), and gluing along the
discriminant groups (`IntegralLattices.SelfDualOverlattice.realizes_opposite_glue`) gives

`Census.exists_unimodular`: **a positive definite even unimodular lattice `Λ` of rank 16 in
`Space σ × ℚ⁷` that contains `M × 0` and `0 × (E₆ ⊕ A₁)`.**

So `M` is the orthogonal complement of a copy of `E₆ ⊕ A₁` in `E₈ ⊕ E₈` or `D₁₆⁺`
(`Census.identification` in `CensusRank16`); the placements of `E₆ ⊕ A₁` give `A₂ ⊕ E₇` and
`E₈ ⊕ ⟨6⟩` (`CensusPlacement`).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup
  IntegralLattices.DiscriminantQuadratic IntegralLattices.SelfDualOverlattice
  IntegralLattices.EvenUnimodular IntegralLattices.LatticeProduct IntegralLattices.RootLatticeFinite
  IntegralLattices.DiscriminantNondegenerate

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

theorem form_posDef (σ : G ≃g G) : (form σ).toQuadraticMap.PosDef := fun x hx => form_pos σ x hx

/-- **The census lattice in an even unimodular lattice of rank 16.** -/
theorem exists_unimodular (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) :
    ∃ Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ)),
      PositiveEvenUnimodular (prodForm (form σ) ComplementE6A1.form) Λ 16 ∧
      (∀ x ∈ M, ((x, 0) : Space σ × (Fin 7 → ℚ)) ∈ Λ) ∧
      (∀ y ∈ ComplementE6A1.lattice, ((0, y) : Space σ × (Fin 7 → ℚ)) ∈ Λ) := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  obtain ⟨a, ha⟩ := exists_fixed hG σ hord
  have hdual : ∀ x ∈ (form σ).dualSubmodule (lattice σ), ((360 : ℕ) : ℤ) • x ∈ lattice σ := by
    exact_mod_cast lattice_dual hG σ hσ5 a ha
  have hfg : M.FG := overlattice_fg (form σ) (lattice σ) 360 hdual (lattice_fg σ) M hM.1
    hM.2.1
  have hspan : Submodule.span ℚ (M : Set (Space σ)) = ⊤ :=
    overlattice_span (lattice σ) (lattice_spans σ) M hM.1
  have hreal := (disc_realizes_or_five hG σ hord M hM hmax).resolve_left h5
  have hKnd : ComplementE6A1.form.Nondegenerate :=
    LatticeDoubleDual.nondegenerate_of_posDef _ ComplementE6A1.form_posDef
  have hnd := pairing_nondegenerate ComplementE6A1.form ComplementE6A1.form_isSymm
    ComplementE6A1.lattice ComplementE6A1.lattice_even hKnd ComplementE6A1.lattice_isLattice.fg
    ComplementE6A1.lattice_isLattice.span_eq_top
  obtain ⟨Λ, hΛ⟩ := realizes_opposite_glue (form σ) ComplementE6A1.form M ComplementE6A1.lattice
    (form_symm σ) ComplementE6A1.form_isSymm hM.2.2 ComplementE6A1.lattice_even DiscSix.sixNorm
    hreal ComplementE6A1.oppositeRealizes hM.2.1 ComplementE6A1.lattice_integral hnd
  have hdim : Module.finrank ℚ (Space σ × (Fin 7 → ℚ)) = 16 := by
    rw [Module.finrank_prod, finrank_space hG σ hord, Module.finrank_fin_fun]
  refine ⟨Λ, ?_, ?_, ?_⟩
  · exact GluedUnimodular.positiveEvenUnimodular_of_glue (form σ) ComplementE6A1.form M ComplementE6A1.lattice
      (form_symm σ) ComplementE6A1.form_isSymm (form_posDef σ) ComplementE6A1.form_posDef Λ hΛ
      (GluedUnimodular.prod_isFullLattice
        { toIsLattice := Submodule.IsLattice.of_fg ℚ hfg, span_eq_top := hspan } ComplementE6A1.lattice_isLattice)
      hΛ.1 hdim
  · intro x hx
    exact hΛ.1 (Submodule.mem_prod.mpr ⟨hx, ComplementE6A1.lattice.zero_mem⟩)
  · intro y hy
    exact hΛ.1 (Submodule.mem_prod.mpr ⟨M.zero_mem, hy⟩)

end SRG88O5O11.Census
