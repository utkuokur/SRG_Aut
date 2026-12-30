import SRG88O5O11.CensusGlue
import SRG88O5O11.CensusFivePart
import SRG88O5O11.ComplementA4A2

/-!
# The census lattice in the case of determinant 150

Let `σ` be an automorphism of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)` and
`M` a maximal even overlattice of its census lattice whose discriminant group has an element of order
5 (the other case is `Census.exists_unimodular`).

`Census.disc_realizes_150`: **the discriminant form of `M` is `norm150`** on `ℤ/6 × (ℤ/5)²`
(`DiscOneFifty.realizes`; the order is divisible by 25 by `Census.twentyfive_dvd_card_disc`).

`Census.exists_unimodular_150`: **`M` and `A₄ ⊕ A₂ ⊕ ⟨10⟩` glue to a positive definite even unimodular
lattice of rank 16** (`ComplementA4A2.oppositeRealizes`, `IntegralLattices.SelfDualOverlattice.realizes_opposite_glue`).

So `M` is the orthogonal complement of a copy of `A₄ ⊕ A₂ ⊕ ⟨10⟩` in `E₈ ⊕ E₈` or `D₁₆⁺`:
no classification of the genus of determinant 150 is needed.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup
  IntegralLattices.DiscriminantQuadratic IntegralLattices.DiscriminantNorm
  IntegralLattices.GaussCharacter IntegralLattices.PrimarySplit IntegralLattices.ElementaryModels
  IntegralLattices.EvenLatticeGaussTransfer IntegralLattices.QuadraticGaussReduction
  IntegralLattices.SelfDualOverlattice IntegralLattices.EvenUnimodular
  IntegralLattices.LatticeProduct IntegralLattices.RootLatticeFinite
  IntegralLattices.DiscriminantNondegenerate

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **The discriminant form of a maximal even overlattice of the census lattice with an element of
order 5**: the form `norm150` of determinant 150. -/
theorem disc_realizes_150 (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) :
    Realizes (quadratic (form σ) (form_symm σ) M hM.2.2) DiscOneFifty.norm150 := by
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
  have hfin : Finite (Disc (form σ) M) :=
    IntegralLattices.MaximalEvenEnlargement.discriminant_finite (form σ) (lattice σ) 360 hdual
      (lattice_fg σ) M hM.1
  have han := maximal_quadratic_anisotropic (form σ) (lattice σ) (form_symm σ) M hM hmax
  have h30 : ∀ q : Disc (form σ) M, (30 : ℤ) • q = 0 := by
    intro q
    apply han
    have h180 := twice_exponent_kills_value (quadratic (form σ) (form_symm σ) M hM.2.2) 90 q
      (ninety_smul hG σ hσ5 a ha M hM hmax q)
    rw [QuadraticMap.map_smul]
    have h : ((30 : ℤ) * 30) • quadratic (form σ) (form_symm σ) M hM.2.2 q =
        (5 : ℤ) • ((2 * 90 : ℤ) • quadratic (form σ) (form_symm σ) M hM.2.2 q) := by
      rw [smul_smul]
      norm_num
    rw [h, h180]
    exact smul_zero _
  let : Fintype (Disc (form σ) M) := Fintype.ofFinite _
  obtain ⟨q, hq0, hq5⟩ := h5
  have h25 := twentyfive_dvd_card_disc hG σ hord M hM q hq0 hq5
  rw [Nat.card_eq_fintype_card] at h25
  have hmil := milgram (form σ) (form_symm σ) (form_pos σ) M hfg hspan hM.2.1 hM.2.2
  rw [finrank_space hG σ hord] at hmil
  have h9 : zeta ^ 9 = zeta := by
    have h : zeta ^ 9 = zeta ^ 8 * zeta := by ring
    rw [h, zeta_eight, one_mul]
  rw [h9] at hmil
  unfold normalizedDiscriminant normalizedGauss at hmil
  have hcardpos : (0 : ℝ) < Fintype.card (Disc (form σ) M) := by
    exact_mod_cast Fintype.card_pos
  have hsqrt : (Real.sqrt (Fintype.card (Disc (form σ) M)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hcardpos).ne'
  have hg : gauss (quadratic (form σ) (form_symm σ) M hM.2.2) =
      zeta * (Real.sqrt (Fintype.card (Disc (form σ) M)) : ℂ) :=
    (div_eq_iff hsqrt).mp hmil
  exact DiscOneFifty.realizes (quadratic (form σ) (form_symm σ) M hM.2.2) han h30
    (twoClass hG σ hσ5 a ha M hM hmax) (twoClass_ne_zero hG σ hσ5 a ha M hM hmax)
    (two_smul_twoClass hG σ hσ5 a ha M hM hmax) (quadratic_twoClass hG σ hσ5 a ha M hM hmax)
    (eq_twoClass_of_two_smul hG σ hσ5 a ha M hM hmax) h25 hg

/-- **The census lattice in an even unimodular lattice of rank 16, determinant 150.** -/
theorem exists_unimodular_150 (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) :
    ∃ Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ)),
      PositiveEvenUnimodular (prodForm (form σ) ComplementA4A2.form) Λ 16 ∧
      (∀ x ∈ M, ((x, 0) : Space σ × (Fin 7 → ℚ)) ∈ Λ) ∧
      (∀ y ∈ ComplementA4A2.lattice, ((0, y) : Space σ × (Fin 7 → ℚ)) ∈ Λ) := by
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
  have hreal := disc_realizes_150 hG σ hord M hM hmax h5
  have hKnd : ComplementA4A2.form.Nondegenerate :=
    LatticeDoubleDual.nondegenerate_of_posDef _ ComplementA4A2.form_posDef
  have hnd := pairing_nondegenerate ComplementA4A2.form ComplementA4A2.form_isSymm
    ComplementA4A2.lattice ComplementA4A2.lattice_even hKnd ComplementA4A2.lattice_isLattice.fg
    ComplementA4A2.lattice_isLattice.span_eq_top
  obtain ⟨Λ, hΛ⟩ := realizes_opposite_glue (form σ) ComplementA4A2.form M ComplementA4A2.lattice
    (form_symm σ) ComplementA4A2.form_isSymm hM.2.2 ComplementA4A2.lattice_even
    DiscOneFifty.norm150 hreal ComplementA4A2.oppositeRealizes hM.2.1
    ComplementA4A2.lattice_integral hnd
  have hdim : Module.finrank ℚ (Space σ × (Fin 7 → ℚ)) = 16 := by
    rw [Module.finrank_prod, finrank_space hG σ hord, Module.finrank_fin_fun]
  refine ⟨Λ, ?_, ?_, ?_⟩
  · exact GluedUnimodular.positiveEvenUnimodular_of_glue (form σ) ComplementA4A2.form M ComplementA4A2.lattice
      (form_symm σ) ComplementA4A2.form_isSymm (form_posDef σ) ComplementA4A2.form_posDef Λ hΛ
      (GluedUnimodular.prod_isFullLattice
        { toIsLattice := Submodule.IsLattice.of_fg ℚ hfg, span_eq_top := hspan } ComplementA4A2.lattice_isLattice)
      hΛ.1 hdim
  · intro x hx
    exact hΛ.1 (Submodule.mem_prod.mpr ⟨hx, ComplementA4A2.lattice.zero_mem⟩)
  · intro y hy
    exact hΛ.1 (Submodule.mem_prod.mpr ⟨M.zero_mem, hy⟩)

/-- The form on `Space σ × ℚ⁷` for determinant 150. -/
abbrev ambForm150 (σ : G ≃g G) : BilinForm ℚ (Space σ × (Fin 7 → ℚ)) :=
  prodForm (form σ) ComplementA4A2.form

end SRG88O5O11.Census
