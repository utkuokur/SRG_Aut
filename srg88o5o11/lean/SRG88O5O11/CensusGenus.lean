import SRG88O5O11.CensusDiscriminant
import SRG88O5O11.DiscSix

/-!
# The discriminant form of the maximal even overlattice of the census lattice

Let `σ` be an automorphism of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)`,
`Φ` its census lattice and `M` a maximal even overlattice of `Φ` (`Census.maximal_even`).

`Census.disc_realizes_or_five`: **either the discriminant group of `M` has an element of order 5, or
it is cyclic of order 6 with the form `x²/12`** — the discriminant form of `E₈ ⊕ ⟨6⟩` and of
`A₂ ⊕ E₇` (the genus of determinant 6).

Proof.  The discriminant group `D` is killed by 90 and anisotropic, hence killed by 30 (for `x ∈ D`
the value of the form at `30x` is `900 q(x) = 5 · 180 q(x) = 0`).  Without elements of order 5 it is
killed by 6.  Its elements of order 2 are 0 and the class of `2w`, with value `3/4`
(`CensusDiscriminant`), and its Gauss sum is `ζ₈⁹ √|D| = ζ₈ √|D|` by the Milgram identity (`milgram`,
rank 9).  `DiscSix.realizes` gives the form.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup
  IntegralLattices.DiscriminantQuadratic IntegralLattices.DiscriminantNorm
  IntegralLattices.GaussCharacter IntegralLattices.PrimarySplit IntegralLattices.ElementaryModels
  IntegralLattices.EvenLatticeGaussTransfer IntegralLattices.QuadraticGaussReduction

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **The discriminant form of a maximal even overlattice of the census lattice**: an element of
order 5, or the form `x²/12` on `ℤ/6`. -/
theorem disc_realizes_or_five (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M) :
    (∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) ∨
      Realizes (quadratic (form σ) (form_symm σ) M hM.2.2) DiscSix.sixNorm := by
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
  by_cases h5 : ∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0
  · exact Or.inl h5
  right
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
  have h6 : ∀ q : Disc (form σ) M, (6 : ℤ) • q = 0 := by
    intro q
    by_contra hne
    apply h5
    refine ⟨(6 : ℤ) • q, hne, ?_⟩
    rw [smul_smul]
    exact h30 q
  let : Fintype (Disc (form σ) M) := Fintype.ofFinite _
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
  exact DiscSix.realizes (quadratic (form σ) (form_symm σ) M hM.2.2) han h6
    (twoClass hG σ hσ5 a ha M hM hmax) (twoClass_ne_zero hG σ hσ5 a ha M hM hmax)
    (two_smul_twoClass hG σ hσ5 a ha M hM hmax) (quadratic_twoClass hG σ hσ5 a ha M hM hmax)
    (eq_twoClass_of_two_smul hG σ hσ5 a ha M hM hmax) hg

end SRG88O5O11.Census
