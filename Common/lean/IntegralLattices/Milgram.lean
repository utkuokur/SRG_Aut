import IntegralLattices.UnaryEvenGaussSign
import IntegralLattices.UnaryEvenGaussSquare

/-!
# The Milgram identity for positive definite even lattices

For a positive definite even lattice `M` of rank `n` (finitely generated, spanning its rational space)
the normalized Gauss sum of the discriminant form is the eighth root of unity `ζ₈ⁿ`:

  `(1/√|D|) Σ_{x ∈ D} exp(2πi q(x)) = exp(2πi n/8)`,   `D = M#/M`, `q(x) = ⟨x, x⟩/2 mod 1`.

Proof: an orthogonal sublattice `⟨2w₁⟩ ⊕ … ⊕ ⟨2w_n⟩` of finite index (`exists_orthogonal_model`), the
invariance of the normalized Gauss sum under passing to an even overlattice (`model_transfer`), the
product formula (`normalized_unary_product`) and the value `ζ₈` for a lattice `⟨2w⟩` of rank one
(`UnaryEvenGaussSign.signedEvaluation`, from the functional equation of the theta function).
-/

namespace IntegralLattices

open LinearMap (BilinForm)
open DiscriminantGroup EvenExtension GaussCharacter OrthogonalEvenSublattice
  EvenLatticeGaussTransfer OrthogonalGauss UnaryEvenGauss UnaryEvenLattice UnaryEvenGaussSquare
  DiscriminantNorm

/-- **The Milgram identity.** -/
theorem milgram {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (B : BilinForm ℚ E) (hsym : B.IsSymm) (hpos : ∀ x : E, x ≠ 0 → 0 < B x x)
    (M : Submodule ℤ E) (hfg : M.FG) (hspan : Submodule.span ℚ (M : Set E) = ⊤)
    (hInt : M ≤ B.dualSubmodule M) (heven : EvenOn B M) [Finite (Disc B M)] :
    normalizedDiscriminant B M hsym heven = zeta ^ Module.finrank ℚ E := by
  have hB : B.Nondegenerate := by
    constructor
    · intro x hx
      by_contra hne
      exact (ne_of_gt (hpos x hne)) (hx x)
    · intro x hx
      by_contra hne
      exact (ne_of_gt (hpos x hne)) (hx x)
  obtain ⟨d⟩ := exists_orthogonal_model B hsym hpos M hspan heven
  let := basisLattice_discriminant_finite B hB d.basis
  have ht := (model_transfer B hsym hB M hfg hspan hInt heven d).2.2.2
  have hprod := normalized_unary_product B M d hsym (basisLattice_even B d.basis M d.mem heven)
  have he : ∀ i, gauss (fun a : ZMod (2 * d.weight i) =>
      integerClass ((a.val : ℚ) ^ 2 / (4 * (d.weight i : ℚ)))) /
        (Real.sqrt (2 * d.weight i : ℕ) : ℂ) = zeta := by
    intro i
    let : NeZero (d.weight i) := ⟨(d.positive i).ne'⟩
    have h := (signedEvaluation_iff_normalized (d.weight i)).mp
      (UnaryEvenGaussSign.signedEvaluation (d.weight i))
    simpa only [normalizedUnary, gauss, unaryNorm, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [← ht, hprod]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end IntegralLattices
