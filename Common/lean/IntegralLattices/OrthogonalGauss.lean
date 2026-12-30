import IntegralLattices.OrthogonalDiscriminantGauss

/-!
# The Gauss sum of a lattice with an orthogonal basis

For the lattice spanned by an orthogonal basis with norms `2 w₁, …, 2 w_n`
(`OrthogonalEvenSublattice.OrthogonalModel`) the normalized Gauss sum of the discriminant form is
the product of the normalized Gauss sums `(1/√(2 wᵢ)) Σ_{a mod 2wᵢ} e(a² / 4wᵢ)` of the lattices of
rank one (`normalized_unary_product`; `normalized_product` has the normalization as one factor).
-/

namespace IntegralLattices.OrthogonalGauss

open LinearMap (BilinForm)
open OrthogonalEvenSublattice OrthogonalDiscriminant OrthogonalDiscriminantGauss DiscriminantGroup
  DiscriminantNorm DiscriminantQuadratic EvenExtension GaussCharacter QuadraticGaussReduction
  EvenLatticeGaussTransfer
open scoped BigOperators

section General

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (M : Submodule ℤ E) {n : ℕ} (d : OrthogonalModel B M n)
    (hsym : B.IsSymm) (hL : EvenOn B (basisLattice d.basis))

theorem normalized_product [Finite (Disc B (basisLattice d.basis))] :
    normalizedDiscriminant B (basisLattice d.basis) hsym hL =
      (∏ i, gauss (fun a : ZMod (2*d.weight i) =>
        integerClass ((a.val : ℚ)^2 / (4*(d.weight i : ℚ))))) /
        (Real.sqrt (∏ i, (2*d.weight i : ℕ)) : ℂ) := by
  let := Fintype.ofFinite (Disc B (basisLattice d.basis))
  unfold normalizedDiscriminant normalizedGauss
  rw [discriminant_gauss B M d hsym hL, ← Nat.card_eq_fintype_card, discriminant_card B M d]
  push_cast
  rfl

theorem normalized_unary_product [Finite (Disc B (basisLattice d.basis))] :
    normalizedDiscriminant B (basisLattice d.basis) hsym hL =
      ∏ i, (gauss (fun a : ZMod (2*d.weight i) =>
        integerClass ((a.val : ℚ)^2 / (4*(d.weight i : ℚ)))) /
          (Real.sqrt (2*d.weight i : ℕ) : ℂ)) := by
  rw [normalized_product B M d hsym hL, Finset.prod_div_distrib]
  congr 1
  push_cast
  rw [Real.sqrt_prod _ (fun i _ => by positivity)]
  simp

end General

end IntegralLattices.OrthogonalGauss
