import IntegralLattices.OrthogonalDiscriminant

/-!
# The discriminant form of a lattice with an orthogonal basis

Under the isomorphism of `OrthogonalDiscriminant` the discriminant form becomes the sum of the forms
`a ↦ a²/4wᵢ` on `ℤ/2wᵢ` (`discriminantEquiv_norm`, `discriminantIsometry`).  So the discriminant
group has `∏ 2wᵢ` elements (`discriminant_card`) and its Gauss sum is the product of the Gauss sums
of these forms (`discriminant_gauss`).
-/

namespace IntegralLattices.OrthogonalDiscriminantGauss

open LinearMap (BilinForm)
open OrthogonalEvenSublattice OrthogonalDiscriminant DiscriminantGroup DiscriminantNorm
  DiscriminantQuadratic EvenExtension GaussCharacter QuadraticGaussReduction
  EvenLatticeGaussTransfer
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (M : Submodule ℤ E) {n : ℕ} (d : OrthogonalModel B M n)

noncomputable def productNorm (a : Residues B M d) : ModZ :=
  ∑ i, integerClass (((a i).val : ℚ)^2 / (4*(d.weight i : ℚ)))

variable (hsym : B.IsSymm) (hL : EvenOn B (basisLattice d.basis))

noncomputable def productQuadratic : QuadraticMap ℤ (Residues B M d) ModZ := by
  let q : QuadraticMap ℤ (Disc B (basisLattice d.basis)) ModZ :=
    quadratic B hsym (basisLattice d.basis) hL
  let e : Disc B (basisLattice d.basis) ≃ₗ[ℤ] Residues B M d := discriminantEquiv B M d
  exact q.comp e.symm.toLinearMap

theorem productQuadratic_apply (a : Residues B M d) :
    productQuadratic B M d hsym hL a = productNorm B M d a := by
  change quadratic B hsym (basisLattice d.basis) hL ((discriminantEquiv B M d).symm a) = _
  rw [discriminantEquiv_symm_apply, quadratic_apply, halfNorm_classOf]
  change integerClass (B (sectionVector B M d a) (sectionVector B M d a)/2) = _
  rw [model_half_norm B M d, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sectionVector_repr]
  congr 1
  field_simp [weight_ne_zero B M d i]
  ring

noncomputable def discriminantIsometry :
    (quadratic B hsym (basisLattice d.basis) hL).IsometryEquiv
      (productQuadratic B M d hsym hL) :=
  { discriminantEquiv B M d with
    map_app' := by
      intro q
      change quadratic B hsym (basisLattice d.basis) hL
        ((discriminantEquiv B M d).symm (discriminantEquiv B M d q)) = _
      rw [LinearEquiv.symm_apply_apply] }

theorem discriminantEquiv_norm (q : Disc B (basisLattice d.basis)) :
    productNorm B M d (discriminantEquiv B M d q) =
      quadratic B hsym (basisLattice d.basis) hL q := by
  rw [← productQuadratic_apply B M d hsym hL]
  exact (discriminantIsometry B M d hsym hL).map_app q

theorem discriminant_card : Nat.card (Disc B (basisLattice d.basis)) = ∏ i, 2*d.weight i := by
  rw [Nat.card_congr (discriminantEquiv B M d).toEquiv]
  simp only [Residues, Nat.card_pi, Nat.card_zmod]

theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ModZ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, phase.map_add_eq_mul, ih]

theorem productNorm_gauss :
    gauss (productNorm B M d) =
      ∏ i, gauss (fun a : ZMod (2*d.weight i) =>
        integerClass ((a.val : ℚ)^2 / (4*(d.weight i : ℚ)))) := by
  classical
  simp only [gauss, productNorm, phase_sum]
  exact (Fintype.prod_sum (fun i (a : ZMod (2*d.weight i)) =>
    phase (integerClass ((a.val : ℚ)^2 / (4*(d.weight i : ℚ)))))).symm

theorem discriminant_gauss [Fintype (Disc B (basisLattice d.basis))] :
    gauss (quadratic B hsym (basisLattice d.basis) hL) =
      ∏ i, gauss (fun a : ZMod (2*d.weight i) =>
        integerClass ((a.val : ℚ)^2 / (4*(d.weight i : ℚ)))) :=
  (gauss_equiv (quadratic B hsym (basisLattice d.basis) hL) (productNorm B M d)
    (discriminantEquiv B M d).toEquiv (discriminantEquiv_norm B M d hsym hL)).symm.trans
      (productNorm_gauss B M d)

end IntegralLattices.OrthogonalDiscriminantGauss
