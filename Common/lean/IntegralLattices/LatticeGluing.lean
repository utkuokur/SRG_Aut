import IntegralLattices.LatticeGlue
import IntegralLattices.LatticeProduct

/-!
# Gluing two even lattices along an anti-isometry

For even lattices `L₁`, `L₂` and an isomorphism `e` of their discriminant groups which reverses the
sign of the norm: `gluingSubgroup e`, the graph of `e` in the discriminant group of `L₁ ⊕ L₂`, is
isotropic (`gluingSubgroup_isotropic`) and equal to its orthogonal complement when the pairing of
`L₂` is nondegenerate (`gluingSubgroup_perp`).  Its preimage `gluedLattice e` is an even lattice
containing `L₁ ⊕ L₂` and equal to its dual (`gluedLattice_structure`).
-/

namespace IntegralLattices.LatticeGluing

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension
  QuadraticGaussOrthogonality QuadraticAntiIsometryGraph LatticeGlue LatticeProduct

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]
    (B₁ : BilinForm ℚ E₁) (B₂ : BilinForm ℚ E₂) (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)

/-- Classes of the product discriminant whose two components lie on the
graph of `e`. -/
noncomputable def gluingSubgroup (e : Disc B₁ L₁ ≃ₗ[ℤ] Disc B₂ L₂) :
    Submodule ℤ (Disc (prodForm B₁ B₂) (L₁.prod L₂)) :=
  e.toLinearMap.graph.comap (discProdEquiv B₁ B₂ L₁ L₂).toLinearMap

/-- The glued lattice inside `E₁ × E₂`. -/
noncomputable def gluedLattice (e : Disc B₁ L₁ ≃ₗ[ℤ] Disc B₂ L₂) : Submodule ℤ (E₁ × E₂) :=
  glue (prodForm B₁ B₂) (L₁.prod L₂) (gluingSubgroup B₁ B₂ L₁ L₂ e)

variable (hsym₁ : B₁.IsSymm) (hsym₂ : B₂.IsSymm) (heven₁ : EvenOn B₁ L₁) (heven₂ : EvenOn B₂ L₂)
    (e : Disc B₁ L₁ ≃ₗ[ℤ] Disc B₂ L₂)
    (hanti : ∀ x, quadratic B₁ hsym₁ L₁ heven₁ x + quadratic B₂ hsym₂ L₂ heven₂ (e x) = 0)

/-- The discriminant half-norm of the orthogonal sum. -/
noncomputable abbrev prodQuadratic : QuadraticMap ℤ (Disc (prodForm B₁ B₂) (L₁.prod L₂)) ModZ :=
  quadratic (prodForm B₁ B₂) (prodForm_isSymm B₁ B₂ hsym₁ hsym₂) (L₁.prod L₂)
    (evenOn_prod B₁ B₂ L₁ L₂ heven₁ heven₂)

include hanti in
theorem gluingSubgroup_isotropic (q : Disc (prodForm B₁ B₂) (L₁.prod L₂))
    (hq : q ∈ gluingSubgroup B₁ B₂ L₁ L₂ e) : prodQuadratic B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂ q = 0 := by
  rw [discProdEquiv_quadratic B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂]
  exact graph_isotropic _ _ e hanti ⟨_, hq⟩

include hanti in
theorem gluingSubgroup_perp
    (hnd : (quadratic B₂ hsym₂ L₂ heven₂).polarBilin.Nondegenerate) :
    perp (prodQuadratic B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂) (gluingSubgroup B₁ B₂ L₁ L₂ e) =
      gluingSubgroup B₁ B₂ L₁ L₂ e := by
  unfold gluingSubgroup
  rw [perp_comap _ _ (discProdEquiv B₁ B₂ L₁ L₂)
    (discProdEquiv_quadratic B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂),
    graph_self_perp _ _ e hanti hnd]

include hanti in
/-- Gluing theorem: the glued lattice is an even self-dual overlattice of
`L₁ × L₂` inside `L₁* × L₂*`. -/
theorem gluedLattice_structure (hInt₁ : L₁ ≤ B₁.dualSubmodule L₁)
    (hInt₂ : L₂ ≤ B₂.dualSubmodule L₂)
    (hnd : (quadratic B₂ hsym₂ L₂ heven₂).polarBilin.Nondegenerate) :
    L₁.prod L₂ ≤ gluedLattice B₁ B₂ L₁ L₂ e ∧
    gluedLattice B₁ B₂ L₁ L₂ e ≤ (B₁.dualSubmodule L₁).prod (B₂.dualSubmodule L₂) ∧
    EvenOn (prodForm B₁ B₂) (gluedLattice B₁ B₂ L₁ L₂ e) ∧
    (prodForm B₁ B₂).dualSubmodule (gluedLattice B₁ B₂ L₁ L₂ e) = gluedLattice B₁ B₂ L₁ L₂ e := by
  have h := glue_structure (prodForm B₁ B₂) (L₁.prod L₂) (gluingSubgroup B₁ B₂ L₁ L₂ e)
    (prodForm_isSymm B₁ B₂ hsym₁ hsym₂) (evenOn_prod B₁ B₂ L₁ L₂ heven₁ heven₂)
    (prod_le_dual B₁ B₂ L₁ L₂ hInt₁ hInt₂)
    (gluingSubgroup_isotropic B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂ e hanti)
    (gluingSubgroup_perp B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂ e hanti hnd)
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  rw [← dualSubmodule_prod]
  exact h.2.1

end IntegralLattices.LatticeGluing
