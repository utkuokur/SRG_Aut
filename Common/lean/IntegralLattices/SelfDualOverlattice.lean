import IntegralLattices.ElementaryModels
import IntegralLattices.LatticeGluing

/-!
# Even self-dual overlattices of an orthogonal sum

`IsEvenSelfDualOver B₁ B₂ L₁ L₂ Λ`: the lattice `Λ` in the product space contains `L₁ × L₂`, lies in
its dual, and is even and self-dual for the sum of the two forms.

* `OppositeRealizes Q q`: the form `Q` is isometric to the opposite of the model `q`.
* `realizes_opposite_glue`: if the discriminant form of `L₁` is a model `q` and the discriminant
  form of `L₂` is the opposite of `q`, with nondegenerate pairing, then such a `Λ` exists (gluing
  along the anti-isometry).
-/

namespace IntegralLattices.SelfDualOverlattice

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension LatticeGlue LatticeProduct LatticeGluing

/-- The form `Q` is isometric to the opposite of the model `q`: a linear equivalence which cancels every value. -/
def OppositeRealizes {A B : Type*} [AddCommGroup A] [AddCommGroup B] (Q : QuadraticMap ℤ A ModZ) (q : B → ModZ) :
    Prop :=
  ∃ e : B ≃ₗ[ℤ] A, ∀ x, Q (e x) + q x = 0

/-- An even self-dual overlattice of `C × M` inside the product space. -/
def IsEvenSelfDualOver {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂]
    [Module ℚ E₂] (B₁ : BilinForm ℚ E₁) (B₂ : BilinForm ℚ E₂) (L₁ : Submodule ℤ E₁)
    (L₂ : Submodule ℤ E₂) (Λ : Submodule ℤ (E₁ × E₂)) : Prop :=
  L₁.prod L₂ ≤ Λ ∧ Λ ≤ (B₁.dualSubmodule L₁).prod (B₂.dualSubmodule L₂) ∧
    EvenOn (prodForm B₁ B₂) Λ ∧ (prodForm B₁ B₂).dualSubmodule Λ = Λ

section Generic
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]
    (B₁ : BilinForm ℚ E₁) (B₂ : BilinForm ℚ E₂) (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    (hsym₁ : B₁.IsSymm) (hsym₂ : B₂.IsSymm) (heven₁ : EvenOn B₁ L₁) (heven₂ : EvenOn B₂ L₂)

/-- A lattice realizing a model `q`, glued to a lattice whose discriminant
form is opposite to `q`, gives an even self-dual overlattice. -/
theorem realizes_opposite_glue {C : Type*} [AddCommGroup C] (q : C → ModZ)
    (hreal : ElementaryModels.Realizes (quadratic B₁ hsym₁ L₁ heven₁) q)
    (hopp : OppositeRealizes (quadratic B₂ hsym₂ L₂ heven₂) q)
    (hInt₁ : L₁ ≤ B₁.dualSubmodule L₁) (hInt₂ : L₂ ≤ B₂.dualSubmodule L₂)
    (hnd : (quadratic B₂ hsym₂ L₂ heven₂).polarBilin.Nondegenerate) :
    ∃ Λ : Submodule ℤ (E₁ × E₂), IsEvenSelfDualOver B₁ B₂ L₁ L₂ Λ := by
  obtain ⟨e₁, he₁⟩ := hreal
  obtain ⟨e₂, he₂⟩ := hopp
  refine ⟨gluedLattice B₁ B₂ L₁ L₂ (e₁.symm.trans e₂), ?_⟩
  apply gluedLattice_structure B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂ (e₁.symm.trans e₂) _ hInt₁
    hInt₂ hnd
  intro x
  rw [LinearEquiv.trans_apply]
  have hx : quadratic B₁ hsym₁ L₁ heven₁ x = q (e₁.symm x) := by
    rw [← he₁, LinearEquiv.apply_symm_apply]
  rw [hx, add_comm]
  exact he₂ (e₁.symm x)

end Generic

end IntegralLattices.SelfDualOverlattice
