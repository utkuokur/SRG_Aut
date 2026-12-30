import IntegralLattices.IntegralGramCoordinates
import IntegralLattices.LatticeProduct

/-!
# The Gram model of an orthogonal sum

`hasModel_prod`: if two lattices have the integral Gram models `C₁` and `C₂`, their orthogonal sum has
the block-diagonal Gram model (`pairing_fromBlocks` is the corresponding identity for the pairing;
`prodEquiv` identifies the product of two submodules with the product submodule).
-/

namespace IntegralLattices.IntegralGramCoordinates

open LinearMap (BilinForm)
open LatticeProduct

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]

/-- The product of two submodules, as the product submodule. -/
def prodEquiv (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) : (L₁ × L₂) ≃ₗ[ℤ] L₁.prod L₂ where
  toFun p := ⟨(p.1.1, p.2.1), Submodule.mem_prod.mpr ⟨p.1.2, p.2.2⟩⟩
  invFun x := (⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairing_fromBlocks {ι ι' : Type*} [Fintype ι] [Fintype ι'] (C₁ : Matrix ι ι ℚ)
    (C₂ : Matrix ι' ι' ℚ) (x y : ι ⊕ ι' → ℤ) :
    pairing (Matrix.fromBlocks C₁ 0 0 C₂) x y =
      pairing C₁ (x ∘ Sum.inl) (y ∘ Sum.inl) + pairing C₂ (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp [pairing, Fintype.sum_sum_type]

/-- The orthogonal product of two Gram models is the block-diagonal Gram model. -/
theorem hasModel_prod {ι ι' : Type*} [Fintype ι] [Fintype ι'] {B₁ : BilinForm ℚ E₁}
    {B₂ : BilinForm ℚ E₂} {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂} {C₁ : Matrix ι ι ℚ}
    {C₂ : Matrix ι' ι' ℚ} (h₁ : HasModel B₁ L₁ C₁) (h₂ : HasModel B₂ L₂ C₂) :
    HasModel (prodForm B₁ B₂) (L₁.prod L₂) (Matrix.fromBlocks C₁ 0 0 C₂) := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨(LinearEquiv.sumArrowLequivProdArrow ι ι' ℤ ℤ).trans
    ((e₁.prodCongr e₂).trans (prodEquiv L₁ L₂)), fun x y => ?_⟩
  rw [pairing_fromBlocks, ← he₁, ← he₂]
  rfl

end IntegralLattices.IntegralGramCoordinates
