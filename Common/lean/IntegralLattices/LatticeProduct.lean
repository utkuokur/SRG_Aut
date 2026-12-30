import IntegralLattices.DiscriminantQuadratic
import IntegralLattices.QuadraticAntiIsometryGraph
import Mathlib.LinearAlgebra.Isomorphisms

/-! Orthogonal sums of lattices. The block-diagonal form on a product,
the dual of a product lattice as the product of the duals, evenness and
integrality of products, and the identification of the discriminant
group of a product with the product of the discriminant groups. On the
discriminant groups the identification carries the half-norm quadratic
form of the product to the `sumForm` of the two factor forms. -/

namespace IntegralLattices.LatticeProduct

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension
  QuadraticAntiIsometryGraph

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]
    (B₁ : BilinForm ℚ E₁) (B₂ : BilinForm ℚ E₂) (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)

/-- The block-diagonal form `B₁ ⊕ B₂` on `E₁ × E₂`. -/
def prodForm : BilinForm ℚ (E₁ × E₂) :=
  B₁.comp (LinearMap.fst ℚ E₁ E₂) (LinearMap.fst ℚ E₁ E₂) +
    B₂.comp (LinearMap.snd ℚ E₁ E₂) (LinearMap.snd ℚ E₁ E₂)

theorem prodForm_apply (x y : E₁ × E₂) :
    prodForm B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := rfl

theorem prodForm_isSymm (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm) : (prodForm B₁ B₂).IsSymm :=
  ⟨fun x y => by rw [prodForm_apply, prodForm_apply, h₁.eq x.1 y.1, h₂.eq x.2 y.2]⟩

theorem prodForm_posDef (h₁ : B₁.toQuadraticMap.PosDef) (h₂ : B₂.toQuadraticMap.PosDef) :
    (prodForm B₁ B₂).toQuadraticMap.PosDef := by
  intro x hx
  change 0 < B₁ x.1 x.1 + B₂ x.2 x.2
  by_cases h : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h h2)
    simpa [h] using h₂ x.2 h2
  · exact add_pos_of_pos_of_nonneg (h₁ x.1 h) (h₂.nonneg x.2)

/-- The dual of a product lattice is the product of the duals. -/
theorem dualSubmodule_prod :
    (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂) =
      (B₁.dualSubmodule L₁).prod (B₂.dualSubmodule L₂) := by
  ext x
  rw [Submodule.mem_prod, BilinForm.mem_dualSubmodule, BilinForm.mem_dualSubmodule,
    BilinForm.mem_dualSubmodule]
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have hx := h (y, 0) (Submodule.mem_prod.mpr ⟨hy, L₂.zero_mem⟩)
      rw [prodForm_apply] at hx
      simpa only [map_zero, add_zero] using hx
    · have hx := h (0, y) (Submodule.mem_prod.mpr ⟨L₁.zero_mem, hy⟩)
      rw [prodForm_apply] at hx
      simpa only [map_zero, zero_add] using hx
  · rintro ⟨h₁, h₂⟩ y hy
    rw [Submodule.mem_prod] at hy
    rw [prodForm_apply]
    exact (1 : Submodule ℤ ℚ).add_mem (h₁ y.1 hy.1) (h₂ y.2 hy.2)

theorem evenOn_prod (h₁ : EvenOn B₁ L₁) (h₂ : EvenOn B₂ L₂) :
    EvenOn (prodForm B₁ B₂) (L₁.prod L₂) := by
  intro x hx
  rw [Submodule.mem_prod] at hx
  obtain ⟨n₁, hn₁⟩ := h₁ x.1 hx.1
  obtain ⟨n₂, hn₂⟩ := h₂ x.2 hx.2
  refine ⟨n₁ + n₂, ?_⟩
  rw [prodForm_apply, hn₁, hn₂]
  push_cast
  ring

theorem prod_le_dual (h₁ : L₁ ≤ B₁.dualSubmodule L₁) (h₂ : L₂ ≤ B₂.dualSubmodule L₂) :
    L₁.prod L₂ ≤ (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂) := by
  rw [dualSubmodule_prod]
  exact Submodule.prod_mono h₁ h₂

theorem dual_prod_fst (x : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)) :
    x.val.1 ∈ B₁.dualSubmodule L₁ :=
  (Submodule.mem_prod.mp ((dualSubmodule_prod B₁ B₂ L₁ L₂).le x.property)).1

theorem dual_prod_snd (x : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)) :
    x.val.2 ∈ B₂.dualSubmodule L₂ :=
  (Submodule.mem_prod.mp ((dualSubmodule_prod B₁ B₂ L₁ L₂).le x.property)).2

theorem mem_dual_prod {a : E₁} {b : E₂} (ha : a ∈ B₁.dualSubmodule L₁)
    (hb : b ∈ B₂.dualSubmodule L₂) :
    (a, b) ∈ (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂) :=
  (dualSubmodule_prod B₁ B₂ L₁ L₂).symm.le (Submodule.mem_prod.mpr ⟨ha, hb⟩)

/-- First coordinate of a dual vector of the product, landing in the first dual. -/
def dualFst : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂) →ₗ[ℤ] B₁.dualSubmodule L₁ :=
  ((LinearMap.fst ℤ E₁ E₂).comp ((prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)).subtype).codRestrict
    (B₁.dualSubmodule L₁) (dual_prod_fst B₁ B₂ L₁ L₂)

/-- Second coordinate of a dual vector of the product, landing in the second dual. -/
def dualSnd : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂) →ₗ[ℤ] B₂.dualSubmodule L₂ :=
  ((LinearMap.snd ℤ E₁ E₂).comp ((prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)).subtype).codRestrict
    (B₂.dualSubmodule L₂) (dual_prod_snd B₁ B₂ L₁ L₂)

/-- The pair of component classes of a dual vector of the product. -/
def toProd : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂) →ₗ[ℤ] Disc B₁ L₁ × Disc B₂ L₂ :=
  ((classOf B₁ L₁).comp (dualFst B₁ B₂ L₁ L₂)).prod ((classOf B₂ L₂).comp (dualSnd B₁ B₂ L₁ L₂))

theorem toProd_apply (x : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)) :
    toProd B₁ B₂ L₁ L₂ x =
      (classOf B₁ L₁ ⟨x.val.1, dual_prod_fst B₁ B₂ L₁ L₂ x⟩,
        classOf B₂ L₂ ⟨x.val.2, dual_prod_snd B₁ B₂ L₁ L₂ x⟩) := rfl

theorem toProd_zero_iff (x : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)) :
    toProd B₁ B₂ L₁ L₂ x = 0 ↔ x.val ∈ L₁.prod L₂ := by
  rw [toProd_apply, Prod.mk_eq_zero, classOf_zero_iff, classOf_zero_iff, Submodule.mem_prod]

theorem toProd_ker :
    (toProd B₁ B₂ L₁ L₂).ker = latticeInDual (prodForm B₁ B₂) (L₁.prod L₂) := by
  ext x
  exact toProd_zero_iff B₁ B₂ L₁ L₂ x

theorem toProd_surjective : Function.Surjective (toProd B₁ B₂ L₁ L₂) := by
  rintro ⟨q₁, q₂⟩
  obtain ⟨a, rfl⟩ := (latticeInDual B₁ L₁).mkQ_surjective q₁
  obtain ⟨b, rfl⟩ := (latticeInDual B₂ L₂).mkQ_surjective q₂
  exact ⟨⟨(a.val, b.val), mem_dual_prod B₁ B₂ L₁ L₂ a.property b.property⟩, rfl⟩

/-- The discriminant group of a product is the product of the discriminant groups. -/
noncomputable def discProdEquiv :
    Disc (prodForm B₁ B₂) (L₁.prod L₂) ≃ₗ[ℤ] Disc B₁ L₁ × Disc B₂ L₂ :=
  (Submodule.quotEquivOfEq (latticeInDual (prodForm B₁ B₂) (L₁.prod L₂))
    (toProd B₁ B₂ L₁ L₂).ker (toProd_ker B₁ B₂ L₁ L₂).symm).trans
      ((toProd B₁ B₂ L₁ L₂).quotKerEquivOfSurjective (toProd_surjective B₁ B₂ L₁ L₂))

theorem discProdEquiv_classOf (x : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)) :
    discProdEquiv B₁ B₂ L₁ L₂ (classOf (prodForm B₁ B₂) (L₁.prod L₂) x) =
      (classOf B₁ L₁ ⟨x.val.1, dual_prod_fst B₁ B₂ L₁ L₂ x⟩,
        classOf B₂ L₂ ⟨x.val.2, dual_prod_snd B₁ B₂ L₁ L₂ x⟩) := rfl

variable (hsym₁ : B₁.IsSymm) (hsym₂ : B₂.IsSymm) (heven₁ : EvenOn B₁ L₁) (heven₂ : EvenOn B₂ L₂)

theorem discProdEquiv_quadratic_classOf (x : (prodForm B₁ B₂).dualSubmodule (L₁.prod L₂)) :
    quadratic (prodForm B₁ B₂) (prodForm_isSymm B₁ B₂ hsym₁ hsym₂) (L₁.prod L₂)
        (evenOn_prod B₁ B₂ L₁ L₂ heven₁ heven₂) (classOf (prodForm B₁ B₂) (L₁.prod L₂) x) =
      sumForm (quadratic B₁ hsym₁ L₁ heven₁) (quadratic B₂ hsym₂ L₂ heven₂)
        (discProdEquiv B₁ B₂ L₁ L₂ (classOf (prodForm B₁ B₂) (L₁.prod L₂) x)) := by
  rw [discProdEquiv_classOf, sumForm_apply, quadratic_apply, quadratic_apply, quadratic_apply,
    halfNorm_classOf, halfNorm_classOf, halfNorm_classOf, ← map_add]
  congr 1
  change prodForm B₁ B₂ x.val x.val / 2 = B₁ x.val.1 x.val.1 / 2 + B₂ x.val.2 x.val.2 / 2
  rw [prodForm_apply]
  ring

/-- The discriminant quadratic form of a product is the sum form of the factors. -/
theorem discProdEquiv_quadratic (q : Disc (prodForm B₁ B₂) (L₁.prod L₂)) :
    quadratic (prodForm B₁ B₂) (prodForm_isSymm B₁ B₂ hsym₁ hsym₂) (L₁.prod L₂)
        (evenOn_prod B₁ B₂ L₁ L₂ heven₁ heven₂) q =
      sumForm (quadratic B₁ hsym₁ L₁ heven₁) (quadratic B₂ hsym₂ L₂ heven₂)
        (discProdEquiv B₁ B₂ L₁ L₂ q) := by
  obtain ⟨x, rfl⟩ := (latticeInDual (prodForm B₁ B₂) (L₁.prod L₂)).mkQ_surjective q
  exact discProdEquiv_quadratic_classOf B₁ B₂ L₁ L₂ hsym₁ hsym₂ heven₁ heven₂ x

end IntegralLattices.LatticeProduct
