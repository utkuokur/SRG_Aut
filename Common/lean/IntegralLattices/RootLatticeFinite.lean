import IntegralLattices.LatticeProduct
import IntegralLattices.RootLatticeD

/-! Full rational span of the root lattice `D_n`; nondegeneracy, finite generation and full rational
span of orthogonal sums. These are exactly the hypotheses consumed by
`RationalLatticeFinite.discriminant_finite` and `DiscriminantNondegenerate.pairing_nondegenerate`. -/

namespace IntegralLattices.RootLatticeFinite

open LinearMap (BilinForm)
open RootLatticeD LatticeProduct
open scoped BigOperators

/-! ### Nondegeneracy -/

section Product

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]

/-- A block-diagonal sum of nondegenerate forms is nondegenerate: test
against `(y, 0)` and `(0, y)`. -/
theorem prodForm_nondegenerate (B₁ : BilinForm ℚ E₁) (B₂ : BilinForm ℚ E₂)
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) : (prodForm B₁ B₂).Nondegenerate := by
  constructor
  · intro x hx
    have hx1 : x.1 = 0 := by
      apply h₁.1 x.1
      intro y
      have h := hx (y, 0)
      simpa [prodForm_apply] using h
    have hx2 : x.2 = 0 := by
      apply h₂.1 x.2
      intro y
      have h := hx (0, y)
      simpa [prodForm_apply] using h
    exact Prod.ext hx1 hx2
  · intro x hx
    have hx1 : x.1 = 0 := by
      apply h₁.2 x.1
      intro y
      have h := hx (y, 0)
      simpa [prodForm_apply] using h
    have hx2 : x.2 = 0 := by
      apply h₂.2 x.2
      intro y
      have h := hx (0, y)
      simpa [prodForm_apply] using h
    exact Prod.ext hx1 hx2

end Product

/-! ### Full rational span -/

/-- A lattice containing a fixed nonzero multiple of every standard
basis vector spans `ℚ^n` rationally. -/
theorem span_eq_top_of_single (n : ℕ) (L : Submodule ℤ (Fin n → ℚ)) (c : ℚ) (hc : c ≠ 0)
    (hL : ∀ i, (Pi.single i c : Fin n → ℚ) ∈ L) :
    Submodule.span ℚ (L : Set (Fin n → ℚ)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℚ (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h : (Pi.basisFun ℚ (Fin n)) i = c⁻¹ • (Pi.single i c : Fin n → ℚ) := by
    rw [Pi.basisFun_apply, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hc]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hL i))

theorem dLattice_span (n : ℕ) : Submodule.span ℚ ((dLattice n : Set (E n))) = ⊤ :=
  span_eq_top_of_single n (dLattice n) 2 two_ne_zero (twoSingle_mem_dLattice n)

/-! ### Products -/

theorem prod_fg {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) (h₁ : L₁.FG) (h₂ : L₂.FG) :
    (L₁.prod L₂).FG :=
  Submodule.FG.prod h₁ h₂

section ProductLattice

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℚ E₁] [AddCommGroup E₂] [Module ℚ E₂]

theorem inl_mem_span_prod (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    (h₁ : Submodule.span ℚ (L₁ : Set E₁) = ⊤) (a : E₁) :
    ((a, 0) : E₁ × E₂) ∈ Submodule.span ℚ ((L₁.prod L₂ : Set (E₁ × E₂))) := by
  have ha : a ∈ Submodule.span ℚ (L₁ : Set E₁) := h₁ ▸ Submodule.mem_top
  have h := Submodule.mem_map_of_mem (f := LinearMap.inl ℚ E₁ E₂) ha
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  exact Submodule.mem_prod.mpr ⟨hy, L₂.zero_mem⟩

theorem inr_mem_span_prod (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    (h₂ : Submodule.span ℚ (L₂ : Set E₂) = ⊤) (b : E₂) :
    ((0, b) : E₁ × E₂) ∈ Submodule.span ℚ ((L₁.prod L₂ : Set (E₁ × E₂))) := by
  have hb : b ∈ Submodule.span ℚ (L₂ : Set E₂) := h₂ ▸ Submodule.mem_top
  have h := Submodule.mem_map_of_mem (f := LinearMap.inr ℚ E₁ E₂) hb
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  exact Submodule.mem_prod.mpr ⟨L₁.zero_mem, hy⟩

/-- A product of full lattices is a full lattice. -/
theorem prod_span (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    (h₁ : Submodule.span ℚ (L₁ : Set E₁) = ⊤) (h₂ : Submodule.span ℚ (L₂ : Set E₂) = ⊤) :
    Submodule.span ℚ ((L₁.prod L₂ : Set (E₁ × E₂))) = ⊤ := by
  apply top_unique
  rintro ⟨a, b⟩ -
  have h : ((a, b) : E₁ × E₂) = (a, 0) + (0, b) := by simp
  rw [h]
  exact Submodule.add_mem _ (inl_mem_span_prod L₁ L₂ h₁ a) (inr_mem_span_prod L₁ L₂ h₂ b)

end ProductLattice

end IntegralLattices.RootLatticeFinite
