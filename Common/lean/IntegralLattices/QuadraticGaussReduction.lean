import IntegralLattices.QuadraticGaussOrthogonality
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Quotient.Card

/-! Gauss sums under isotropic reduction. The descended quadratic map uses
mathlib's quotient construction, including its well-definedness proof. No
signature formula or classification of lattices is assumed here. -/

namespace IntegralLattices.QuadraticGaussReduction

open DiscriminantNorm GaussCharacter QuadraticGaussOrthogonality
open scoped BigOperators Classical

section QuotientSum
variable {B : Type*} [AddCommGroup B] (K : Submodule ℤ B)

noncomputable def quotientFiberEquiv (q : B ⧸ K) :
    {x : B // K.mkQ x = q} ≃ K := by
  let b := (K.mkQ_surjective q).choose
  have hb : K.mkQ b = q := (K.mkQ_surjective q).choose_spec
  refine
    { toFun := fun x => ⟨x.val-b, ?_⟩
      invFun := fun k => ⟨k.val+b, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact (Submodule.Quotient.eq K).mp (x.property.trans hb.symm)
  · have hk : K.mkQ k.val = 0 := (Submodule.Quotient.mk_eq_zero K).mpr k.property
    rw [map_add, hk, zero_add, hb]
  · intro x; apply Subtype.ext; exact sub_add_cancel x.val b
  · intro k; apply Subtype.ext; exact add_sub_cancel_right k.val b

theorem quotient_sum [Fintype B] [Fintype K] [Fintype (B ⧸ K)] (f : B ⧸ K → ℂ) :
    (∑ x : B, f (K.mkQ x)) = (Fintype.card K : ℂ) * ∑ q : B ⧸ K, f q := by
  classical
  rw [← Fintype.sum_fiberwise K.mkQ (fun x => f (K.mkQ x))]
  calc
    _ = ∑ q : B ⧸ K, (Fintype.card K : ℂ) * f q := by
      apply Finset.sum_congr rfl
      intro q _
      simp only [(show ∀ x : {x : B // K.mkQ x = q}, f (K.mkQ x.val) = f q from
        fun x => congrArg f x.property)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_congr (quotientFiberEquiv K q)]
    _ = _ := (Finset.mul_sum _ _ _).symm

end QuotientSum

variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (H : Submodule ℤ A)

/-- H as a submodule of H-perp; isotropy makes this copy isomorphic to H. -/
def isotropicCopy : Submodule ℤ (perp Q H) := H.comap (perp Q H).subtype

theorem copy_le_radical (hi : ∀ h : H, Q h.val = 0) :
    isotropicCopy Q H ≤ (Q.comp (perp Q H).subtype).radical := by
  intro x hx
  apply QuadraticMap.mem_radical_iff'.mpr
  refine ⟨hi ⟨x.val, hx⟩, ?_⟩
  intro y
  change Q (x.val+y.val) = Q y.val
  rw [add_comm, quadratic_add Q, hi ⟨x.val, hx⟩, add_zero, y.property ⟨x.val, hx⟩,
    add_zero]

noncomputable def reducedQuadratic (hi : ∀ h : H, Q h.val = 0) :
    QuadraticMap ℤ ((perp Q H) ⧸ isotropicCopy Q H) ModZ :=
  (Q.comp (perp Q H).subtype).lift (isotropicCopy Q H) (copy_le_radical Q H hi)

theorem reducedQuadratic_mk (hi : ∀ h : H, Q h.val = 0) (x : perp Q H) :
    reducedQuadratic Q H hi ((isotropicCopy Q H).mkQ x) = Q x.val := rfl

theorem copy_card [Fintype H] [Fintype (isotropicCopy Q H)]
    (hi : ∀ h : H, Q h.val = 0) :
    Fintype.card (isotropicCopy Q H) = Fintype.card H :=
  Fintype.card_congr (Submodule.comapSubtypeEquivOfLe (isotropic_le_perp Q H hi)).toEquiv

/-- Exact scaling, stronger than equality of complex phases. -/
theorem gauss_reduction [Fintype A] [Fintype H]
    [Fintype ((perp Q H) ⧸ isotropicCopy Q H)]
    (hi : ∀ h : H, Q h.val = 0) :
    gauss Q = (Fintype.card H : ℂ) * gauss (reducedQuadratic Q H hi) := by
  rw [gauss_eq_perp_sum Q H hi]
  simp_rw [← reducedQuadratic_mk Q H hi]
  rw [quotient_sum (isotropicCopy Q H) (fun q => phase (reducedQuadratic Q H hi q)),
    copy_card Q H hi]
  rfl

theorem reduction_card [Fintype A] [Fintype H]
    [Fintype ((perp Q H) ⧸ isotropicCopy Q H)]
    (hi : ∀ h : H, Q h.val = 0) (hnd : Q.polarBilin.Nondegenerate) :
    Fintype.card A = Fintype.card H ^ 2 *
      Fintype.card ((perp Q H) ⧸ isotropicCopy Q H) := by
  have hc := (isotropicCopy Q H).card_eq_card_quotient_mul_card
  simp only [Nat.card_eq_fintype_card] at hc
  rw [← perp_card_mul Q H hnd, hc, copy_card Q H hi]
  ring

noncomputable def normalizedGauss {B : Type*} [Fintype B] (q : B → ModZ) : ℂ :=
  gauss q / (Real.sqrt (Fintype.card B) : ℂ)

/-- The normalized sum, including its sign, is preserved. No choice of a
square root of a complex number, and no lattice signature, enters this proof. -/
theorem normalized_gauss_reduction [Fintype A] [Fintype ((perp Q H) ⧸ isotropicCopy Q H)]
    (hi : ∀ h : H, Q h.val = 0) (hnd : Q.polarBilin.Nondegenerate) :
    normalizedGauss Q = normalizedGauss (reducedQuadratic Q H hi) := by
  have hc : (Fintype.card A : ℝ) = (Fintype.card H : ℝ)^2 *
      Fintype.card ((perp Q H) ⧸ isotropicCopy Q H) := by
    exact_mod_cast reduction_card Q H hi hnd
  have hs : Real.sqrt (Fintype.card A) = (Fintype.card H : ℝ) *
      Real.sqrt (Fintype.card ((perp Q H) ⧸ isotropicCopy Q H)) := by
    rw [hc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := H)
  unfold normalizedGauss
  rw [gauss_reduction Q H hi, hs, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact mul_div_mul_left _ _ hn

end IntegralLattices.QuadraticGaussReduction
