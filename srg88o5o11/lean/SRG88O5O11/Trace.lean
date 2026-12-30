import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The trace of a frame identity

Let `B` be a nondegenerate symmetric bilinear form on a finite-dimensional rational vector space
`V`.  If vectors `v k` with weights `c k` satisfy `Σ c k ⟨v k, x⟩² = λ ⟨x, x⟩` for all `x`, then

  `Σ c k ⟨v k, v k⟩ = λ dim V`

(`trace_identity`: polarise, and sum over a basis and its dual basis).
-/

namespace SRG88O5O11

open Module
open LinearMap (BilinForm)

theorem trace_identity {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (B : BilinForm ℚ V) (hB : B.Nondegenerate) (hsymm : ∀ x y, B x y = B y x) {ι : Type*}
    [Fintype ι] (v : ι → V) (c : ι → ℚ) (lam : ℚ)
    (h : ∀ x, ∑ k, c k * (B (v k) x) ^ 2 = lam * B x x) :
    ∑ k, c k * B (v k) (v k) = lam * finrank ℚ V := by
  -- the polarised identity
  have hpol : ∀ x y, ∑ k, c k * (B (v k) x * B (v k) y) = lam * B x y := by
    intro x y
    have h1 := h (x + y)
    have h2 := h x
    have h3 := h y
    have e : ∑ k, c k * (B (v k) (x + y)) ^ 2 =
        ∑ k, c k * (B (v k) x) ^ 2 + ∑ k, c k * (B (v k) y) ^ 2 +
          2 * ∑ k, c k * (B (v k) x * B (v k) y) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_add]
      ring
    rw [e, h2, h3] at h1
    have e2 : B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
      simp only [map_add, LinearMap.add_apply]
      rw [hsymm y x]
      ring
    rw [e2] at h1
    linarith
  -- a basis and its dual basis
  let b := Module.finBasis ℚ V
  let d := B.dualBasis hB b
  have hself : ∀ z : V, B z z = ∑ j, B z (b j) * B z (d j) := by
    intro z
    have hz : z = ∑ j, B z (b j) • d j := by
      conv_lhs => rw [← d.sum_repr z]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [BilinForm.dualBasis_repr_apply]
    have h1 : B z z = B z (∑ j, B z (b j) • d j) := by rw [← hz]
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hbd : ∀ j, B (b j) (d j) = 1 := by
    intro j
    rw [hsymm, BilinForm.apply_dualBasis_left, ite_eq_left rfl]
  calc ∑ k, c k * B (v k) (v k)
      = ∑ k, c k * ∑ j, B (v k) (b j) * B (v k) (d j) := by
        exact Finset.sum_congr rfl fun k _ => by rw [hself]
    _ = ∑ j, ∑ k, c k * (B (v k) (b j) * B (v k) (d j)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ _j : Fin (finrank ℚ V), lam := by
        exact Finset.sum_congr rfl fun j _ => by rw [hpol, hbd, mul_one]
    _ = lam * finrank ℚ V := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end SRG88O5O11
