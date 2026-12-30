import KovalSRG69.Octads.Concrete

/-!
# Membership in the concrete Golay code by twelve parity checks

The concrete code `extendedBinaryGolayConcrete` of the vendored Sphere-Packing files is the range of the
systematic encoder `encode` with generator rows `row i = encode (Pi.single i 1)`.  The rows are pairwise
orthogonal (checked by `decide`), so the code is contained in its orthogonal; both have dimension 12, hence a word
lies in the code exactly when it is orthogonal to the twelve rows (`mem_concrete_iff`).
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-- The generator rows of the concrete code. -/
def row (i : Fin 12) : BinWord 24 := encode (Pi.single i 1)

theorem encode_eq_sum (m : Msg) : encode m = ∑ i, m i • row i := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, encode, parity]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k.1, hk⟩]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

/-- The rows are pairwise orthogonal (a finite check). -/
theorem dot_row_row : ∀ i j : Fin 12, dot (row i) (row j) = 0 := by
  decide

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → BinWord 24) (y : BinWord 24) :
    dot (∑ i ∈ s, f i) y = ∑ i ∈ s, dot (f i) y := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot_smul_left' (a : ZMod 2) (x y : BinWord 24) : dot (a • x) y = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem mem_concrete_iff (w : BinWord 24) :
    w ∈ extendedBinaryGolayConcrete ↔ ∀ i, dot w (row i) = 0 := by
  classical
  constructor
  · rintro ⟨m, rfl⟩ j
    rw [encode_eq_sum, dot_sum_left]
    exact Finset.sum_eq_zero fun i _ => by rw [dot_smul_left', dot_row_row, mul_zero]
  · intro hw
    have hlin := extendedBinaryGolayConcrete_linear
    let W : Submodule (ZMod 2) (BinWord 24) := LinearCode.submodule extendedBinaryGolayConcrete hlin
    let Bd := DotBilin.dotBilinForm 24
    have hle : W ≤ Bd.orthogonal W := by
      rintro x ⟨m, rfl⟩ y ⟨m', rfl⟩
      change dot (encode m') (encode m) = 0
      rw [encode_eq_sum m', dot_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dot_smul_left', encode_eq_sum, DotBilin.dot_comm, dot_sum_left]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
      rw [dot_smul_left', dot_row_row, mul_zero]
    have hV : Module.finrank (ZMod 2) (BinWord 24) = 24 := Module.finrank_fin_fun (ZMod 2)
    have hWfin : Module.finrank (ZMod 2) W = 12 := by
      have hc : Fintype.card W = 2 ^ 12 := by
        rw [← Nat.card_eq_fintype_card]
        exact (Nat.card_coe_set_eq extendedBinaryGolayConcrete).trans extendedBinaryGolayConcrete_card
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
      rw [hc, ZMod.card] at this
      exact (Nat.pow_right_injective le_rfl this).symm
    have horth := LinearMap.BilinForm.finrank_orthogonal (B := Bd) (DotBilin.dotBilinForm_nondegenerate 24) W
    rw [hV, hWfin] at horth
    have heq : W = Bd.orthogonal W :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [horth, hWfin])
    have : w ∈ Bd.orthogonal W := by
      rintro y ⟨m, rfl⟩
      change dot (encode m) w = 0
      rw [encode_eq_sum, dot_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dot_smul_left', DotBilin.dot_comm, hw, mul_zero]
    rw [← heq] at this
    exact this

end KovalSRG69.Octads
