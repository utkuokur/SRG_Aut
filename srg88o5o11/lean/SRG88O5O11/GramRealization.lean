import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A positive definite matrix is `A Aᵀ`

`exists_mul_transpose_eq`: a positive definite real matrix `S` is `A Aᵀ` for a real matrix `A`
(from the LDL decomposition `S = L D Lᵀ` of Mathlib: `A = L · diag (√d)`, the entries `d i` of `D`
are positive because they are values of the quadratic form of `S` at the nonzero rows of `L⁻¹`).

So the rows of `A` are vectors of `ℝⁿ` with Gram matrix `S`.  Use: an even unimodular lattice given
by a rational Gram matrix becomes a lattice in `ℝ²⁴`, the setting of the vendored Leech uniqueness
(`LeechRootless.lean`).
-/

namespace SRG88O5O11.GramRealization

open Matrix

variable {n : ℕ}

theorem diagEntries_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) :
    0 < LDL.diagEntries hS i := by
  set x := LDL.lowerInv hS i with hxdef
  have hx : x ≠ 0 := by
    intro h0
    have hdet : (LDL.lowerInv hS).det ≠ 0 := by
      have := (LDL.invertibleLowerInv hS)
      exact (isUnit_det_of_invertible (LDL.lowerInv hS)).ne_zero
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero i (fun j => by rw [← hxdef, h0]; rfl))
  have h := hS.dotProduct_mulVec_pos hx
  have heq : LDL.diagEntries hS i = star x ⬝ᵥ (S *ᵥ x) := by
    simp only [LDL.diagEntries, EuclideanSpace.inner_toLp_toLp, star_trivial, hxdef]
    rw [dotProduct_comm]
  rw [heq]
  exact h

/-- **A positive definite real matrix is `A Aᵀ`.** -/
theorem exists_mul_transpose_eq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A * Aᵀ = S := by
  set d := LDL.diagEntries hS
  refine ⟨LDL.lower hS * diagonal (fun i => Real.sqrt (d i)), ?_⟩
  have hsq : diagonal (fun i => Real.sqrt (d i)) * diagonal (fun i => Real.sqrt (d i)) =
      LDL.diag hS := by
    rw [diagonal_mul_diagonal, LDL.diag]
    congr 1
    funext i
    exact Real.mul_self_sqrt (diagEntries_pos hS i).le
  have hT : (LDL.lower hS)ᴴ = (LDL.lower hS)ᵀ := conjTranspose_eq_transpose_of_trivial _
  calc LDL.lower hS * diagonal (fun i => Real.sqrt (d i)) *
        (LDL.lower hS * diagonal (fun i => Real.sqrt (d i)))ᵀ
      = LDL.lower hS * (diagonal (fun i => Real.sqrt (d i)) *
          diagonal (fun i => Real.sqrt (d i))) * (LDL.lower hS)ᵀ := by
        rw [transpose_mul, diagonal_transpose]
        simp only [Matrix.mul_assoc]
    _ = S := by rw [hsq, ← hT, LDL.lower_conj_diag]

end SRG88O5O11.GramRealization
