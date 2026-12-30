import KovalSRG69.Space
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Trace

/-!
# The space has dimension 24

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 3: the vertex vectors span a
space of dimension 24 (`finrank_space`), they span it over `ℚ` (`eq_sum_vertex`), and the form is positive definite
(`form_self_pos`).

The matrix `P = (A + 3I)/8 − (5/184) J` maps `ℚ^V` into the space (`proj_mem_space`) and fixes every vector of the
space (`proj_of_mem`), so it is a projection onto the space (`proj_idempotent`, `range_proj`).  Its diagonal entries
are `3/8 − 5/184 = 8/23`, so its trace is `69 · 8/23 = 24` (`trace_projMatrix`); the trace of a projection is the
dimension of its image (`LinearMap.IsProj.trace`).
-/

namespace KovalSRG69

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-! ### The form is positive definite -/

omit [DecidableEq V] in
theorem dotProduct_self_pos {x : V → ℚ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact lt_of_le_of_ne h0 fun e => hx (dotProduct_self_eq_zero.1 e.symm)

omit [DecidableEq V] in
/-- **The form is positive definite** on `ℚ^V`: `(Σx)² ≤ 69 x·x` (Cauchy–Schwarz) gives
`⟨x, x⟩ ≥ (1/8 − 7·69/4232) x·x = (46/4232) x·x`. -/
theorem form_self_pos (h : Γ.IsSRGWith 69 20 7 5) {x : V → ℚ} (hx : x ≠ 0) : 0 < form x x := by
  have hcs : tot x * tot x ≤ 69 * (x ⬝ᵥ x) := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
    simpa [tot, dotProduct, card_univ, h.card, sq] using this
  have hp := dotProduct_self_pos hx
  rw [form_apply]
  nlinarith

/-! ### The projection onto the space -/

variable (Γ) in
/-- The matrix `(A + 3I)/8 − (5/184) J`. -/
def projMatrix : Matrix V V ℚ := fun i j => (Γ.adjMatrix ℚ i j + if i = j then 3 else 0) / 8 - 5 / 184

variable (Γ) in
/-- The projection onto the space. -/
def proj : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' (projMatrix Γ)

theorem proj_apply (x : V → ℚ) (i : V) :
    proj Γ x i = ((Γ.adjMatrix ℚ *ᵥ x) i + 3 * x i) / 8 - 5 / 184 * tot x := by
  have e : ∀ j, projMatrix Γ i j * x j =
      1 / 8 * (Γ.adjMatrix ℚ i j * x j) + 1 / 8 * (if i = j then 3 * x j else 0) - 5 / 184 * x j := by
    intro j
    simp only [projMatrix]
    split_ifs <;> ring
  simp only [proj, Matrix.toLin'_apply, mulVec, dotProduct, e, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_ite_eq, mem_univ, ite_true, tot]
  ring

/-- `P = (1/8) A + (3/8) I − (5/184) J`, as an identity of vectors. -/
theorem proj_eq (x : V → ℚ) :
    proj Γ x = (1 / 8 : ℚ) • (Γ.adjMatrix ℚ *ᵥ x) + (3 / 8 : ℚ) • x + fun _ => -(5 / 184 * tot x) := by
  funext i
  rw [proj_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem trace_projMatrix (h : Γ.IsSRGWith 69 20 7 5) : (projMatrix Γ).trace = 24 := by
  simp only [Matrix.trace, Matrix.diag, projMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false,
    ite_true, sum_const, card_univ, h.card, nsmul_eq_mul]
  norm_num

theorem tot_proj (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : tot (proj Γ x) = tot x := by
  rw [proj_eq, tot_add, tot_add, tot_smul, tot_smul, tot_adj h, tot_const h]
  ring

theorem proj_mem_space (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : proj Γ x ∈ space Γ := by
  rw [mem_space, tot_proj h]
  intro i
  conv_lhs => rw [proj_eq]
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adj_adj h, adj_const h, proj_apply]
  ring

theorem proj_of_mem {y : V → ℚ} (hy : y ∈ space Γ) : proj Γ y = y := by
  funext i
  rw [proj_apply, (mem_space Γ).1 hy i]
  ring

theorem proj_idempotent (h : Γ.IsSRGWith 69 20 7 5) : IsIdempotentElem (proj Γ) :=
  LinearMap.ext fun x => proj_of_mem (proj_mem_space h x)

theorem range_proj (h : Γ.IsSRGWith 69 20 7 5) : LinearMap.range (proj Γ) = space Γ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact proj_mem_space h x
  · intro y hy
    exact ⟨y, proj_of_mem hy⟩

/-- **The space of the vertex vectors has dimension 24.** -/
theorem finrank_space (h : Γ.IsSRGWith 69 20 7 5) : Module.finrank ℚ (space Γ) = 24 := by
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ (proj_idempotent h)).trace
  rw [proj, Matrix.trace_toLin'_eq, trace_projMatrix h, ← proj, range_proj h] at ht
  exact_mod_cast ht.symm

/-! ### The vertex vectors span the space -/

/-- Every vector of the space is a rational combination of the vertex vectors:
`y = (1/8) Σ_k y_k v_k − (7/184)(Σy) u`, where `u` lies in the vertex lattice (`u_mem_lattice`). -/
theorem eq_sum_vertex {y : V → ℚ} (hy : y ∈ space Γ) :
    y = (1 / 8 : ℚ) • ∑ k, y k • vertex Γ k - (7 / 184 * tot y) • (u : V → ℚ) := by
  rw [sum_smul_vertex, gram_of_mem Γ hy]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u]
  ring

end KovalSRG69
