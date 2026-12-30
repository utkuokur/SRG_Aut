import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import GraphCert.LinearAlgebra

/-!
# Idempotent matrices over a field

Two facts of linear algebra used by the rank-three argument:

* an idempotent matrix has trace equal to its rank, as an element of the field: this is
  `GraphCert.matrix_trace_eq_rank_of_idempotent` of the shared library;
* `det_submatrix_eq_zero_of_rank_lt`: a square submatrix of size larger than the rank has
  determinant zero.
-/

namespace SRG88O5O11

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n]

/-- A square submatrix with more rows than the rank of the matrix has determinant zero. -/
theorem det_submatrix_eq_zero_of_rank_lt {t : ℕ} (A : Matrix n n K) (r c : Fin t → n)
    (h : A.rank < t) : (A.submatrix r c).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (A.submatrix r c) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have h1 := Matrix.rank_of_isUnit _ hunit
  have h2 := Matrix.rank_submatrix_le A r c
  rw [h1, Fintype.card_fin] at h2
  omega

end SRG88O5O11
