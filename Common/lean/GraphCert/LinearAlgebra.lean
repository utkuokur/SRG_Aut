import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

/-!
# The rank of an idempotent matrix

Over a field, the trace of an idempotent matrix is its rank.
-/

namespace GraphCert

open Matrix

/-- Over a field, the trace of an idempotent square matrix is its rank,
viewed as a field element. -/
theorem matrix_trace_eq_rank_of_idempotent
    {K n : Type*} [Field K] [Fintype n]
    (A : Matrix n n K) (hA : A * A = A) :
    A.trace = (A.rank : K) := by
  classical
  have hf : IsIdempotentElem A.toLin' := by
    change A.toLin'.comp A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, hA]
  have hp : LinearMap.IsProj (LinearMap.range A.toLin') A.toLin' :=
    LinearMap.IsIdempotentElem.isProj_range A.toLin' hf
  rw [← Matrix.trace_toLin'_eq A, hp.trace]
  congr 1

end GraphCert
