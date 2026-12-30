import SRG88O5O11.ConfSearchCore
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The configuration search: linear algebra on lists

Vectors of the search are lists of 24 integers, matrices are lists of 24 columns (so that `x · A`
is 24 dot products).  `vm x A` is the row vector `x A`; `bil G x y = x G yᵀ`.  The bridge to
Mathlib: `toF`, `toM`, `toF_vm` (`x A` as `Matrix.vecMul`), `bil_eq`; invariance of `bil` under a
matrix `g` with `g G gᵀ = G` (`bil_vm_vm`).
-/

namespace SRG88O5O11.ConfSearch

open Matrix

/-- A vector of length 24 as a function. -/
def toF (x : List ℤ) : Fin 24 → ℤ := fun i => x.getD i 0

/-- The matrix with columns `A`. -/
def toM (A : List (List ℤ)) : Matrix (Fin 24) (Fin 24) ℤ := fun i j => (A.getD j []).getD i 0

/-- 24 columns of length 24. -/
def WF (A : List (List ℤ)) : Prop := A.length = 24 ∧ ∀ c ∈ A, c.length = 24

theorem sum_zipWith_mul : ∀ (n : ℕ) (x y : List ℤ), x.length = n → y.length = n →
    (List.zipWith (· * ·) x y).sum = ∑ i : Fin n, x.getD i 0 * y.getD i 0
  | 0, [], [], _, _ => by simp
  | n + 1, a :: x, b :: y, hx, hy => by
    rw [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      sum_zipWith_mul n x y (by simpa using hx) (by simpa using hy)]
    simp

theorem dot_eq (x y : List ℤ) (hx : x.length = 24) (hy : y.length = 24) :
    dot x y = ∑ i : Fin 24, toF x i * toF y i :=
  sum_zipWith_mul 24 x y hx hy

theorem getD_lt {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem vm_length (x : List ℤ) (A : List (List ℤ)) : (vm x A).length = A.length := List.length_map _

theorem toF_vm (x : List ℤ) (A : List (List ℤ)) (hx : x.length = 24) (hA : WF A) :
    toF (vm x A) = vecMul (toF x) (toM A) := by
  funext j
  have hj : (j : ℕ) < A.length := by rw [hA.1]; exact j.2
  have hc : (A.getD j []).length = 24 := by
    rw [getD_lt _ _ _ hj]
    exact hA.2 _ (List.getElem_mem hj)
  simp only [toF, vm, vecMul, dotProduct, toM]
  rw [getD_lt _ _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← getD_lt A [] _ hj, dot_eq x _ hx hc]
  rfl

theorem bil_eq (G : List (List ℤ)) (hG : WF G) (x y : List ℤ) (hx : x.length = 24)
    (hy : y.length = 24) : bil G x y = vecMul (toF x) (toM G) ⬝ᵥ toF y := by
  rw [bil, dot_eq _ _ (by rw [vm_length]; exact hG.1) hy, toF_vm x G hx hG]
  rfl

/-- **Invariance**: if `g G gᵀ = G` then `bil G (x g) (y g) = bil G x y`. -/
theorem bil_vm_vm (G g : List (List ℤ)) (hG : WF G) (hg : WF g)
    (hinv : toM g * toM G * (toM g)ᵀ = toM G) (x y : List ℤ) (hx : x.length = 24)
    (hy : y.length = 24) : bil G (vm x g) (vm y g) = bil G x y := by
  have hxg : (vm x g).length = 24 := by rw [vm_length]; exact hg.1
  have hyg : (vm y g).length = 24 := by rw [vm_length]; exact hg.1
  rw [bil_eq G hG _ _ hxg hyg, bil_eq G hG _ _ hx hy, toF_vm x g hx hg, toF_vm y g hy hg]
  rw [vecMul_vecMul, ← mulVec_transpose (toM g) (toF y), dotProduct_mulVec, vecMul_vecMul, hinv]

end SRG88O5O11.ConfSearch
