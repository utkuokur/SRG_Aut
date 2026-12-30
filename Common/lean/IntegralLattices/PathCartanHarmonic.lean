import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-! Exact harmonic vectors for the tridiagonal path Cartan matrix.
The extended weight is zero just beyond the last vertex. -/

namespace IntegralLattices.PathCartanHarmonic

open scoped Matrix BigOperators

def levelWeight (n k : ℕ) : ℚ := ((n : ℚ) - k) / (n + 1)

def weight (n : ℕ) (i : Fin n) : ℚ := levelWeight n i.val

def pathCartan (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  (if i = j then 2 else 0) - (if j.val = i.val + 1 then 1 else 0) -
    (if j.val + 1 = i.val then 1 else 0)

theorem sum_coordinate (n k : ℕ) (f : ℕ → ℚ) :
    (∑ j : Fin n, if j.val = k then f j.val else 0) = if k < n then f k else 0 := by
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    let a : Fin n := ⟨k, hk⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro b _ hba
      have hb : b.val ≠ k := by intro he; exact hba (Fin.ext he)
      simp [hb]
    · simp
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ k := by intro he; exact hk (he ▸ j.isLt)
    simp [hj]

theorem levelWeight_last (n : ℕ) : levelWeight n n = 0 := by simp [levelWeight]

theorem successor_sum (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, if j.val = i.val+1 then weight n j else 0) =
      levelWeight n (i.val+1) := by
  simp only [weight, sum_coordinate]
  split_ifs with h
  · rfl
  · have he : i.val+1 = n := by omega
    simp [he, levelWeight_last]

theorem predecessor_sum (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, if j.val+1 = i.val then weight n j else 0) =
      if i.val = 0 then 0 else levelWeight n (i.val-1) := by
  by_cases hi : i.val = 0
  · simp [hi]
  · have he (j : Fin n) : (j.val+1 = i.val) ↔ j.val = i.val-1 := by omega
    simp_rw [he]
    simp only [weight, sum_coordinate, ite_eq_right hi, ite_eq_left (show i.val-1 < n by omega)]

theorem pathCartan_mul_weight (n : ℕ) (i : Fin n) :
    (pathCartan n *ᵥ weight n) i = if i.val = 0 then 1 else 0 := by
  have he : (pathCartan n *ᵥ weight n) i = 2 * weight n i -
      (∑ j : Fin n, if j.val = i.val+1 then weight n j else 0) -
      (∑ j : Fin n, if j.val+1 = i.val then weight n j else 0) := by
    simp [Matrix.mulVec, dotProduct, pathCartan, sub_mul, ite_mul,
      Finset.sum_sub_distrib]
  rw [he, successor_sum, predecessor_sum]
  have hd : (n : ℚ) + 1 ≠ 0 := by positivity
  by_cases hi : i.val = 0
  · simp [hi, weight, levelWeight]
    field_simp
    ring
  · have hcast : ((i.val-1 : ℕ) : ℚ) = (i.val : ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
      norm_num
    simp [hi, weight, levelWeight, hcast]
    field_simp
    ring

end IntegralLattices.PathCartanHarmonic
