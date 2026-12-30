import IntegralLattices.IntegerNormTwo
import IntegralLattices.IntegralGramCoordinates
import IntegralLattices.PathCartanHarmonic

/-! The path Cartan lattice maps to the zero-sum integer lattice by
successive differences. Ordered pairs give explicit inverse root vectors. -/

namespace IntegralLattices.PathRootCoordinates

open scoped BigOperators

def edge (n : ℕ) (i : Fin n) (k : Fin (n+1)) : ℤ :=
  (if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)

def lift (n : ℕ) (x : Fin n → ℤ) (k : Fin (n+1)) : ℤ := ∑ i, x i * edge n i k

theorem edge_sum (n : ℕ) (i : Fin n) : ∑ k, edge n i k = 0 := by
  simp [edge, Finset.sum_sub_distrib]

theorem lift_sum (n : ℕ) (x : Fin n → ℤ) : ∑ k, lift n x k = 0 := by
  unfold lift
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, edge_sum, mul_zero, Finset.sum_const_zero]

theorem edge_gram (n : ℕ) (i j : Fin n) :
    (∑ k : Fin (n+1), (edge n i k : ℚ) * (edge n j k : ℚ)) =
      PathCartanHarmonic.pathCartan n i j := by
  simp [edge, mul_sub, mul_ite, Finset.sum_sub_distrib]
  simp [PathCartanHarmonic.pathCartan, Fin.ext_iff, eq_comm]
  split_ifs <;> ring

theorem lift_norm (n : ℕ) (x : Fin n → ℤ) :
    ((∑ k, lift n x k ^ 2 : ℤ) : ℚ) =
      IntegralGramCoordinates.pairing (PathCartanHarmonic.pathCartan n) x x := by
  simp only [Int.cast_sum, lift, Int.cast_mul, pow_two,
    Finset.sum_mul, Finset.mul_sum, IntegralGramCoordinates.pairing]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (x i : ℚ) * (x j : ℚ) * ∑ k, (edge n i k : ℚ) * (edge n j k : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [edge_gram]

theorem sum_at_index (n k : ℕ) (x : Fin n → ℤ) :
    (∑ i : Fin n, if i.val = k then x i else 0) =
      if h : k < n then x ⟨k, h⟩ else 0 := by
  by_cases hk : k < n
  · rw [dite_eq_left hk]
    refine (Finset.sum_eq_single (⟨k, hk⟩ : Fin n) ?_ ?_).trans ?_
    · intro i _ hi
      have hn : i.val ≠ k := fun h => hi (Fin.ext h)
      simp [hn]
    · simp
    · simp
  · rw [dite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i _
    have hn : i.val ≠ k := by intro h; exact hk (h ▸ i.isLt)
    simp [hn]

theorem lift_apply (n : ℕ) (x : Fin n → ℤ) (k : Fin (n+1)) :
    lift n x k = (if h : k.val < n then x ⟨k.val, h⟩ else 0) -
      (if h : 0 < k.val then x ⟨k.val-1, by omega⟩ else 0) := by
  have he : lift n x k =
      (∑ i : Fin n, if i.val = k.val then x i else 0) -
      (∑ i : Fin n, if i.val+1 = k.val then x i else 0) := by
    simp [lift, edge, mul_sub, mul_ite, Finset.sum_sub_distrib,
      Fin.ext_iff, eq_comm]
  rw [he, sum_at_index]
  congr 1
  by_cases hk : 0 < k.val
  · rw [dite_eq_left hk]
    have hiff (i : Fin n) : i.val+1 = k.val ↔ i.val = k.val-1 := by omega
    simp_rw [hiff]
    rw [sum_at_index, dite_eq_left (show k.val-1 < n by omega)]
  · rw [dite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i _
    have hn : i.val+1 ≠ k.val := by omega
    simp [hn]

theorem lift_injective (n : ℕ) : Function.Injective (lift n) := by
  intro x y h
  have he (k : ℕ) (hk : k < n) : x ⟨k, hk⟩ = y ⟨k, hk⟩ := by
    induction k with
    | zero =>
      have ht := congrFun h (⟨0, by omega⟩ : Fin (n+1))
      simpa [lift_apply, hk] using ht
    | succ k ih =>
      have ht := congrFun h (⟨k+1, by omega⟩ : Fin (n+1))
      have hi := ih (by omega)
      simp only [lift_apply, dite_eq_left hk, Nat.zero_lt_succ, ↓reduceDIte,
        Nat.add_sub_cancel] at ht
      omega
  funext i
  exact he i.val i.isLt

/-- Positive or negative consecutive blocks of ones, with endpoints a,b. -/
def interval (n : ℕ) (a b : Fin (n+1)) (i : Fin n) : ℤ :=
  (if a.val ≤ i.val then 1 else 0) - (if b.val ≤ i.val then 1 else 0)

theorem lift_interval (n : ℕ) (a b : Fin (n+1)) :
    lift n (interval n a b) = IntegerNormTwo.pairVector a b := by
  funext k
  rw [lift_apply]
  simp only [interval, IntegerNormTwo.pairVector, Fin.ext_iff]
  split_ifs <;> omega

end IntegralLattices.PathRootCoordinates
