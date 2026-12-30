import IntegralLattices.IntegralGramCoordinates
import IntegralLattices.ThreeArmCartan

/-! Removing the last vertex of the long arm of `![1, 2, k+1]` gives the
`![1, 2, k]` diagram: its norm-two codes are exactly the codes of the
longer diagram vanishing at that vertex. This is the principal-submatrix
step behind the `E_7` and `E_6` counts. -/

namespace IntegralLattices.ThreeArmRestrict

open ThreeArmCartan IntegralGramCoordinates

variable (k : ℕ)

theorem len_le (r : Fin 3) : (![1, 2, k] : Fin 3 → ℕ) r ≤ (![1, 2, k+1] : Fin 3 → ℕ) r := by
  fin_cases r <;> simp

/-- Include the shorter vertex type into the longer one, arm by arm. -/
def incl : Vertex ![1, 2, k] → Vertex ![1, 2, k+1]
  | none => none
  | some ⟨r, i⟩ => some ⟨r, Fin.castLE (len_le k r) i⟩

/-- The last vertex of the long arm. -/
def last : Vertex ![1, 2, k+1] := some ⟨2, ⟨k, by show k < k + 1; omega⟩⟩

theorem incl_some (r : Fin 3) (i : Fin ((![1, 2, k] : Fin 3 → ℕ) r)) :
    incl k (some ⟨r, i⟩) = some ⟨r, Fin.castLE (len_le k r) i⟩ := rfl

theorem incl_injective : Function.Injective (incl k) := by
  intro x y hxy
  rcases x with _ | ⟨r, i⟩ <;> rcases y with _ | ⟨s, j⟩
  · rfl
  · exact absurd hxy (by simp [incl])
  · exact absurd hxy (by simp [incl])
  · simp only [incl_some, Option.some.injEq, Sigma.mk.injEq] at hxy
    obtain ⟨hrs, hij⟩ := hxy
    subst hrs
    have h := eq_of_heq hij
    rw [Fin.ext_iff, Fin.val_castLE, Fin.val_castLE] at h
    rw [Fin.ext h]

theorem incl_ne_last (x : Vertex ![1, 2, k]) : incl k x ≠ last k := by
  rcases x with _ | ⟨r, i⟩
  · simp [incl, last]
  · intro h
    simp only [incl_some, last, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hr, hi⟩ := h
    subst hr
    have h := eq_of_heq hi
    rw [Fin.ext_iff, Fin.val_castLE] at h
    have hi := i.isLt
    simp at hi
    simp at h
    omega

theorem eq_last_or_mem_range (y : Vertex ![1, 2, k+1]) :
    y = last k ∨ ∃ x, incl k x = y := by
  rcases y with _ | ⟨r, j⟩
  · exact Or.inr ⟨none, rfl⟩
  · have hj := j.isLt
    by_cases hlast : r = 2 ∧ j.val = k
    · left
      obtain ⟨hr, hjk⟩ := hlast
      subst hr
      simp only [last, Option.some.injEq, Sigma.mk.injEq, true_and]
      exact heq_of_eq (Fin.ext hjk)
    · right
      have hlt : j.val < (![1, 2, k] : Fin 3 → ℕ) r := by
        fin_cases r <;> simp at hj hlast ⊢ <;> omega
      refine ⟨some ⟨r, ⟨j.val, hlt⟩⟩, ?_⟩
      simp only [incl_some, Option.some.injEq, Sigma.mk.injEq, true_and]
      exact heq_of_eq (Fin.ext (by simp))

/-- The longer vertex type is the shorter one plus the last vertex. -/
noncomputable def splitEquiv : Vertex ![1, 2, k] ⊕ Unit ≃ Vertex ![1, 2, k+1] :=
  Equiv.ofBijective (Sum.elim (incl k) (fun _ => last k)) ⟨by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (incl_injective k hab)
    · exact absurd hab (incl_ne_last k a)
    · exact absurd hab.symm (incl_ne_last k b)
    · rfl, by
    intro y
    rcases eq_last_or_mem_range k y with h | ⟨x, hx⟩
    · exact ⟨Sum.inr (), h.symm⟩
    · exact ⟨Sum.inl x, hx⟩⟩

theorem splitEquiv_inl (x : Vertex ![1, 2, k]) : splitEquiv k (Sum.inl x) = incl k x := rfl
theorem splitEquiv_inr (u : Unit) : splitEquiv k (Sum.inr u) = last k := rfl

/-- The shorter matrix is the principal submatrix on the included vertices. -/
theorem matrix_incl (x y : Vertex ![1, 2, k]) :
    matrix ![1, 2, k+1] (incl k x) (incl k y) = matrix ![1, 2, k] x y := by
  rcases x with _ | ⟨r, i⟩ <;> rcases y with _ | ⟨s, j⟩
  · rfl
  · simp [incl, matrix]
  · simp [incl, matrix]
  · by_cases hrs : r = s
    · subst hrs
      rw [incl_some, incl_some, matrix_same_arm, matrix_same_arm]
      simp only [PathCartanHarmonic.pathCartan, Fin.ext_iff, Fin.val_castLE]
    · rw [incl_some, incl_some, matrix_different_arm _ hrs, matrix_different_arm _ hrs]

/-- A code vanishing at the last vertex has the pairing of its restriction. -/
theorem pairing_of_last_zero (y : Vertex ![1, 2, k+1] → ℤ) (hy : y (last k) = 0) :
    pairing (matrix ![1, 2, k+1]) y y = pairing (matrix ![1, 2, k]) (y ∘ incl k) (y ∘ incl k) := by
  unfold pairing
  have hinner : ∀ a : Vertex ![1, 2, k+1],
      ∑ b, (y a : ℚ) * (y b : ℚ) * matrix ![1, 2, k+1] a b =
        ∑ b', (y a : ℚ) * (y (incl k b') : ℚ) * matrix ![1, 2, k+1] a (incl k b') := by
    intro a
    rw [← (splitEquiv k).sum_comp, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, splitEquiv_inl, splitEquiv_inr, hy, Int.cast_zero, mul_zero,
      zero_mul, add_zero]
  simp_rw [hinner]
  rw [← (splitEquiv k).sum_comp, Fintype.sum_sum_type]
  simp only [splitEquiv_inl, splitEquiv_inr, hy, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Function.comp_apply, matrix_incl]

/-- Extension by zero at the last vertex. -/
noncomputable def extendZero (x : Vertex ![1, 2, k] → ℤ) : Vertex ![1, 2, k+1] → ℤ :=
  Function.extend (incl k) x (fun _ => 0)

theorem extendZero_incl (x : Vertex ![1, 2, k] → ℤ) (a : Vertex ![1, 2, k]) :
    extendZero k x (incl k a) = x a :=
  (incl_injective k).extend_apply x _ a

theorem extendZero_last (x : Vertex ![1, 2, k] → ℤ) : extendZero k x (last k) = 0 := by
  unfold extendZero
  rw [Function.extend_apply']
  rintro ⟨a, ha⟩
  exact incl_ne_last k a ha

theorem extendZero_restrict (y : Vertex ![1, 2, k+1] → ℤ) (hy : y (last k) = 0) :
    extendZero k (y ∘ incl k) = y := by
  funext z
  rcases eq_last_or_mem_range k z with h | ⟨a, rfl⟩
  · rw [h, extendZero_last, hy]
  · rw [extendZero_incl]
    rfl

/-- The code equivalence for the long-arm restriction: extension by zero
at the last vertex, with restriction as inverse. -/
noncomputable def restrictEquiv :
    {x : Vertex ![1, 2, k] → ℤ // pairing (matrix ![1, 2, k]) x x = 2} ≃
      {y : Vertex ![1, 2, k+1] → ℤ //
        pairing (matrix ![1, 2, k+1]) y y = 2 ∧ y (last k) = 0} where
  toFun x := ⟨extendZero k x.val, by
    rw [pairing_of_last_zero k _ (extendZero_last k x.val)]
    have h : extendZero k x.val ∘ incl k = x.val := by
      funext a
      exact extendZero_incl k x.val a
    rw [h]
    exact x.property, extendZero_last k x.val⟩
  invFun y := ⟨y.val ∘ incl k, by
    rw [← pairing_of_last_zero k y.val y.property.2]
    exact y.property.1⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    exact extendZero_incl k x.val a
  right_inv y := by
    apply Subtype.ext
    exact extendZero_restrict k y.val y.property.2

theorem restrictEquiv_apply_val
    (x : {x : Vertex ![1, 2, k] → ℤ // pairing (matrix ![1, 2, k]) x x = 2}) :
    (restrictEquiv k x).val = extendZero k x.val := rfl

end IntegralLattices.ThreeArmRestrict
