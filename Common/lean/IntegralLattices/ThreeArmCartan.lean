import IntegralLattices.PathCartanHarmonic
import IntegralLattices.ThreeArmLengths

/-! An explicit matrix and harmonic vector for a center with three arms.
Positive definiteness forces the strict reciprocal inequality. -/

namespace IntegralLattices.ThreeArmCartan

open scoped Matrix BigOperators
open PathCartanHarmonic

abbrev Vertex (len : Fin 3 → ℕ) := Option (Σ r : Fin 3, Fin (len r))

def matrix (len : Fin 3 → ℕ) : Matrix (Vertex len) (Vertex len) ℚ
  | none, none => 2
  | none, some a => if a.2.val = 0 then -1 else 0
  | some a, none => if a.2.val = 0 then -1 else 0
  | some a, some b => if a.1 = b.1 then
      (if a.2.val = b.2.val then 2 else 0) -
      (if b.2.val = a.2.val+1 then 1 else 0) -
      (if b.2.val+1 = a.2.val then 1 else 0) else 0

def harmonic (len : Fin 3 → ℕ) : Vertex len → ℚ
  | none => 1
  | some a => weight (len a.1) a.2

theorem harmonic_ne_zero (len : Fin 3 → ℕ) : harmonic len ≠ 0 := by
  intro h
  have := congrFun h none
  norm_num [harmonic] at this

theorem matrix_same_arm (len : Fin 3 → ℕ) (r : Fin 3) (i j : Fin (len r)) :
    matrix len (some ⟨r, i⟩) (some ⟨r, j⟩) = pathCartan (len r) i j := by
  simp [matrix, pathCartan, Fin.ext_iff]

theorem matrix_different_arm (len : Fin 3 → ℕ) {r s : Fin 3} (hrs : r ≠ s)
    (i : Fin (len r)) (j : Fin (len s)) :
    matrix len (some ⟨r, i⟩) (some ⟨s, j⟩) = 0 := by simp [matrix, hrs]

theorem harmonic_mul_arm (len : Fin 3 → ℕ) (r : Fin 3) (i : Fin (len r)) :
    (matrix len *ᵥ harmonic len) (some ⟨r, i⟩) = 0 := by
  have hs : (∑ s : Fin 3, ∑ j : Fin (len s),
      matrix len (some ⟨r, i⟩) (some ⟨s, j⟩) * harmonic len (some ⟨s, j⟩)) =
      (pathCartan (len r) *ᵥ weight (len r)) i := by
    rw [Finset.sum_eq_single r]
    · simp only [matrix_same_arm, harmonic, Matrix.mulVec, dotProduct]
    · intro s _ hsr
      simp [matrix_different_arm len hsr.symm]
    · simp
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  rw [hs, pathCartan_mul_weight]
  simp only [matrix, harmonic]
  split_ifs <;> norm_num

theorem harmonic_mul_center (len : Fin 3 → ℕ) (hl : ∀ r, 0 < len r) :
    (matrix len *ᵥ harmonic len) none = (∑ r : Fin 3, 1 / ((len r : ℚ)+1)) - 1 := by
  have hs (r : Fin 3) : (∑ i : Fin (len r),
      matrix len none (some ⟨r, i⟩) * harmonic len (some ⟨r, i⟩)) =
        -levelWeight (len r) 0 := by
    calc
      _ = -∑ i : Fin (len r), if i.val = 0 then weight (len r) i else 0 := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [matrix, harmonic]
        split_ifs <;> ring
      _ = _ := by simp only [weight, sum_coordinate, ite_eq_left (hl r)]
  have hf (r : Fin 3) : levelWeight (len r) 0 = 1 - 1 / ((len r : ℚ)+1) := by
    simp only [levelWeight, Nat.cast_zero, sub_zero]
    have hd : (len r : ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  simp_rw [hs, hf]
  simp [matrix, harmonic, Finset.sum_sub_distrib]
  ring

theorem harmonic_energy (len : Fin 3 → ℕ) (hl : ∀ r, 0 < len r) :
    star (harmonic len) ⬝ᵥ (matrix len *ᵥ harmonic len) =
      (∑ r : Fin 3, 1 / ((len r : ℚ)+1)) - 1 := by
  simp only [star_trivial, dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  simp [harmonic_mul_arm, harmonic_mul_center len hl, harmonic]

theorem reciprocal_of_posDef (len : Fin 3 → ℕ) (hl : ∀ r, 0 < len r)
    (hp : (matrix len).PosDef) : 1 < ∑ r : Fin 3, 1 / ((len r : ℚ)+1) := by
  have h := hp.dotProduct_mulVec_pos (harmonic_ne_zero len)
  rw [harmonic_energy len hl] at h
  linarith

theorem sorted_lengths_of_posDef {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : (matrix ![a, b, c]).PosDef) : ThreeArmLengths.Allowed a b c := by
  have hl : ∀ r, 0 < (![a, b, c] : Fin 3 → ℕ) r := by
    intro r
    fin_cases r <;> simp <;> omega
  have h := reciprocal_of_posDef ![a, b, c] hl hp
  apply ThreeArmLengths.allowed_of_reciprocal ha hab hbc
  simpa [Fin.sum_univ_succ, add_assoc] using h

end IntegralLattices.ThreeArmCartan
