import SRG88O5O11.CensusOrbit

/-!
# A rational square root of the census form

The form `T = 3 − A + J` of a strongly regular graph with parameters `(88, 27, 6, 9)` has the
eigenvalues 64, 9 and 0, and

  `T = S²`  with  `S = (11 T − 5 J) / 33`      (`censusRoot_mul_self`).

So the vertices are the columns of the rational symmetric matrix `S`: vectors in `ℚ⁸⁸` with the
ordinary dot product whose Gram matrix is `T`.  This realizes the lattice of the vertex vectors, and
with it the census lattice of the orbit sums, inside a positive definite
space.
-/

namespace SRG88O5O11

open Finset

section CensusRealization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `S = (11 T − 5 J) / 33`, a rational square root of the census form. -/
def censusRoot : Matrix V V ℚ := Matrix.of fun x y => (11 * (censusForm G x y : ℚ) - 5) / 33

omit [Fintype V] in
theorem censusRoot_apply (x y : V) : censusRoot G x y = (11 * (censusForm G x y : ℚ) - 5) / 33 := rfl

omit [Fintype V] in
theorem censusRoot_symm (x y : V) : censusRoot G x y = censusRoot G y x := by
  rw [censusRoot_apply, censusRoot_apply, (censusForm_isSymm G).apply y x]

variable {G}

/-- The rows of the form sum to 64. -/
theorem sum_censusForm_row (hG : G.IsSRGWith 88 27 6 9) (x : V) : ∑ z, censusForm G x z = 64 := by
  have h := congrFun (censusForm_mulVec_one hG) x
  simpa [Matrix.mulVec, dotProduct] using h

/-- The entries of `T² = 9T + 40J`. -/
theorem sum_censusForm_mul (hG : G.IsSRGWith 88 27 6 9) (x y : V) :
    ∑ z, censusForm G x z * censusForm G z y = 9 * censusForm G x y + 40 := by
  have h := congrFun (congrFun (censusForm_mul_self hG) x) y
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, allOnes_apply] at h
  rw [h]
  simp

/-- **`S² = T`.** -/
theorem censusRoot_mul_self (hG : G.IsSRGWith 88 27 6 9) (x y : V) :
    ∑ z, censusRoot G x z * censusRoot G z y = (censusForm G x y : ℚ) := by
  have h2 : (∑ z, (censusForm G x z : ℚ) * (censusForm G z y : ℚ)) = 9 * (censusForm G x y : ℚ) + 40 := by
    exact_mod_cast sum_censusForm_mul hG x y
  have hr : (∑ z, (censusForm G x z : ℚ)) = 64 := by
    exact_mod_cast sum_censusForm_row hG x
  have hc : (∑ z, (censusForm G z y : ℚ)) = 64 := by
    have h' : ∑ z, censusForm G z y = 64 := by
      rw [← sum_censusForm_row hG y]
      exact Finset.sum_congr rfl fun z _ => (censusForm_isSymm G).apply y z
    exact_mod_cast h'
  have hcard : (∑ _z : V, (1 : ℚ)) = 88 := by
    simp [Finset.card_univ, hG.card]
  have e : ∀ z, censusRoot G x z * censusRoot G z y =
      (121 * ((censusForm G x z : ℚ) * (censusForm G z y : ℚ)) - 55 * (censusForm G x z : ℚ)
        - 55 * (censusForm G z y : ℚ) + 25 * 1) * (1 / 1089) := by
    intro z
    rw [censusRoot_apply, censusRoot_apply]
    ring
  simp only [e]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h2, hr, hc, hcard]
  ring

end CensusRealization

end SRG88O5O11
