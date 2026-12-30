import IntegralLattices.UnaryEvenLattice
import Mathlib.Data.Nat.Squarefree

/-!
# The normalized Gauss sum of `⟨2v⟩`

`normalizedUnary v` is the Gauss sum of `⟨2v⟩` divided by `√(2v)`.  The evaluation `SignedEvaluation v` says that it is
`ζ₈` (`signedEvaluation_iff_normalized`).
-/

namespace IntegralLattices.UnaryEvenGaussSquare

open UnaryEvenGauss UnaryEvenLattice GaussCharacter DiscriminantGroup EvenExtension
  OrthogonalEvenSublattice EvenLatticeGaussTransfer

theorem sqrt_ne_zero (v : ℕ) [NeZero v] : (Real.sqrt (2*(v : ℝ)) : ℂ) ≠ 0 := by
  have hp : 0 < (v : ℝ) := by exact_mod_cast NeZero.pos v
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2*(v : ℝ))))

theorem signedEvaluation_iff_normalized (v : ℕ) [NeZero v] :
    SignedEvaluation v ↔ normalizedUnary v = zeta := by
  rw [normalizedUnary, div_eq_iff (sqrt_ne_zero v)]
  rfl

end IntegralLattices.UnaryEvenGaussSquare
