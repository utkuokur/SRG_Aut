import IntegralLattices.OrthogonalGauss
import IntegralLattices.UnaryEvenGauss

/-! The positive unary form `2*v*x*y` on `ℚ` (`form v`), and the Gauss sum of
`⟨2v⟩` divided by `√(2v)` (`normalizedUnary`). -/

namespace IntegralLattices.UnaryEvenLattice

open LinearMap (BilinForm)
open OrthogonalEvenSublattice OrthogonalGauss DiscriminantGroup DiscriminantNorm
  DiscriminantQuadratic EvenExtension EvenLatticeGaussTransfer GaussCharacter UnaryEvenGauss

def form (v : ℕ) : BilinForm ℚ ℚ := (2*(v : ℚ)) • LinearMap.mul ℚ ℚ

theorem form_apply (v : ℕ) (x y : ℚ) : form v x y = 2*(v : ℚ)*x*y := by
  change (2*(v : ℚ))*(x*y) = _
  ring

theorem form_symm (v : ℕ) : (form v).IsSymm := by
  constructor
  intro x y
  simp only [form_apply]
  ring

theorem form_nondegenerate (v : ℕ) [NeZero v] : (form v).Nondegenerate := by
  have hv : (v : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne v
  constructor
  · intro x hx
    have h := hx 1
    simpa [form_apply, hv] using h
  · intro x hx
    have h := hx 1
    simpa [form_apply, hv] using h

noncomputable def normalizedUnary (v : ℕ) [NeZero v] : ℂ :=
  gauss (unaryNorm v) / (Real.sqrt (2*(v : ℝ)) : ℂ)

end IntegralLattices.UnaryEvenLattice
