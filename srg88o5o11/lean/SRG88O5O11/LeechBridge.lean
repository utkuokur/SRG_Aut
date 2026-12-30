import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# From rational lattices to lattices in Euclidean space

`exists_inner_eq`: a finite-dimensional rational space with a positive definite symmetric bilinear form
`B` maps additively into `EuclideanSpace ℝ (Fin n)` (`n` its dimension) with `⟪φ x, φ y⟫ = B x y`:
take a `B`-orthogonal basis `u` (Mathlib, `exists_orthogonal_basis`) and send `x` to the vector
`(√(B uᵢ uᵢ) · cᵢ(x))ᵢ` of its scaled coordinates.  No positive definiteness over `ℝ` is needed.

Use: the vendored Leech uniqueness (`LeechRootless.lean`) is stated for lattices in `ℝ²⁴`; our lattices
are `ℤ`-submodules of rational spaces with a form (the framework of IntegralLattices).
-/

namespace SRG88O5O11.LeechBridge

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

omit [FiniteDimensional ℚ E] in
/-- The form in coordinates of an orthogonal basis. -/
theorem form_eq_sum_of_orthogonal {n : ℕ} {B : BilinForm ℚ E} (u : Module.Basis (Fin n) ℚ E)
    (hu : B.IsOrthoᵢ u) (x y : E) :
    B x y = ∑ i, u.repr x i * u.repr y i * B (u i) (u i) := by
  conv_lhs => rw [← u.sum_repr x, ← u.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hu hji]
    ring
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **A positive definite rational space embeds isometrically into Euclidean space.** -/
theorem exists_inner_eq {n : ℕ} (hn : Module.finrank ℚ E = n) {B : BilinForm ℚ E} (hsym : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) :
    ∃ φ : E →+ EuclideanSpace ℝ (Fin n), ∀ x y, inner ℝ (φ x) (φ y) = ((B x y : ℚ) : ℝ) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨u0, hu0⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hsym)
  set u : Module.Basis (Fin n) ℚ E := u0.reindex (finCongr hn) with hudef
  have hu : B.IsOrthoᵢ u := by
    intro i j hij
    show B (u0.reindex (finCongr hn) i) (u0.reindex (finCongr hn) j) = 0
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hu0 (fun h => hij ((finCongr hn).symm.injective h))
  set d : Fin n → ℚ := fun i => B (u i) (u i) with hd
  have hdpos : ∀ i, 0 < d i := fun i => hpos (u i) (u.ne_zero i)
  let φ : E →+ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => Real.sqrt (d i) * ((u.repr x i : ℚ) : ℝ))
      map_zero' := by
        ext i
        simp
      map_add' := fun x y => by
        ext i
        simp only [map_add, Finsupp.add_apply, Rat.cast_add, PiLp.add_apply, mul_add] }
  refine ⟨φ, fun x y => ?_⟩
  rw [form_eq_sum_of_orthogonal u hu x y]
  simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, EuclideanSpace.inner_toLp_toLp, dotProduct,
    star_trivial]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Real.sqrt (d i : ℝ) * Real.sqrt (d i : ℝ) = (d i : ℝ) :=
    Real.mul_self_sqrt (by exact_mod_cast (hdpos i).le)
  simp only [hd] at hs ⊢
  linear_combination ((u.repr x i : ℝ) * (u.repr y i : ℝ)) * hs

end SRG88O5O11.LeechBridge
