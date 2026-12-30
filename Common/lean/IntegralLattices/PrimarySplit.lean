import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The parts killed by 4 and by 3 of a quadratic module killed by 12

For a quadratic module `Q : A → ℚ/ℤ`: an anisotropic form has no element of order 8
(`four_kills_of_eight`).  If `12 • A = 0`, then `A` is the orthogonal sum of `killedPart 4` and `killedPart 3`
(`primaryEquiv`, `primary_parts_orthogonal`, `quadratic_primary_sum`); `fourPartQuadratic` is the form on the part
killed by 4.
-/

namespace IntegralLattices.PrimarySplit

section Quadratic
variable {A N : Type*} [AddCommGroup A] [AddCommGroup N]
    (Q : QuadraticMap ℤ A N)

theorem twice_exponent_kills_value (n : ℤ) (x : A) (hx : n • x = 0) :
    (2*n) • Q x = 0 := by
  calc (2*n) • Q x = n • (Q x + Q x) := by module
       _ = Q.polarBilin (n • x) x := by
         rw [map_smul, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply,
           QuadraticMap.polar_self, two_nsmul]
       _ = 0 := by rw [hx]; simp

/-- Anisotropy rules out order-eight elements, without a classification
table or a signature calculation. -/
theorem four_kills_of_eight (ha : Q.Anisotropic) (x : A) (hx : (8 : ℤ) • x = 0) :
    (4 : ℤ) • x = 0 := by
  apply ha
  rw [Q.map_smul]
  simpa using twice_exponent_kills_value Q 8 x hx

end Quadratic

section Group
variable {A : Type*} [AddCommGroup A]

/-- The subgroup killed by n, represented with mathlib's linear kernel. -/
def killedPart (n : ℤ) : Submodule ℤ A :=
  LinearMap.ker (n • (LinearMap.id : A →ₗ[ℤ] A))

theorem four_three_intersection (x : A) (h4 : (4 : ℤ) • x = 0)
    (h3 : (3 : ℤ) • x = 0) : x = 0 := by
  calc x = (4 : ℤ) • x - (3 : ℤ) • x := by module
       _ = 0 := by rw [h4, h3]; simp

variable (hexp : ∀ x : A, (12 : ℤ) • x = 0)
include hexp

theorem four_part_projection (x : A) : (9 : ℤ) • x ∈ killedPart 4 := by
  change (4 : ℤ) • ((9 : ℤ) • x) = 0
  calc (4 : ℤ) • ((9 : ℤ) • x) = (3 : ℤ) • ((12 : ℤ) • x) := by module
       _ = 0 := by rw [hexp]; simp

theorem three_part_projection (x : A) : (4 : ℤ) • x ∈ killedPart 3 := by
  change (3 : ℤ) • ((4 : ℤ) • x) = 0
  simpa only [smul_smul] using! hexp x

theorem projection_sum (x : A) : (9 : ℤ) • x + (4 : ℤ) • x = x := by
  calc (9 : ℤ) • x + (4 : ℤ) • x = x + (12 : ℤ) • x := by module
       _ = x := by rw [hexp]; simp

/-- An explicit primary decomposition: x maps to (9x,4x); the inverse
adds the two components. No finite-group classification is invoked. -/
def primaryEquiv : A ≃ₗ[ℤ] killedPart (A := A) 4 × killedPart (A := A) 3 where
  toFun x := (⟨(9 : ℤ) • x, four_part_projection hexp x⟩,
    ⟨(4 : ℤ) • x, three_part_projection hexp x⟩)
  invFun p := p.1.val + p.2.val
  left_inv := projection_sum hexp
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change (9 : ℤ) • (p.1.val + p.2.val) = p.1.val
      have h4 := p.1.property
      have h3 := p.2.property
      change (4 : ℤ) • p.1.val = 0 at h4
      change (3 : ℤ) • p.2.val = 0 at h3
      calc (9 : ℤ) • (p.1.val+p.2.val) =
          p.1.val + (2 : ℤ) • ((4 : ℤ) • p.1.val) + (3 : ℤ) • ((3 : ℤ) • p.2.val) := by module
           _ = p.1.val := by rw [h4, h3]; simp
    · change (4 : ℤ) • (p.1.val + p.2.val) = p.2.val
      have h4 := p.1.property
      have h3 := p.2.property
      change (4 : ℤ) • p.1.val = 0 at h4
      change (3 : ℤ) • p.2.val = 0 at h3
      calc (4 : ℤ) • (p.1.val+p.2.val) =
          (4 : ℤ) • p.1.val + p.2.val + (3 : ℤ) • p.2.val := by module
           _ = p.2.val := by rw [h4, h3]; simp
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [smul_add]
  map_smul' k x := by
    apply Prod.ext <;> apply Subtype.ext
    · change (9 : ℤ) • (k • x) = k • ((9 : ℤ) • x)
      module
    · change (4 : ℤ) • (k • x) = k • ((4 : ℤ) • x)
      module

end Group

section Orthogonal
variable {A N : Type*} [AddCommGroup A] [AddCommGroup N]
    (Q : QuadraticMap ℤ A N)

theorem primary_parts_orthogonal (x : killedPart (A := A) 4) (y : killedPart (A := A) 3) :
    Q.polarBilin x.val y.val = 0 := by
  apply four_three_intersection
  · rw [← LinearMap.smul_apply, ← map_smul]
    have hx : (4 : ℤ) • x.val = 0 := x.property
    rw [hx]; simp
  · rw [← map_smul]
    have hy : (3 : ℤ) • y.val = 0 := y.property
    rw [hy]; simp

theorem quadratic_primary_sum (x : killedPart (A := A) 4) (y : killedPart (A := A) 3) :
    Q (x.val+y.val) = Q x.val + Q y.val := by
  have h := primary_parts_orthogonal Q x y
  change Q (x.val+y.val)-Q x.val-Q y.val = 0 at h
  exact sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using h)

def fourPartQuadratic : QuadraticMap ℤ (killedPart (A := A) 4) N :=
  Q.comp (killedPart 4).subtype

end Orthogonal

end IntegralLattices.PrimarySplit
