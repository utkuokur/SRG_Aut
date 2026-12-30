import IntegralLattices.DiscriminantNorm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The discriminant form as a quadratic map

`quadratic B hsym M heven` is the norm `halfNorm` of `DiscriminantNorm` as a quadratic map `Disc B M
→ ℚ/ℤ` over `ℤ` in the sense of Mathlib (`quadratic_apply`).  Its polar form is the class of `B x y`
(`polar_classOf`), which is additive and homogeneous in the first argument (`polar_add_left`,
`polar_zsmul_left`).
-/

namespace IntegralLattices.DiscriminantQuadratic

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm EvenExtension

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (hsym : B.IsSymm) (M : Submodule ℤ E) (heven : EvenOn B M)

theorem polar_classOf (x y : B.dualSubmodule M) :
    QuadraticMap.polar (halfNorm B hsym M heven) (classOf B M x) (classOf B M y) =
      integerClass (B x.val y.val) := by
  rw [QuadraticMap.polar, halfNorm_add_classes]
  abel

theorem polar_add_left (x y z : Disc B M) :
    QuadraticMap.polar (halfNorm B hsym M heven) (x+y) z =
      QuadraticMap.polar (halfNorm B hsym M heven) x z +
      QuadraticMap.polar (halfNorm B hsym M heven) y z := by
  obtain ⟨x, rfl⟩ := (latticeInDual B M).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (latticeInDual B M).mkQ_surjective y
  obtain ⟨z, rfl⟩ := (latticeInDual B M).mkQ_surjective z
  change QuadraticMap.polar (halfNorm B hsym M heven) (classOf B M x + classOf B M y)
    (classOf B M z) =
    QuadraticMap.polar (halfNorm B hsym M heven) (classOf B M x) (classOf B M z) +
    QuadraticMap.polar (halfNorm B hsym M heven) (classOf B M y) (classOf B M z)
  rw [← map_add, polar_classOf, polar_classOf, polar_classOf]
  simp only [Submodule.coe_add, map_add, LinearMap.add_apply]

theorem polar_zsmul_left (k : ℤ) (x y : Disc B M) :
    QuadraticMap.polar (halfNorm B hsym M heven) (k • x) y =
      k • QuadraticMap.polar (halfNorm B hsym M heven) x y := by
  obtain ⟨x, rfl⟩ := (latticeInDual B M).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (latticeInDual B M).mkQ_surjective y
  change QuadraticMap.polar (halfNorm B hsym M heven) (k • classOf B M x) (classOf B M y) =
    k • QuadraticMap.polar (halfNorm B hsym M heven) (classOf B M x) (classOf B M y)
  rw [← map_smul, polar_classOf, polar_classOf, ← map_smul]
  congr 1
  change B (k • x.val) y.val = k • B x.val y.val
  simp only [← Int.cast_smul_eq_zsmul ℚ, BilinForm.smul_left, smul_eq_mul]

def quadratic : QuadraticMap ℤ (Disc B M) ModZ :=
  QuadraticMap.ofPolar (halfNorm B hsym M heven) (halfNorm_zsmul B hsym M heven)
    (polar_add_left B hsym M heven) (polar_zsmul_left B hsym M heven)

theorem quadratic_apply (q : Disc B M) : quadratic B hsym M heven q = halfNorm B hsym M heven q := rfl

end General

end IntegralLattices.DiscriminantQuadratic
