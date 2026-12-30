import IntegralLattices.DiscriminantGroup
import IntegralLattices.EvenExtension

/-!
# The norm on the discriminant group, with values in `ℚ/ℤ`

`ModZ` is `ℚ/ℤ` and `integerClass : ℚ → ℚ/ℤ` the class map.  For a symmetric form `B` and an even
lattice `M`, `halfNorm` sends the class of a dual vector `x` to `B x x / 2` modulo `1`.  It does not
depend on the representative (`halfNorm_congr`; this is where evenness is used, integrality would
not be enough).

* `halfNorm_classOf`, `halfNorm_class_zero_iff`: its values on classes.
* `halfNorm_zsmul`: `halfNorm (k • q) = k² • halfNorm q`.
* `halfNorm_add_classes`: `halfNorm (x + y) = halfNorm x + halfNorm y + B x y`.
-/

namespace IntegralLattices.DiscriminantNorm

open LinearMap (BilinForm)
open DiscriminantGroup EvenExtension

abbrev ModZ := ℚ ⧸ (1 : Submodule ℤ ℚ)

def integerClass : ℚ →ₗ[ℤ] ModZ := (1 : Submodule ℤ ℚ).mkQ

theorem integerClass_zero_iff (r : ℚ) : integerClass r = 0 ↔ ∃ n : ℤ, r = n := by
  rw [show integerClass r = 0 ↔ r ∈ (1 : Submodule ℤ ℚ) from
    Submodule.Quotient.mk_eq_zero _]
  rw [Submodule.mem_one]
  exact exists_congr (fun n => eq_comm)

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (hsym : B.IsSymm) (M : Submodule ℤ E) (heven : EvenOn B M)
include hsym heven

/-- Changing representatives by a lattice vector changes half-norm
by an integer. This is why evenness, not just integrality, is required. -/
theorem halfNorm_congr (x y : B.dualSubmodule M) (hxy : x.val-y.val ∈ M) :
    integerClass (B x.val x.val/2) = integerClass (B y.val y.val/2) := by
  obtain ⟨n, hn⟩ := heven (x.val-y.val) hxy
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (y.property (x.val-y.val) hxy)
  change (m : ℚ) = B y.val (x.val-y.val) at hm
  apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
  apply Submodule.mem_one.mpr
  refine ⟨n+m, ?_⟩
  change ((n+m : ℤ) : ℚ) = B x.val x.val/2-B y.val y.val/2
  simp only [BilinForm.sub_left, BilinForm.sub_right] at hn hm
  rw [hsym.eq y.val x.val] at hn hm
  push_cast
  linarith

def halfNorm : Disc B M → ModZ :=
  Quotient.lift (fun x : B.dualSubmodule M => integerClass (B x.val x.val/2))
    (fun x y h => halfNorm_congr B hsym M heven x y
      ((Submodule.quotientRel_def (latticeInDual B M)).mp h))

theorem halfNorm_classOf (x : B.dualSubmodule M) :
    halfNorm B hsym M heven (classOf B M x) = integerClass (B x.val x.val/2) := rfl

theorem halfNorm_class_zero_iff (x : B.dualSubmodule M) :
    halfNorm B hsym M heven (classOf B M x) = 0 ↔ ∃ n : ℤ, B x.val x.val = 2*(n : ℚ) := by
  rw [halfNorm_classOf, integerClass_zero_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by linarith⟩

theorem halfNorm_zsmul (k : ℤ) (q : Disc B M) :
    halfNorm B hsym M heven (k • q) = (k*k) • halfNorm B hsym M heven q := by
  obtain ⟨x, rfl⟩ := (latticeInDual B M).mkQ_surjective q
  change halfNorm B hsym M heven (k • classOf B M x) =
    (k*k) • halfNorm B hsym M heven (classOf B M x)
  rw [← map_smul, halfNorm_classOf, halfNorm_classOf, ← map_smul]
  congr 1
  change B (k • x.val) (k • x.val)/2 = (k*k) • (B x.val x.val/2)
  simp only [← Int.cast_smul_eq_zsmul ℚ, BilinForm.smul_left, BilinForm.smul_right,
    smul_eq_mul, Int.cast_mul]
  ring

/-- The polarization identity on representatives. A bilinear quotient
pairing can be built from the right-hand side without changing q. -/
theorem halfNorm_add_classes (x y : B.dualSubmodule M) :
    halfNorm B hsym M heven (classOf B M x + classOf B M y) =
      halfNorm B hsym M heven (classOf B M x) + halfNorm B hsym M heven (classOf B M y) +
        integerClass (B x.val y.val) := by
  rw [← map_add, halfNorm_classOf, halfNorm_classOf, halfNorm_classOf, ← map_add, ← map_add]
  congr 1
  change B (x.val+y.val) (x.val+y.val)/2 = B x.val x.val/2+B y.val y.val/2+B x.val y.val
  simp only [BilinForm.add_left, BilinForm.add_right]
  rw [hsym.eq y.val x.val]
  ring

end General

end IntegralLattices.DiscriminantNorm
