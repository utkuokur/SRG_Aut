import IntegralLattices.DiscriminantQuadratic
import IntegralLattices.LatticeDoubleDual

/-!
# The pairing on the discriminant group is nondegenerate

`pairing` is the polar form of the discriminant form, with values in `ℚ/ℤ`; on classes it is the
class of `B x y` (`pairing_classOf`), and it is symmetric (`pairing_symm`).

* `pairing_nondegenerate_of_double_dual`: if `M## = M`, the pairing is nondegenerate (its radical is
  `M## / M`).
* `pairing_nondegenerate`: this holds for a finitely generated lattice which spans the space, when
  `B` is nondegenerate.
-/

namespace IntegralLattices.DiscriminantNondegenerate

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension LatticeDoubleDual

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (hsym : B.IsSymm) (M : Submodule ℤ E) (heven : EvenOn B M)

abbrev pairing := (quadratic B hsym M heven).polarBilin

theorem pairing_classOf (x y : B.dualSubmodule M) :
    pairing B hsym M heven (classOf B M x) (classOf B M y) = integerClass (B x.val y.val) :=
  polar_classOf B hsym M heven x y

theorem pairing_symm (x y : Disc B M) :
    pairing B hsym M heven x y = pairing B hsym M heven y x :=
  QuadraticMap.polar_comm _ x y

/-- The radical consists of double-dual vectors modulo the original
lattice. The double-dual identity therefore kills the radical. -/
theorem pairing_nondegenerate_of_double_dual
    (hdd : B.dualSubmodule (B.dualSubmodule M) = M) :
    (pairing B hsym M heven).Nondegenerate := by
  have hleft : (pairing B hsym M heven).SeparatingLeft := by
    intro q hq
    obtain ⟨x, rfl⟩ := (latticeInDual B M).mkQ_surjective q
    apply (classOf_zero_iff B M x).mpr
    apply hdd.le
    intro y hy
    have hzero := hq (classOf B M ⟨y, hy⟩)
    change pairing B hsym M heven (classOf B M x) (classOf B M ⟨y, hy⟩) = 0 at hzero
    rw [pairing_classOf, integerClass_zero_iff] at hzero
    obtain ⟨n, hn⟩ := hzero
    exact Submodule.mem_one.mpr ⟨n, hn.symm⟩
  refine ⟨hleft, ?_⟩
  intro q hq
  apply hleft q
  intro r
  rw [pairing_symm]
  exact hq r

theorem pairing_nondegenerate (hB : B.Nondegenerate) (hfg : M.FG)
    (hspan : Submodule.span ℚ (M : Set E) = ⊤) :
    (pairing B hsym M heven).Nondegenerate :=
  pairing_nondegenerate_of_double_dual B hsym M heven (dual_dual_eq B hsym hB M hfg hspan)

end General

end IntegralLattices.DiscriminantNondegenerate
