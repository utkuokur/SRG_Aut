import IntegralLattices.EvenLatticeGaussSubgroup
import IntegralLattices.QuadraticGaussReduction
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The discriminant form of an even overlattice

For even lattices `L ≤ N`, the subgroup `K = N / L` of the discriminant group of `L` is isotropic,
and its orthogonal complement `P` consists of the classes of the vectors of the dual of `N`
(`EvenLatticeGaussSubgroup`).  Here: `P / K` with the form induced from `L` is the discriminant form
of `N` (`discriminantEquiv`, `discriminantEquiv_norm`; as an isometry: `discriminantIsometry`).
-/

namespace IntegralLattices.EvenLatticeGaussQuotient

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension
  QuadraticGaussOrthogonality QuadraticGaussReduction EvenLatticeGaussSubgroup

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L N : Submodule ℤ E) (hLN : L ≤ N)

def dualInclusion : B.dualSubmodule N →ₗ[ℤ] B.dualSubmodule L :=
  (B.dualSubmodule N).subtype.codRestrict (B.dualSubmodule L)
    (fun x l hl => x.property l (hLN hl))

variable (hInt : N ≤ B.dualSubmodule N) (hsym : B.IsSymm) (hL : EvenOn B L)

local notation "QL" => quadratic B hsym L hL
local notation "H" => extensionSubgroup B L N hLN hInt
local notation "P" => perp QL H
local notation "K" => isotropicCopy QL H

def dualToPerp : B.dualSubmodule N →ₗ[ℤ] P :=
  ((classOf B L).comp (dualInclusion B L N hLN)).codRestrict P
    (fun x => (class_mem_perp_iff B L N hLN hInt hsym hL
      (dualInclusion B L N hLN x)).mpr x.property)

theorem dualToPerp_surjective : Function.Surjective (dualToPerp B L N hLN hInt hsym hL) := by
  intro q
  obtain ⟨x, hx⟩ := (latticeInDual B L).mkQ_surjective q.val
  have hxq : classOf B L x = q.val := hx
  have hxN : x.val ∈ B.dualSubmodule N :=
    (class_mem_perp_iff B L N hLN hInt hsym hL x).mp (hxq ▸ q.property)
  refine ⟨⟨x.val, hxN⟩, ?_⟩
  apply Subtype.ext
  exact hxq

def dualToReduction : B.dualSubmodule N →ₗ[ℤ] P ⧸ K :=
  (K).mkQ.comp (dualToPerp B L N hLN hInt hsym hL)

theorem dualToReduction_surjective :
    Function.Surjective (dualToReduction B L N hLN hInt hsym hL) :=
  (K).mkQ_surjective.comp (dualToPerp_surjective B L N hLN hInt hsym hL)

theorem dualToReduction_zero_iff (x : B.dualSubmodule N) :
    dualToReduction B L N hLN hInt hsym hL x = 0 ↔ x.val ∈ N := by
  change (K).mkQ (dualToPerp B L N hLN hInt hsym hL x) = 0 ↔ _
  rw [show (K).mkQ (dualToPerp B L N hLN hInt hsym hL x) = 0 ↔
    dualToPerp B L N hLN hInt hsym hL x ∈ K from Submodule.Quotient.mk_eq_zero K]
  change classOf B L (dualInclusion B L N hLN x) ∈ H ↔ x.val ∈ N
  constructor
  · rintro ⟨n, hn⟩
    have he : classOf B L (extensionInDual B L N hLN hInt n) =
        classOf B L (dualInclusion B L N hLN x) := hn
    have hd : n.val-x.val ∈ L := (classOf_eq_iff B L _ _).mp he
    have hnN := N.sub_mem n.property (hLN hd)
    simpa only [sub_sub_cancel] using hnN
  · intro hx
    exact ⟨⟨x.val, hx⟩, rfl⟩

theorem dualToReduction_ker :
    (dualToReduction B L N hLN hInt hsym hL).ker = latticeInDual B N := by
  ext x
  exact dualToReduction_zero_iff B L N hLN hInt hsym hL x

/-- The first isomorphism theorem identifies the two concrete quotients. -/
noncomputable def discriminantEquiv : Disc B N ≃ₗ[ℤ] P ⧸ K :=
  (Submodule.quotEquivOfEq (latticeInDual B N)
    (dualToReduction B L N hLN hInt hsym hL).ker
    (dualToReduction_ker B L N hLN hInt hsym hL).symm).trans
      ((dualToReduction B L N hLN hInt hsym hL).quotKerEquivOfSurjective
        (dualToReduction_surjective B L N hLN hInt hsym hL))

theorem discriminantEquiv_classOf (x : B.dualSubmodule N) :
    discriminantEquiv B L N hLN hInt hsym hL (classOf B N x) =
      (K).mkQ (dualToPerp B L N hLN hInt hsym hL x) := rfl

variable (hN : EvenOn B N)
local notation "qReduced" => reducedQuadratic QL H
  (extension_isotropic B L N hLN hInt hsym hL hN)

theorem discriminantEquiv_norm (q : Disc B N) :
    qReduced (discriminantEquiv B L N hLN hInt hsym hL q) = quadratic B hsym N hN q := by
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective q
  change qReduced (discriminantEquiv B L N hLN hInt hsym hL (classOf B N x)) = _
  rw [discriminantEquiv_classOf, reducedQuadratic_mk]
  rfl

noncomputable def discriminantIsometry :
    (quadratic B hsym N hN).IsometryEquiv qReduced :=
  { discriminantEquiv B L N hLN hInt hsym hL with
    map_app' := discriminantEquiv_norm B L N hLN hInt hsym hL hN }

end IntegralLattices.EvenLatticeGaussQuotient
