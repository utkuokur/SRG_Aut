import IntegralLattices.DiscriminantQuadratic
import IntegralLattices.QuadraticGaussOrthogonality

/-!
# The isotropic subgroup of an even overlattice

For even lattices `L ≤ N`: `extensionSubgroup` is the image `N / L` of `N` in the discriminant group
of `L`.  It is isotropic for the discriminant form (`extension_isotropic`), and the class of a dual
vector `x` of `L` is orthogonal to it exactly when `x` lies in the dual of `N`
(`class_mem_perp_iff`).
-/

namespace IntegralLattices.EvenLatticeGaussSubgroup

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension
  QuadraticGaussOrthogonality

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L N : Submodule ℤ E)
    (hLN : L ≤ N) (hInt : N ≤ B.dualSubmodule N)

def extensionInDual : N →ₗ[ℤ] B.dualSubmodule L :=
  N.subtype.codRestrict (B.dualSubmodule L)
    (fun n l hl => hInt n.property l (hLN hl))

def extensionClass : N →ₗ[ℤ] Disc B L :=
  (classOf B L).comp (extensionInDual B L N hLN hInt)

def extensionSubgroup : Submodule ℤ (Disc B L) :=
  (extensionClass B L N hLN hInt).range

variable (hsym : B.IsSymm) (hL : EvenOn B L) (hN : EvenOn B N)

include hN in
theorem extension_isotropic (q : extensionSubgroup B L N hLN hInt) :
    quadratic B hsym L hL q.val = 0 := by
  obtain ⟨n, hn⟩ := q.property
  rw [← hn]
  change halfNorm B hsym L hL (classOf B L (extensionInDual B L N hLN hInt n)) = 0
  apply (halfNorm_class_zero_iff B hsym L hL _).mpr
  exact hN n.val n.property

theorem polar_extension_class (x : B.dualSubmodule L) (n : N) :
    (quadratic B hsym L hL).polarBilin (classOf B L x)
      (extensionClass B L N hLN hInt n) = integerClass (B x.val n.val) := by
  change QuadraticMap.polar (halfNorm B hsym L hL) (classOf B L x)
    (classOf B L (extensionInDual B L N hLN hInt n)) = _
  exact polar_classOf B hsym L hL x (extensionInDual B L N hLN hInt n)

/-- This identifies the orthogonal complement from lattice membership,
not from an assumed discriminant-group classification. -/
theorem class_mem_perp_iff (x : B.dualSubmodule L) :
    classOf B L x ∈ perp (quadratic B hsym L hL) (extensionSubgroup B L N hLN hInt) ↔
      x.val ∈ B.dualSubmodule N := by
  constructor
  · intro hx n hn
    have h := hx ⟨extensionClass B L N hLN hInt ⟨n, hn⟩, ⟨⟨n, hn⟩, rfl⟩⟩
    rw [polar_extension_class B L N hLN hInt hsym hL, integerClass_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    exact Submodule.mem_one.mpr ⟨k, hk.symm⟩
  · intro hx q
    obtain ⟨n, hn⟩ := q.property
    rw [← hn, polar_extension_class B L N hLN hInt hsym hL, integerClass_zero_iff]
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hx n.val n.property)
    exact ⟨k, hk.symm⟩

end IntegralLattices.EvenLatticeGaussSubgroup
