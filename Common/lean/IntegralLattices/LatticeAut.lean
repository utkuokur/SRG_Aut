import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Ring.Rat

/-!
# Automorphisms of a lattice with a form

`LatticeAut B L`: the rational linear automorphisms of a rational space `V` that preserve the bilinear form `B`
and map the lattice `L` onto itself, with the identity (`refl`), `x ↦ -x` (`neg`), composition (`comp`) and the
inverse (`inv`).  The automorphisms of `E8` (`E8Automorphisms.Aut8`) and of `E8 ⊕ E8`
(`E8Automorphisms.AutProd`) are two instances.
-/

namespace IntegralLattices

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- An automorphism of the lattice `L` with the form `B`: a rational linear automorphism of `V` preserving `B`
and mapping `L` onto itself. -/
def LatticeAut (B : BilinForm ℚ V) (L : Submodule ℤ V) : Type _ :=
  {φ : V ≃ₗ[ℚ] V // (∀ x y, B (φ x) (φ y) = B x y) ∧ ∀ x, φ x ∈ L ↔ x ∈ L}

namespace LatticeAut

variable {B : BilinForm ℚ V} {L : Submodule ℤ V}

theorem isometry (φ : LatticeAut B L) (x y : V) : B (φ.1 x) (φ.1 y) = B x y := φ.2.1 x y

theorem mem_iff (φ : LatticeAut B L) (x : V) : φ.1 x ∈ L ↔ x ∈ L := φ.2.2 x

/-- An isometry mapping the lattice into itself in both directions. -/
def ofMaps (φ : V ≃ₗ[ℚ] V) (hiso : ∀ x y, B (φ x) (φ y) = B x y) (hmem : ∀ x, x ∈ L → φ x ∈ L)
    (hsymm : ∀ x, x ∈ L → φ.symm x ∈ L) : LatticeAut B L :=
  ⟨φ, hiso, fun x => ⟨fun h => by simpa using hsymm _ h, hmem x⟩⟩

/-- The identity automorphism. -/
def refl : LatticeAut B L := ⟨LinearEquiv.refl ℚ V, fun _ _ => rfl, fun _ => Iff.rfl⟩

/-- The automorphism `x ↦ -x`. -/
def neg : LatticeAut B L := ⟨LinearEquiv.neg ℚ, fun x y => by simp, fun x => by simp⟩

theorem neg_apply (x : V) : (neg : LatticeAut B L).1 x = -x := rfl

/-- Composition: `comp ψ φ` applies `φ` first. -/
def comp (ψ φ : LatticeAut B L) : LatticeAut B L :=
  ⟨φ.1.trans ψ.1, fun x y => by
    simp only [LinearEquiv.trans_apply]
    rw [ψ.isometry, φ.isometry],
   fun x => by
    simp only [LinearEquiv.trans_apply]
    rw [ψ.mem_iff, φ.mem_iff]⟩

theorem comp_apply (ψ φ : LatticeAut B L) (x : V) : (comp ψ φ).1 x = ψ.1 (φ.1 x) := rfl

/-- The inverse automorphism. -/
def inv (φ : LatticeAut B L) : LatticeAut B L :=
  ⟨φ.1.symm, fun x y => by
    have h := φ.isometry (φ.1.symm x) (φ.1.symm y)
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, eq_comm] at h,
   fun x => by
    have h := φ.mem_iff (φ.1.symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm⟩

end LatticeAut

end IntegralLattices
