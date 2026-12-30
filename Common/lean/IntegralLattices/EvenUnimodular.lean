import IntegralLattices.EvenExtension
import IntegralLattices.RationalLatticeFinite
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Positive definite even unimodular lattices

`PositiveEvenUnimodular B L n`: `L` is a full lattice in a rational space with a symmetric positive
definite form `B`, it is even, equal to its dual, and of rank `n`.

* `PositiveEvenUnimodular.integral`, `PositiveEvenUnimodular.has_integer_basis`: such a lattice is
  integral and has a `ℤ`-basis of `n` vectors.
* `selfDual_isLattice`: a self-dual lattice which contains a full lattice is a full lattice (it lies
  in the dual of the smaller one, which is finitely generated).
* `integer_finrank`: the rank of a full lattice is the dimension of the space.
-/

namespace IntegralLattices.EvenUnimodular

open LinearMap (BilinForm)
open EvenExtension RationalLatticeFinite LatticeDoubleDual

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- A self-dual enlargement of a full lattice is a full lattice: it is
bounded above by the finitely generated dual of the original lattice. -/
theorem selfDual_isLattice (B : BilinForm ℚ E) (hB : B.Nondegenerate)
    (L Λ : Submodule ℤ E) (hL : Submodule.IsFullLattice ℚ L)
    (hle : L ≤ Λ) (hself : B.dualSubmodule Λ = Λ) : Submodule.IsFullLattice ℚ Λ := by
  have hb : Λ ≤ B.dualSubmodule L := by
    intro x hx y hy
    have hxdual : x ∈ B.dualSubmodule Λ := hself.symm ▸ hx
    exact hxdual y (hle hy)
  have hfg := (dual_fg B hB L hL.fg hL.span_eq_top).of_le hb
  refine
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hfg,
      span_eq_top := top_unique ?_ }
  rw [← hL.span_eq_top]
  exact Submodule.span_mono hle

theorem integer_finrank (L : Submodule ℤ E) (hL : Submodule.IsFullLattice ℚ L) :
    Module.finrank ℤ L = Module.finrank ℚ E := by
  let := hL
  exact congrArg Cardinal.toNat (Submodule.IsFullLattice.rank_eq ℚ L)

/-- `L` is a positive definite even unimodular lattice of rank `n`. -/
def PositiveEvenUnimodular (B : BilinForm ℚ E) (L : Submodule ℤ E) (n : ℕ) : Prop :=
  Submodule.IsFullLattice ℚ L ∧ B.IsSymm ∧ B.toQuadraticMap.PosDef ∧
    EvenOn B L ∧ B.dualSubmodule L = L ∧ Module.finrank ℤ L = n

theorem PositiveEvenUnimodular.integral {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}
    (h : PositiveEvenUnimodular B L n) : L ≤ B.dualSubmodule L := h.2.2.2.2.1.symm.le

/-- The pairing of two vectors of the lattice is an integer. -/
theorem PositiveEvenUnimodular.int_of_mem {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}
    (h : PositiveEvenUnimodular B L n) {a b : E} (ha : a ∈ L) (hb : b ∈ L) : ∃ k : ℤ, B a b = k :=
  EvenExtension.int_of_mem_one (h.integral ha b hb)

/-- In particular this is an integer basis of size n, not just a
dimension assertion about the surrounding rational space. -/
theorem PositiveEvenUnimodular.has_integer_basis
    {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}
    (h : PositiveEvenUnimodular B L n) : Nonempty (Module.Basis (Fin n) ℤ L) := by
  let := h.1
  have := Submodule.IsLattice.free ℚ L
  have := Submodule.IsLattice.finite ℚ L
  exact ⟨Module.finBasisOfFinrankEq ℤ L h.2.2.2.2.2⟩

end General

end IntegralLattices.EvenUnimodular
