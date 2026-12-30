import IntegralLattices.IntegralLatticeRoots
import IntegralLattices.LatticeDoubleDual
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.Data.Int.Interval

/-!
# A positive integral lattice has finitely many roots

`finite_roots`: a full lattice which is integral for a positive definite form has finitely many
vectors of norm 2: the pairings of a root with the vectors of a basis are bounded
(`root_pairing_vector_bounds`) and integral.
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E)

/-- A deliberately coarse bound, sufficient for finiteness without an
analytic compactness or Cauchy--Schwarz argument. -/
theorem root_pairing_vector_bounds (hsym : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (r : Root B L) (v : E) :
    -(2 + B v v) / 2 ≤ B r.val v ∧ B r.val v ≤ (2 + B v v) / 2 := by
  have hp := hpos.nonneg (r.val + v)
  have hm := hpos.nonneg (r.val - v)
  change 0 ≤ B (r.val + v) (r.val + v) at hp
  change 0 ≤ B (r.val - v) (r.val - v) at hm
  simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.sub_left,
    BilinForm.sub_right, r.property.2, hsym.eq v r.val] at hp hm
  constructor <;> linarith

/-- The roots inject into a finite box of integral basis pairings. -/
theorem finite_roots (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (hint : L ≤ B.dualSubmodule L) (hL : Submodule.IsFullLattice ℚ L) :
    Finite (Root B L) := by
  classical
  obtain ⟨n, b, hb⟩ := LatticeDoubleDual.exists_rational_basis L
    hL.fg hL.span_eq_top
  have hmem (i : Fin n) : b i ∈ L := by
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  let lo (i : Fin n) : ℤ := ⌈-(2 + B (b i) (b i)) / 2⌉
  let hi (i : Fin n) : ℤ := ⌊(2 + B (b i) (b i)) / 2⌋
  have hcoord (r : Root B L) (i : Fin n) :
      ∃ k : Set.Icc (lo i) (hi i), B r.val (b i) = (k.val : ℚ) := by
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hint r.property.1 (b i) (hmem i))
    change (k : ℚ) = B r.val (b i) at hk
    obtain ⟨hl, hu⟩ := root_pairing_vector_bounds B L hsym hpos r (b i)
    rw [← hk] at hl hu
    exact ⟨⟨k, Int.ceil_le.mpr hl, Int.le_floor.mpr hu⟩, hk.symm⟩
  let f (r : Root B L) (i : Fin n) : Set.Icc (lo i) (hi i) :=
    (hcoord r i).choose
  have hf (r : Root B L) (i : Fin n) : B r.val (b i) = ((f r i).val : ℚ) :=
    (hcoord r i).choose_spec
  apply Finite.of_injective f
  intro r s he
  have hp : B r.val = B s.val := by
    apply b.ext
    intro i
    change B r.val (b i) = B s.val (b i)
    rw [hf r i, hf s i, congrFun he i]
  have hz : B (r.val - s.val) (r.val - s.val) = 0 := by
    rw [BilinForm.sub_left, hp, sub_self]
  exact Subtype.ext (sub_eq_zero.mp (hpos.anisotropic _ hz))

end IntegralLattices.IntegralLatticeRoots
