import IntegralLattices.DiscriminantGroup
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The order of the discriminant group under passage to an overlattice

For lattices `L ≤ M` in a finite-dimensional rational space with a symmetric nondegenerate form,
`M` integral, `card_disc_eq`:

  `|L^# / L| = |M^# / M| · [M : L]²`.

Proof: `L ≤ M ≤ M^# ≤ L^#`, and `[L^# : M^#] = [M : L]`, because both indices are the absolute value
of one determinant: if `b_L`, `b_M` are rational bases spanning `L`, `M` over `ℤ`, the dual lattices are
spanned by the dual bases (`dualSubmodule_span_of_basis`), and the matrix of the dual basis of `b_M`
in the dual basis of `b_L` is the transpose of the matrix of `b_L` in `b_M`.

Use: the `5`-adic valuations of the orders of the discriminant groups of the
census lattice and of a maximal even overlattice have the same parity.
-/

namespace SRG88O5O11.LatticeIndex

open LinearMap (BilinForm)
open IntegralLattices.DiscriminantGroup

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}

/-- A lattice is the `ℤ`-span of a rational basis indexed by `Fin (finrank ℚ E)`. -/
theorem exists_basis [FiniteDimensional ℚ E] (N : Submodule ℤ E) [Submodule.IsFullLattice ℚ N] :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ E)) ℚ E, N = Submodule.span ℤ (Set.range b) := by
  have := Submodule.IsLattice.free ℚ N
  have := Submodule.IsLattice.finite ℚ N
  let bN := Module.finBasis ℤ N
  let b' : Module.Basis (Fin (Module.finrank ℤ N)) ℚ E := bN.extendOfIsFullLattice ℚ
  have h : Module.finrank ℤ N = Module.finrank ℚ E := by
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  refine ⟨b'.reindex (finCongr h), ?_⟩
  rw [Module.Basis.range_reindex]
  have hr : Set.range b' = N.subtype '' Set.range bN := by
    ext x
    simp [b', Module.Basis.extendOfIsFullLattice_apply]
  rw [hr, ← Submodule.map_span, bN.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Coordinates in a basis are pairings with the dual basis. -/
theorem repr_eq_dual (hB : B.Nondegenerate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ E) (v : E) (i : ι) : b.repr v i = B (B.dualBasis hB b i) v := by
  have h : B (B.dualBasis hB b i) v = ∑ k, b.repr v k * B (B.dualBasis hB b i) (b k) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h]
  simp only [LinearMap.BilinForm.apply_dualBasis_left, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The determinant of the dual bases, in the opposite order. -/
theorem det_dualBasis (hB : B.Nondegenerate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι ℚ E) : (B.dualBasis hB b₁).det (B.dualBasis hB b₂) = b₂.det b₁ := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_transpose (b₂.toMatrix b₁)]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply,
    LinearMap.BilinForm.dualBasis_repr_apply, repr_eq_dual hB]

/-- The index of lattices spanned by rational bases is the absolute value of a determinant. -/
theorem relIndex_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (N₁ N₂ : Submodule ℤ E) (h : N₁ ≤ N₂)
    (b₁ b₂ : Module.Basis ι ℚ E) (h₁ : N₁ = Submodule.span ℤ (Set.range b₁))
    (h₂ : N₂ = Submodule.span ℤ (Set.range b₂)) :
    ((N₁.toAddSubgroup.relIndex N₂.toAddSubgroup : ℕ) : ℚ) = |b₂.det b₁| :=
  AddSubgroup.relIndex_eq_abs_det _ _ h b₁ b₂
    (by rw [h₁, Submodule.span_int_eq_addSubgroupClosure])
    (by rw [h₂, Submodule.span_int_eq_addSubgroupClosure])

/-- The order of the discriminant group is the index of the lattice in its dual. -/
theorem card_disc (N : Submodule ℤ E) :
    Nat.card (Disc B N) = N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup := rfl

/-- **`|L^# / L| = |M^# / M| · [M : L]²`** for lattices `L ≤ M` with `M` integral. -/
theorem card_disc_eq [FiniteDimensional ℚ E] (hB : B.Nondegenerate)
    (L M : Submodule ℤ E) [Submodule.IsFullLattice ℚ L] [Submodule.IsFullLattice ℚ M]
    (hLM : L ≤ M) (hM : M ≤ B.dualSubmodule M) :
    Nat.card (Disc B L) = Nat.card (Disc B M) * L.toAddSubgroup.relIndex M.toAddSubgroup ^ 2 := by
  classical
  obtain ⟨bL, hbL⟩ := exists_basis L
  obtain ⟨bM, hbM⟩ := exists_basis M
  have hdL : B.dualSubmodule L = Submodule.span ℤ (Set.range (B.dualBasis hB bL)) := by
    rw [hbL]; exact LinearMap.BilinForm.dualSubmodule_span_of_basis B hB bL
  have hdM : B.dualSubmodule M = Submodule.span ℤ (Set.range (B.dualBasis hB bM)) := by
    rw [hbM]; exact LinearMap.BilinForm.dualSubmodule_span_of_basis B hB bM
  have hMdL : B.dualSubmodule M ≤ B.dualSubmodule L := fun x hx y hy => hx y (hLM hy)
  have h1 : L.toAddSubgroup ≤ M.toAddSubgroup := hLM
  have h2 : M.toAddSubgroup ≤ (B.dualSubmodule M).toAddSubgroup := hM
  have h3 : (B.dualSubmodule M).toAddSubgroup ≤ (B.dualSubmodule L).toAddSubgroup := hMdL
  have hdual : (B.dualSubmodule M).toAddSubgroup.relIndex (B.dualSubmodule L).toAddSubgroup =
      L.toAddSubgroup.relIndex M.toAddSubgroup := by
    have e1 := relIndex_eq _ _ hMdL _ _ hdM hdL
    have e2 := relIndex_eq _ _ hLM _ _ hbL hbM
    rw [det_dualBasis] at e1
    exact_mod_cast e1.trans e2.symm
  rw [card_disc, card_disc, ← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 (h2.trans h3),
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ h2 h3, hdual]
  ring

end SRG88O5O11.LatticeIndex
