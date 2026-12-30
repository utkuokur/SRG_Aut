import IntegralLattices.EvenLatticeGaussTransfer
import IntegralLattices.RationalLatticeFinite
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# An orthogonal sublattice of finite index

`basisLattice b` is the `ℤ`-span of a rational basis `b`.  In a rational space with a symmetric
form, a lattice which spans the space contains an orthogonal basis of the space
(`exists_orthogonal_basis_mem`); its span is a sublattice of finite index
(`basisLattice_finite_index`), integral and even when the lattice is (`basisLattice_integral`,
`basisLattice_even`), with finite discriminant group (`basisLattice_discriminant_finite`).

`OrthogonalModel B M n`: an orthogonal basis in `M` with the norms `2 w₁, …, 2 w_n`, `wᵢ` positive
integers.  A positive definite even lattice which spans the space has one
(`exists_orthogonal_model`), and the normalized Gauss sum of its discriminant form is that of the
model (`model_transfer`).  In the coordinates of the model: `model_pairing_coordinate`,
`model_half_norm`, `model_dual_coordinate_iff`.
-/

namespace IntegralLattices.OrthogonalEvenSublattice

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension GaussCharacter
  RationalLatticeFinite EvenLatticeGaussTransfer
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

theorem exists_orthogonal_basis_mem [FiniteDimensional ℚ E]
    (B : BilinForm ℚ E) (hsym : B.IsSymm) (M : Submodule ℤ E)
    (hspan : Submodule.span ℚ (M : Set E) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ E)) ℚ E,
      B.IsOrthoᵢ b ∧ ∀ i, b i ∈ M := by
  classical
  obtain ⟨b, hb⟩ := BilinForm.exists_orthogonal_basis (BilinForm.isSymm_iff.mp hsym)
  choose z hz hm using fun i => exists_integer_multiple_mem M hspan (b i)
  let u : Fin (Module.finrank ℚ E) → ℚˣ := fun i =>
    Units.mk0 (z i : ℚ) (by exact_mod_cast hz i)
  refine ⟨b.unitsSMul u, ?_, ?_⟩
  · intro i j hij
    change B ((b.unitsSMul u) i) ((b.unitsSMul u) j) = 0
    rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply]
    change B ((z i : ℚ) • b i) ((z j : ℚ) • b j) = 0
    rw [BilinForm.smul_left, BilinForm.smul_right, show B (b i) (b j) = 0 from hb hij]
    simp
  · intro i
    rw [Module.Basis.unitsSMul_apply]
    change (z i : ℚ) • b i ∈ M
    rw [Int.cast_smul_eq_zsmul]
    exact hm i

noncomputable def basisLattice {ι : Type*} (b : Module.Basis ι ℚ E) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range b)

theorem basisLattice_fg {ι : Type*} [Finite ι] (b : Module.Basis ι ℚ E) :
    (basisLattice b).FG := Submodule.fg_span (Set.finite_range _)

theorem basisLattice_spans {ι : Type*} (b : Module.Basis ι ℚ E) :
    Submodule.span ℚ (basisLattice b : Set E) = ⊤ := by
  rw [basisLattice, Submodule.span_span_of_tower ℤ ℚ, b.span_eq]

theorem basisLattice_le {ι : Type*} (b : Module.Basis ι ℚ E) (M : Submodule ℤ E)
    (hb : ∀ i, b i ∈ M) : basisLattice b ≤ M :=
  Submodule.span_le.mpr (by rintro x ⟨i, rfl⟩; exact hb i)

theorem basisLattice_finite_index {ι : Type*} (b : Module.Basis ι ℚ E)
    (M : Submodule ℤ E) (hfg : M.FG) :
    Finite (M ⧸ (basisLattice b).comap M.subtype) :=
  quotient_finite_of_full_span (basisLattice b) M (basisLattice_spans b) hfg

theorem basisLattice_integral {ι : Type*} (B : BilinForm ℚ E)
    (b : Module.Basis ι ℚ E) (M : Submodule ℤ E) (hb : ∀ i, b i ∈ M)
    (hInt : M ≤ B.dualSubmodule M) : basisLattice b ≤ B.dualSubmodule (basisLattice b) := by
  intro x hx y hy
  exact hInt (basisLattice_le b M hb hx) y (basisLattice_le b M hb hy)

theorem basisLattice_even {ι : Type*} (B : BilinForm ℚ E)
    (b : Module.Basis ι ℚ E) (M : Submodule ℤ E) (hb : ∀ i, b i ∈ M)
    (heven : EvenOn B M) : EvenOn B (basisLattice b) :=
  fun x hx => heven x (basisLattice_le b M hb hx)

theorem basisLattice_discriminant_finite {ι : Type*} [Finite ι]
    (B : BilinForm ℚ E) (hB : B.Nondegenerate) (b : Module.Basis ι ℚ E) :
    Finite (Disc B (basisLattice b)) :=
  RationalLatticeFinite.discriminant_finite B hB (basisLattice b)
    (basisLattice_fg b) (basisLattice_spans b)

/-- Positive-definiteness and evenness give positive integral diagonal
weights. Orthogonality is not needed for this diagonal assertion. -/
theorem positive_even_diagonal {ι : Type*} (B : BilinForm ℚ E)
    (hpos : ∀ x : E, x ≠ 0 → 0 < B x x)
    (b : Module.Basis ι ℚ E) (M : Submodule ℤ E) (hb : ∀ i, b i ∈ M)
    (heven : EvenOn B M) (i : ι) :
    ∃ n : ℕ, 0 < n ∧ B (b i) (b i) = 2*(n : ℚ) := by
  obtain ⟨z, hz⟩ := heven (b i) (hb i)
  have hp := hpos (b i) (b.ne_zero i)
  have hzpos : 0 < z := by exact_mod_cast (show (0 : ℚ) < z by linarith)
  refine ⟨z.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hzpos)]
  exact hz

/-- An orthogonal rational basis lying in M, with positive even diagonal.
Its integer span is the sublattice; no equality with M is asserted. -/
structure OrthogonalModel (B : BilinForm ℚ E) (M : Submodule ℤ E) (n : ℕ) where
  basis : Module.Basis (Fin n) ℚ E
  orthogonal : B.IsOrthoᵢ basis
  mem : ∀ i, basis i ∈ M
  weight : Fin n → ℕ
  positive : ∀ i, 0 < weight i
  diagonal : ∀ i, B (basis i) (basis i) = 2*(weight i : ℚ)

theorem exists_orthogonal_model [FiniteDimensional ℚ E]
    (B : BilinForm ℚ E) (hsym : B.IsSymm)
    (hpos : ∀ x : E, x ≠ 0 → 0 < B x x)
    (M : Submodule ℤ E) (hspan : Submodule.span ℚ (M : Set E) = ⊤)
    (heven : EvenOn B M) : Nonempty (OrthogonalModel B M (Module.finrank ℚ E)) := by
  classical
  obtain ⟨b, ho, hm⟩ := exists_orthogonal_basis_mem B hsym M hspan
  choose w hp hd using positive_even_diagonal B hpos b M hm heven
  exact ⟨⟨b, ho, hm, w, hp, hd⟩⟩

/-- Complete transfer input for any such model; in particular, finiteness
of the smaller discriminant is proved without using an exponent bound
from the larger lattice. -/
theorem model_transfer (B : BilinForm ℚ E) (hsym : B.IsSymm) (hB : B.Nondegenerate)
    (M : Submodule ℤ E) (hfg : M.FG) (hspan : Submodule.span ℚ (M : Set E) = ⊤)
    (hInt : M ≤ B.dualSubmodule M) (heven : EvenOn B M)
    {n : ℕ} (d : OrthogonalModel B M n) :
    let L := basisLattice d.basis
    let hL := basisLattice_even B d.basis M d.mem heven
    letI := RationalLatticeFinite.discriminant_finite B hB M hfg hspan
    letI := basisLattice_discriminant_finite B hB d.basis
    Finite (M ⧸ L.comap M.subtype) ∧
      L ≤ M ∧ L ≤ B.dualSubmodule L ∧
      normalizedDiscriminant B L hsym hL = normalizedDiscriminant B M hsym heven := by
  let := RationalLatticeFinite.discriminant_finite B hB M hfg hspan
  let := basisLattice_discriminant_finite B hB d.basis
  refine ⟨basisLattice_finite_index d.basis M hfg, basisLattice_le d.basis M d.mem,
    basisLattice_integral B d.basis M d.mem hInt, ?_⟩
  exact normalized_discriminant_extension B (basisLattice d.basis) M
    (basisLattice_le d.basis M d.mem) hInt hsym
    (basisLattice_even B d.basis M d.mem heven) heven hB
    (basisLattice_fg d.basis) (basisLattice_spans d.basis)

theorem model_pairing_coordinate (B : BilinForm ℚ E) (M : Submodule ℤ E)
    {n : ℕ} (d : OrthogonalModel B M n) (x : E) (i : Fin n) :
    B x (d.basis i) = 2*(d.weight i : ℚ)*d.basis.repr x i := by
  classical
  calc
    _ = ∑ j, d.basis.repr x j * B (d.basis j) (d.basis i) := by
      conv_lhs => rw [← d.basis.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, BilinForm.smul_left]
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · rw [d.diagonal]; ring
      · intro j _ hji
        rw [show B (d.basis j) (d.basis i) = 0 from d.orthogonal hji, mul_zero]
      · simp

theorem model_half_norm (B : BilinForm ℚ E) (M : Submodule ℤ E)
    {n : ℕ} (d : OrthogonalModel B M n) (x : E) :
    B x x / 2 = ∑ i, (d.weight i : ℚ)*(d.basis.repr x i)^2 := by
  classical
  calc
    B x x / 2 = B x (∑ i, d.basis.repr x i • d.basis i) / 2 := by rw [d.basis.sum_repr]
    _ = (∑ i, d.basis.repr x i * B x (d.basis i)) / 2 := by
      simp only [map_sum, BilinForm.smul_right]
    _ = _ := by
      simp_rw [model_pairing_coordinate B M d, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem model_dual_coordinate_iff (B : BilinForm ℚ E) (M : Submodule ℤ E)
    {n : ℕ} (d : OrthogonalModel B M n) (x : E) :
    x ∈ B.dualSubmodule (basisLattice d.basis) ↔
      ∀ i, ∃ z : ℤ, 2*(d.weight i : ℚ)*d.basis.repr x i = z := by
  constructor
  · intro hx i
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp
      (hx (d.basis i) (Submodule.subset_span (Set.mem_range_self i)))
    exact ⟨z, (model_pairing_coordinate B M d x i).symm.trans hz.symm⟩
  · intro hx
    apply RootSaturation.mem_dual_of_generators
    rintro y ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := hx i
    exact ⟨z, (model_pairing_coordinate B M d x i).trans hz⟩

end IntegralLattices.OrthogonalEvenSublattice
