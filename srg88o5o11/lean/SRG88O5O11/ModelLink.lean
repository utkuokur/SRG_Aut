import SRG88O5O11.ModelCoords
import SRG88O5O11.LagrChart

/-!
# A model with its coordinate data

`Data`: the integer data of a model in a `ℤ`-basis `bᵢ` (`s ψ(bᵢ) = Bψᵢ`): Gram matrix `G`, its inverse `H`,
`ζ` as `Z` (row convention), `Y = 5 (I − Z)⁻¹`, the map `F = (· PT) mod 5` to `F₅⁶` and lifts `Ls`.
`Data.OK`: the identities, each a `decide +kernel` in the generated `LagrData/Coords_N_*.lean`.

Here, for any block model: the coordinates `cq g` (`g = Σ cq g i • bᵢ`, `coords`), their uniqueness (`cq_sum`),
`B(x, y) = cq x G cq yᵀ`, `cq (ζ g) = cq g Z`, and integrality on an integral lattice containing the `bᵢ`.
-/

namespace SRG88O5O11.ModelLink

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.BlockGlue SRG88O5O11.LeechStruct SRG88O5O11.ModelCoords
open scoped Matrix

/-- The data of a model. -/
structure Data where
  s : ℕ
  Bpsi : Matrix (Fin 24) (Fin 24) ℤ
  G : Matrix (Fin 24) (Fin 24) ℤ
  H : Matrix (Fin 24) (Fin 24) ℤ
  Z : Matrix (Fin 24) (Fin 24) ℤ
  Y : Matrix (Fin 24) (Fin 24) ℤ
  PT : Matrix (Fin 24) (Fin 6) (ZMod 5)
  Ls : Matrix (Fin 6) (Fin 24) (ZMod 5)

/-- The standard alternating form as a matrix. -/
def J6 : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1; 4, 0, 0, 0, 0, 0; 0, 4, 0, 0, 0, 0; 0, 0, 4, 0, 0, 0]

/-- The identities of the data. -/
structure Data.OK (D : Data) : Prop where
  s_ne : D.s ≠ 0
  gram : D.Bpsi * ADJ * D.Bpsiᵀ = ((5 * D.s ^ 2 : ℕ) : ℤ) • D.G
  coord_id : ADJ * D.Bpsiᵀ * D.Hᵀ * D.Bpsi = ((5 * D.s ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ)
  H_G : D.H * D.G = 1
  G_symm : D.Gᵀ = D.G
  zeta : D.Bpsi * ZP = D.Z * D.Bpsi
  lifts : D.Ls * D.PT = 1
  Y_five : D.Y * (1 - D.Z) = (5 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ)
  beta : (D.Y * D.G).map (Int.cast : ℤ → ZMod 5) = D.PT * J6 * D.PTᵀ

theorem J_eq (x y : LagrChart.V) : LagrChart.J x y = (x ᵥ* J6) ⬝ᵥ y := by
  simp only [LagrChart.J_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct, Fin.sum_univ_six, J6,
    LagrChart.lo, LagrChart.hi]
  simp
  have h4 : (4 : ZMod 5) = -1 := by decide
  rw [h4]; ring

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- The basis vectors of the data. -/
abbrev bv (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (D : Data) (i : Fin 24) : E := bvec ζ r D.Bpsi D.s i

/-- The rational coordinates. -/
abbrev cq (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (D : Data) (g : E) : Fin 24 → ℚ :=
  coord B ζ r D.Bpsi D.s D.H g

/-- The integer coordinates (the floors of `cq`; equal to `cq` on the lattice). -/
def ic (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (D : Data) (g : E) : Fin 24 → ℤ :=
  fun i => ⌊cq B ζ r D g i⌋

section
variable {D : Data} (hD : D.OK) (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hD hN hz hr ho

theorem eq_sum (g : E) : g = ∑ i, cq B ζ r D g i • bv ζ r D i :=
  coords hN hz hr ho D.Bpsi D.s hD.s_ne D.H hD.coord_id g

theorem gram (i j : Fin 24) : B (bv ζ r D i) (bv ζ r D j) = D.G i j :=
  gram_bvec hN hz hr ho D.Bpsi D.s hD.s_ne D.G hD.gram i j

theorem B_sum (a a' : Fin 24 → ℚ) :
    B (∑ i, a i • bv ζ r D i) (∑ j, a' j • bv ζ r D j) = ∑ i, ∑ j, a i * a' j * D.G i j := by
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    gram hD hN hz hr ho, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Uniqueness of the coordinates.** -/
theorem cq_sum (a : Fin 24 → ℚ) : cq B ζ r D (∑ i, a i • bv ζ r D i) = a := by
  funext i
  simp only [cq, coord]
  have hG : ∀ k j, D.G k j = D.G j k := fun k j => by
    have := congrFun (congrFun hD.G_symm j) k; simpa using this
  have e : ∀ j, B (∑ k, a k • bv ζ r D k) (bv ζ r D j) = ∑ k, a k * D.G k j := fun j => by
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      gram hD hN hz hr ho]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hHG := congrFun (congrFun hD.H_G i)
  calc ∑ k, ∑ j, (D.H i j : ℚ) * (a k * D.G k j) = ∑ k, a k * ((D.H * D.G) i k : ℤ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, hG k]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = a i := by
        simp only [hHG, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℚ), Int.cast_one, Int.cast_zero,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp

theorem B_cq (x y : E) : B x y = ∑ i, ∑ j, cq B ζ r D x i * cq B ζ r D y j * D.G i j := by
  conv_lhs => rw [eq_sum hD hN hz hr ho x, eq_sum hD hN hz hr ho y]
  exact B_sum hD hN hz hr ho _ _

theorem cq_zeta (g : E) : cq B ζ r D (ζ g) = cq B ζ r D g ᵥ* D.Z.map (Int.cast : ℤ → ℚ) := by
  have e : ζ g = ∑ j, (cq B ζ r D g ᵥ* D.Z.map (Int.cast : ℤ → ℚ)) j • bv ζ r D j := by
    conv_lhs => rw [eq_sum hD hN hz hr ho g]
    simp only [map_sum, map_smul, zeta_bvec hN hz hr ho D.Bpsi D.s D.Z hD.zeta, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.sum_smul]
  rw [e, cq_sum hD hN hz hr ho]

omit hD hN hz hr ho in
/-- Integral coordinates on an integral lattice containing the basis. -/
theorem cq_int (L' : Submodule ℤ E) (hint : ∀ x ∈ L', ∀ y ∈ L', ∃ k : ℤ, B x y = k)
    (hb : ∀ i, bv ζ r D i ∈ L') {g : E} (hg : g ∈ L') (i : Fin 24) : ∃ n : ℤ, cq B ζ r D g i = n := by
  simp only [cq, coord]
  have : ∀ j, ∃ k : ℤ, B g (bv ζ r D j) = k := fun j => hint g hg _ (hb j)
  choose k hk using this
  exact ⟨∑ j, D.H i j * k j, by simp [hk]⟩

omit hD hN hz hr ho in
theorem ic_eq (L' : Submodule ℤ E) (hint : ∀ x ∈ L', ∀ y ∈ L', ∃ k : ℤ, B x y = k)
    (hb : ∀ i, bv ζ r D i ∈ L') {g : E} (hg : g ∈ L') : (fun i => (ic B ζ r D g i : ℚ)) = cq B ζ r D g := by
  funext i
  obtain ⟨n, hn⟩ := cq_int L' hint hb hg i
  simp [ic, hn]

end

end SRG88O5O11.ModelLink
