import SRG88O5O11.LeechStruct

/-!
# Coordinates of a model in a `ℤ`-basis

In a block model (`r` six orthogonal `A₄` blocks of an even unimodular `ζ`-stable `N₀`, ψ-coordinates of
`BlockGlue`), with flat index `4a + j` (`fl`), `ADJ` the block matrix of `adjM` and `ZP` the shift of `ζ` on
ψ-coordinates:
* `form_flat`: `5 B(g, g') = (ψ(g) ADJ) · ψ(g')`; `psiF_zeta`: `ψ(ζ g) = ψ(g) ZP`;
* for integer rows `Bψ` and `s ≠ 0` let `bᵢ` be the vector with `s ψ(bᵢ) = Bψᵢ` (`bvec`);
* **`coords`**: if `ADJ Bψᵀ Hᵀ Bψ = 5 s² I` (a finite check), every `g ∈ E` is `Σᵢ cᵢ bᵢ` with
  `cᵢ = Σⱼ Hᵢⱼ B(g, bⱼ)`; no dimension argument: `ψ` determines the vector (`reconstruct`);
* `gram_bvec`: `B(bᵢ, bⱼ) = (Bψ ADJ Bψᵀ)ᵢⱼ / 5s²`; `zeta_bvec`: `Bψ ZP = Z Bψ` gives `ζ bᵢ = Σⱼ Zᵢⱼ bⱼ`.
-/

namespace SRG88O5O11.ModelCoords

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.BlockGlue SRG88O5O11.LeechStruct
open scoped Matrix

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- The flat index `4a + j`. -/
def fl : Fin 6 × Fin 4 ≃ Fin 24 := finProdFinEquiv

/-- The block form on flat indices. -/
def ADJ : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of fun m n =>
  if (m : ℕ) / 4 = (n : ℕ) / 4 then adjM ⟨m % 4, by omega⟩ ⟨n % 4, by omega⟩ else 0

/-- `ζ` on ψ-coordinates (row convention). -/
def ZP : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of fun n m =>
  if (n : ℕ) / 4 = (m : ℕ) / 4 then
    (if (m : ℕ) % 4 = 0 then -1 else if (n : ℕ) % 4 + 1 = (m : ℕ) % 4 then 1 else 0)
  else 0

theorem ADJ_fl : ∀ p p' : Fin 6 × Fin 4, ADJ (fl p') (fl p) = if p'.1 = p.1 then adjM p.2 p'.2 else 0 := by
  decide

theorem ZP_fl : ∀ (n : Fin 6 × Fin 4) (a : Fin 6) (j : Fin 4), ZP (fl n) (fl (a, j)) =
    if j = 0 then (if n.1 = a then -1 else 0) else (if n = (a, ⟨j - 1, by omega⟩) then 1 else 0) := by
  decide

/-- ψ on flat indices. -/
def psiF (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (g : E) : Fin 24 → ℚ :=
  fun m => psi B ζ r g (fl.symm m)

/-- The vector with `s ψ = Bψᵢ`. -/
def bvec (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (Bpsi : Matrix (Fin 24) (Fin 24) ℤ) (s : ℕ) (i : Fin 24) : E :=
  vecOf ζ r fun p => (Bpsi i (fl p) : ℚ) / s

/-- The coordinates `cᵢ = Σⱼ Hᵢⱼ B(g, bⱼ)`. -/
def coord (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (Bpsi : Matrix (Fin 24) (Fin 24) ℤ) (s : ℕ)
    (H : Matrix (Fin 24) (Fin 24) ℤ) (g : E) (i : Fin 24) : ℚ :=
  ∑ j, (H i j : ℚ) * B g (bvec ζ r Bpsi s j)

theorem psiF_sum {r : Fin 6 → E} (c : Fin 24 → ℚ) (x : Fin 24 → E) (m : Fin 24) :
    psiF B ζ r (∑ i, c i • x i) m = ∑ i, c i * psiF B ζ r (x i) m := by
  simp only [psiF, psi, map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

section
variable (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hN hz hr ho

/-- `ψ` determines the vector. -/
theorem eq_of_psiF {x y : E} (h : psiF B ζ r x = psiF B ζ r y) : x = y := by
  have hp : psi B ζ r x = psi B ζ r y := funext fun p => by
    have := congrFun h (fl p); simpa [psiF] using this
  rw [reconstruct hN hz hr ho x, reconstruct hN hz hr ho y, hp]

theorem psiF_bvec (Bpsi : Matrix (Fin 24) (Fin 24) ℤ) (s : ℕ) (i m : Fin 24) :
    psiF B ζ r (bvec ζ r Bpsi s i) m = (Bpsi i m : ℚ) / s := by
  rw [psiF, bvec, psi_vecOf hN hz hr ho, Equiv.apply_symm_apply]

theorem form_flat (g g' : E) :
    B g g' = 1 / 5 * ((psiF B ζ r g ᵥ* ADJ.map (Int.cast : ℤ → ℚ)) ⬝ᵥ psiF B ζ r g') := by
  have h5 := form hN hz hr ho g g'
  have : (psiF B ζ r g ᵥ* ADJ.map (Int.cast : ℤ → ℚ)) ⬝ᵥ psiF B ζ r g' =
      ∑ a, ∑ j, (∑ i, (adjM j i : ℚ) * psi B ζ r g (a, i)) * psi B ζ r g' (a, j) := by
    simp only [dotProduct, Matrix.vecMul, Matrix.map_apply, psiF]
    rw [← Equiv.sum_comp fl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp fl, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ADJ_fl, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this, ← h5]; ring

/-- **Coordinates in the basis `bᵢ`.** -/
theorem coords (Bpsi : Matrix (Fin 24) (Fin 24) ℤ) (s : ℕ) (hs : s ≠ 0) (H : Matrix (Fin 24) (Fin 24) ℤ)
    (hid : ADJ * Bpsiᵀ * Hᵀ * Bpsi = ((5 * s ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ)) (g : E) :
    g = ∑ i, coord B ζ r Bpsi s H g i • bvec ζ r Bpsi s i := by
  set Bq := Bpsi.map (Int.cast : ℤ → ℚ) with hBq
  set Hq := H.map (Int.cast : ℤ → ℚ) with hHq
  set Aq := ADJ.map (Int.cast : ℤ → ℚ) with hAq
  have hid' : Aq * Bqᵀ * Hqᵀ * Bq = (5 * (s : ℚ) ^ 2) • (1 : Matrix (Fin 24) (Fin 24) ℚ) := by
    have key : ∀ A C : Matrix (Fin 24) (Fin 24) ℤ,
        (A * C).map (Int.cast : ℤ → ℚ) = A.map Int.cast * C.map Int.cast :=
      fun A C => Matrix.map_mul (f := Int.castRingHom ℚ)
    have h := congrArg (fun M => M.map (Int.cast : ℤ → ℚ)) hid
    simp only [key, Matrix.transpose_map] at h
    rw [hAq, hBq, hHq, h]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have hpb : ∀ j, psiF B ζ r (bvec ζ r Bpsi s j) = (1 / (s : ℚ)) • Bq j := fun j => by
    funext m; rw [psiF_bvec hN hz hr ho]; simp [hBq, div_eq_inv_mul]
  have hc : (fun i => coord B ζ r Bpsi s H g i) =
      (1 / (5 * s) : ℚ) • ((psiF B ζ r g ᵥ* Aq) ᵥ* Bqᵀ ᵥ* Hqᵀ) := by
    funext i
    simp only [coord, form_flat hN hz hr ho, hpb, smul_eq_mul, Pi.smul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, hHq, hAq, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_congr rfl fun x _ => by ring
  apply eq_of_psiF hN hz hr ho
  funext q
  rw [psiF_sum]
  have e : ∑ i, coord B ζ r Bpsi s H g i * psiF B ζ r (bvec ζ r Bpsi s i) q =
      (1 / s : ℚ) * (((fun i => coord B ζ r Bpsi s H g i) ᵥ* Bq) q) := by
    simp only [hpb, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hc, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hid', Matrix.vecMul_smul, Matrix.vecMul_one]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The Gram matrix of the `bᵢ`. -/
theorem gram_bvec (Bpsi : Matrix (Fin 24) (Fin 24) ℤ) (s : ℕ) (hs : s ≠ 0) (G : Matrix (Fin 24) (Fin 24) ℤ)
    (hG : Bpsi * ADJ * Bpsiᵀ = ((5 * s ^ 2 : ℕ) : ℤ) • G) (i j : Fin 24) :
    B (bvec ζ r Bpsi s i) (bvec ζ r Bpsi s j) = G i j := by
  have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have e := congrArg (fun M => (M i j : ℚ)) hG
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast] at e
  rw [form_flat hN hz hr ho]
  simp only [dotProduct, Matrix.vecMul, Matrix.map_apply, psiF_bvec hN hz hr ho]
  have : (G i j : ℚ) = 1 / (5 * s ^ 2) * ∑ m, (∑ n, (Bpsi i n : ℚ) * ADJ n m) * Bpsi j m := by
    rw [e]; push_cast; field_simp
  rw [this, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp

omit hN hr ho in
theorem psiF_zeta (g : E) : psiF B ζ r (ζ g) = psiF B ζ r g ᵥ* ZP.map (Int.cast : ℤ → ℚ) := by
  funext m
  obtain ⟨⟨a, j⟩, rfl⟩ := fl.surjective m
  simp only [psiF, Equiv.symm_apply_apply, psi_zeta hz, Matrix.vecMul, dotProduct, Matrix.map_apply]
  rw [← Equiv.sum_comp fl]
  simp only [Equiv.symm_apply_apply, ZP_fl]
  split_ifs with hj
  · rw [Fintype.sum_prod_type]
    simp only [apply_ite (Int.cast : ℤ → ℚ), Int.cast_neg, Int.cast_one, Int.cast_zero, mul_ite, mul_neg,
      mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    simp [Finset.sum_neg_distrib]
  · simp only [apply_ite (Int.cast : ℤ → ℚ), Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp

theorem zeta_bvec (Bpsi : Matrix (Fin 24) (Fin 24) ℤ) (s : ℕ) (Z : Matrix (Fin 24) (Fin 24) ℤ)
    (hZ : Bpsi * ZP = Z * Bpsi) (i : Fin 24) :
    ζ (bvec ζ r Bpsi s i) = ∑ j, (Z i j : ℚ) • bvec ζ r Bpsi s j := by
  apply eq_of_psiF hN hz hr ho
  funext m
  rw [psiF_zeta hz, psiF_sum]
  have e := congrArg (fun M => (M i m : ℚ)) hZ
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] at e
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, psiF_bvec hN hz hr ho]
  calc ∑ x, (Bpsi i x : ℚ) / s * (ZP x m : ℚ) = (∑ x, (Bpsi i x : ℚ) * ZP x m) * (s : ℚ)⁻¹ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = (∑ x, (Z i x : ℚ) * Bpsi x m) * (s : ℚ)⁻¹ := by rw [e]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring

end

end SRG88O5O11.ModelCoords
