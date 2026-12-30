import SRG88O5O11.ModelLink
import SRG88O5O11.StructLagr

/-!
# The Lagrangian of the structure theorem in model coordinates

Let `N ⊇ L₀` be the even unimodular `ζ`-stable lattice of `Struct.exists_unimodular`, and suppose a model
(`Data` with `Data.OK`, blocks `r` of some `N₀`) has its basis vectors `bᵢ` in `N`.  With integer coordinates
`ic x` and `F x = (ic x) PT mod 5` (`Fv`):
* `J_Fv`: `J(F x, F y) ≡ 5 β(x, y) = ic x (Y G) ic yᵀ (mod 5)` for `x, y ∈ N`, `β(x, y) = b((1 − ζ)⁻¹x, y)`;
* `Wl`: `F(Λ)` for `Λ = L₀ + (1 − ζ)N` (`Struct.Lag`) as a subspace of `F₅⁶`;
* **`Wl_iso`** (from `Lag_iso`) and **`Wl_coiso`** (from `Lag_max`, lifting by `Ls`): `F(Λ)` is a Lagrangian of
  `J` in the sense of `LagrChart`.
-/

namespace SRG88O5O11.ModelLagr

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.BlockGlue SRG88O5O11.ModelCoords SRG88O5O11.ModelLink SRG88O5O11.Struct
open scoped Matrix

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- `F x = ic x · PT mod 5`. -/
def Fv {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (D : Data) (x : E) : LagrChart.V :=
  (fun i => ((ic B ζ r D x i : ℤ) : ZMod 5)) ᵥ* D.PT

theorem cq_sub {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E)
    (r : Fin 6 → E) (D : Data) (x y : E) : cq B ζ r D (x - y) = cq B ζ r D x - cq B ζ r D y := by
  funext i; simp [coord, mul_sub, Finset.sum_sub_distrib]

section
variable {σ : G ≃g G} {hσ5 : σ ^ 5 = 1} {N N₀ : Submodule ℤ (Esp σ)} {D : Data} (hD : D.OK)
  (hN₀ : PositiveEvenUnimodular (bE σ hσ5) N₀ 24) (hz₀ : IsZeta (bE σ hσ5) N₀ (zetaE σ hσ5))
  {r : Fin 6 → Esp σ} (hr : ∀ a, IsBlock (bE σ hσ5) N₀ (zetaE σ hσ5) (r a)) (ho : Orth (bE σ hσ5) (zetaE σ hσ5) r)
  (hNint : N ≤ (bE σ hσ5).dualSubmodule N) (hb : ∀ i, bv (zetaE σ hσ5) r D i ∈ N)

local notation "cqv" => cq (bE σ hσ5) (zetaE σ hσ5) r D
local notation "icv" => ic (bE σ hσ5) (zetaE σ hσ5) r D
local notation "Fvv" => Fv (bE σ hσ5) (zetaE σ hσ5) r D

include hNint in
omit hD hN₀ hz₀ hr ho hb in
theorem Nint : ∀ x ∈ N, ∀ y ∈ N, ∃ k : ℤ, bE σ hσ5 x y = k := by
  intro x hx y hy
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hNint hx y hy)
  exact ⟨k, by rw [← hk, algebraMap_int_eq, eq_intCast]⟩

include hNint hb in
omit hD hN₀ hz₀ hr ho in
theorem cq_icv {x : Esp σ} (hx : x ∈ N) : cqv x = fun i => (icv x i : ℚ) :=
  (ic_eq N (Nint hNint) hb hx).symm

include hD hN₀ hz₀ hr ho

/-- `(1 − ζ)⁻¹` in coordinates: `cq (oinv x) = (1/5) cq x Y`. -/
theorem cq_oinv (x : Esp σ) :
    cqv (oinv σ hσ5 x) = (1 / 5 : ℚ) • (cqv x ᵥ* D.Y.map (Int.cast : ℤ → ℚ)) := by
  set a : Fin 24 → ℚ := (1 / 5 : ℚ) • (cqv x ᵥ* D.Y.map (Int.cast : ℤ → ℚ)) with ha
  have hx' : oinv σ hσ5 x = ∑ i, a i • bv (zetaE σ hσ5) r D i := by
    apply oinv_eq
    rw [eq_sum hD hN₀ hz₀ hr ho (_ - _), eq_sum hD hN₀ hz₀ hr ho x]
    congr 1; funext i; congr 1
    rw [cq_sub, cq_zeta hD hN₀ hz₀ hr ho, cq_sum hD hN₀ hz₀ hr ho]
    have key : ∀ A C : Matrix (Fin 24) (Fin 24) ℤ,
        (A * C).map (Int.cast : ℤ → ℚ) = A.map Int.cast * C.map Int.cast :=
      fun A C => Matrix.map_mul (f := Int.castRingHom ℚ)
    have hY : D.Y.map (Int.cast : ℤ → ℚ) * (1 - D.Z.map Int.cast) = (5 : ℚ) • 1 := by
      have h1 := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hD.Y_five
      simp only [key] at h1
      have e1 : (1 - D.Z).map (Int.cast : ℤ → ℚ) = 1 - D.Z.map Int.cast := by
        ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [e1] at h1; rw [h1]; ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
    have : a - a ᵥ* D.Z.map (Int.cast : ℤ → ℚ) = a ᵥ* (1 - D.Z.map (Int.cast : ℤ → ℚ)) := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    rw [this, ha, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hY, Matrix.vecMul_smul, Matrix.vecMul_one]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx', cq_sum hD hN₀ hz₀ hr ho]

theorem B_vec (x y : Esp σ) :
    bE σ hσ5 x y = (cqv x ᵥ* D.G.map (Int.cast : ℤ → ℚ)) ⬝ᵥ cqv y := by
  rw [B_cq hD hN₀ hz₀ hr ho]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `5 β(x, y)` in coordinates. -/
theorem five_beta (x y : Esp σ) :
    5 * bE σ hσ5 (oinv σ hσ5 x) y =
      (cqv x ᵥ* (D.Y * D.G).map (Int.cast : ℤ → ℚ)) ⬝ᵥ cqv y := by
  have key : (D.Y * D.G).map (Int.cast : ℤ → ℚ) = D.Y.map Int.cast * D.G.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [B_vec hD hN₀ hz₀ hr ho, cq_oinv hD hN₀ hz₀ hr ho, Matrix.smul_vecMul, smul_dotProduct,
    Matrix.vecMul_vecMul, key]
  simp only [smul_eq_mul]
  ring

end

theorem cast_vm_dot {R : Type*} [CommRing R] (a b : Fin 24 → ℤ) (M : Matrix (Fin 24) (Fin 24) ℤ) :
    (((a ᵥ* M) ⬝ᵥ b : ℤ) : R) = ((fun i => (a i : R)) ᵥ* M.map (Int.cast : ℤ → R)) ⬝ᵥ fun i => (b i : R) := by
  simp [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]

/-- `J(F x, F y) ≡ ic x (Y G) ic yᵀ`. -/
theorem J_Fv {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E)
    (r : Fin 6 → E) {D : Data} (hD : D.OK) (x y : E) :
    LagrChart.J (Fv B ζ r D x) (Fv B ζ r D y) =
      (((ic B ζ r D x ᵥ* (D.Y * D.G)) ⬝ᵥ ic B ζ r D y : ℤ) : ZMod 5) := by
  rw [J_eq, cast_vm_dot, hD.beta, Fv, Fv]
  set u : Fin 24 → ZMod 5 := fun i => ((ic B ζ r D x i : ℤ) : ZMod 5)
  set v : Fin 24 → ZMod 5 := fun i => ((ic B ζ r D y i : ℤ) : ZMod 5)
  rw [show v ᵥ* D.PT = D.PTᵀ *ᵥ v by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose],
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-! ### The Lagrangian `F(Λ)` -/

section Lagr
variable (hG : IsSRG88 G) {σ : G ≃g G} (hord : orderOf σ = 5) (hσ5 : σ ^ 5 = 1)
  {N N₀ : Submodule ℤ (Esp σ)} {D : Data} (hD : D.OK)
  (hN₀ : PositiveEvenUnimodular (bE σ hσ5) N₀ 24) (hz₀ : IsZeta (bE σ hσ5) N₀ (zetaE σ hσ5))
  {r : Fin 6 → Esp σ} (hr : ∀ a, IsBlock (bE σ hσ5) N₀ (zetaE σ hσ5) (r a)) (ho : Orth (bE σ hσ5) (zetaE σ hσ5) r)
  (hNint : N ≤ (bE σ hσ5).dualSubmodule N) (hb : ∀ i, bv (zetaE σ hσ5) r D i ∈ N)
  (hNζ : ∀ x ∈ N, zetaE σ hσ5 x ∈ N) (hL0N : L0 σ hσ5 ≤ N)

/-- `F(Λ)`, spanned. -/
def Wl (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (N : Submodule ℤ (Esp σ)) (r : Fin 6 → Esp σ) (D : Data) :
    Submodule (ZMod 5) LagrChart.V :=
  Submodule.span (ZMod 5) (Fv (bE σ hσ5) (zetaE σ hσ5) r D '' (Lag σ hσ5 N : Set (Esp σ)))

include hD hN₀ hz₀ hr ho hNint hb in
/-- `5 β(x, y)` is the integer `ic x (Y G) ic yᵀ` on `N`. -/
theorem val_eq {x y : Esp σ} (hx : x ∈ N) (hy : y ∈ N) :
    ((((ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* (D.Y * D.G)) ⬝ᵥ ic (bE σ hσ5) (zetaE σ hσ5) r D y : ℤ)) : ℚ) =
      5 * bE σ hσ5 (oinv σ hσ5 x) y := by
  rw [five_beta hD hN₀ hz₀ hr ho, cq_icv hNint hb hx, cq_icv hNint hb hy, cast_vm_dot]

include hG hD hN₀ hz₀ hr ho hNint hb hNζ hL0N in
theorem J_Lag {x y : Esp σ} (hx : x ∈ Lag σ hσ5 N) (hy : y ∈ Lag σ hσ5 N) :
    LagrChart.J (Fv (bE σ hσ5) (zetaE σ hσ5) r D x) (Fv (bE σ hσ5) (zetaE σ hσ5) r D y) = 0 := by
  have hle := Lag_le σ hσ5 N hL0N hNζ
  obtain ⟨k, hk⟩ := Lag_iso hG σ hσ5 N hL0N hNint hNζ x y hx hy
  have e := val_eq hσ5 hD hN₀ hz₀ hr ho hNint hb (hle hx) (hle hy)
  rw [hk] at e
  have e' : (ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* (D.Y * D.G)) ⬝ᵥ ic (bE σ hσ5) (zetaE σ hσ5) r D y = 5 * k := by
    exact_mod_cast e
  rw [J_Fv _ _ _ hD, e']
  push_cast
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]

include hG hD hN₀ hz₀ hr ho hNint hb hNζ hL0N in
/-- **`F(Λ)` is isotropic.** -/
theorem Wl_iso : LagrChart.Isotropic (Wl σ hσ5 N r D) := by
  have h2 : ∀ y ∈ Lag σ hσ5 N, ∀ v ∈ Wl σ hσ5 N r D, LagrChart.J v (Fv (bE σ hσ5) (zetaE σ hσ5) r D y) = 0 := by
    intro y hy v hv
    have hle : Wl σ hσ5 N r D ≤ LinearMap.ker (LagrChart.J (Fv (bE σ hσ5) (zetaE σ hσ5) r D y)) := by
      rw [Wl, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      exact J_Lag hG hσ5 hD hN₀ hz₀ hr ho hNint hb hNζ hL0N hy hx
    rw [LagrChart.J_antisymm, show LagrChart.J (Fv (bE σ hσ5) (zetaE σ hσ5) r D y) v = 0 from hle hv, neg_zero]
  intro v hv w hw
  have hle : Wl σ hσ5 N r D ≤ LinearMap.ker (LagrChart.J v) := by
    rw [Wl, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    exact h2 y hy v hv
  simpa using hle hw

include hG hord hD hN₀ hz₀ hr ho hNint hb hNζ hL0N in
/-- **`F(Λ)` is coisotropic** (`Lag_max`, lifting by `Ls`). -/
theorem Wl_coiso : LagrChart.CoIsotropic (Wl σ hσ5 N r D) := by
  intro v hv
  set c : Fin 24 → ℤ := fun i => (((v ᵥ* D.Ls) i).val : ℤ) with hc
  set x : Esp σ := ∑ i, (c i : ℚ) • bv (zetaE σ hσ5) r D i with hxdef
  have hxN : x ∈ N := by
    refine Submodule.sum_mem _ fun i _ => ?_
    convert Submodule.smul_mem N (c i) (hb i) using 1
  have hic : ic (bE σ hσ5) (zetaE σ hσ5) r D x = c := by
    funext i
    simp only [ic, hxdef, cq_sum hD hN₀ hz₀ hr ho, Int.floor_intCast]
  have hFx : Fv (bE σ hσ5) (zetaE σ hσ5) r D x = v := by
    rw [Fv, hic]
    have : (fun i => ((c i : ℤ) : ZMod 5)) = v ᵥ* D.Ls := by
      funext i; simp [hc]
    rw [this, Matrix.vecMul_vecMul, hD.lifts, Matrix.vecMul_one]
  have hle := Lag_le σ hσ5 N hL0N hNζ
  have hxL : x ∈ Lag σ hσ5 N := by
    apply Lag_max hG σ hord hσ5 N hNζ x hxN
    intro y hy
    have hyL : y ∈ Lag σ hσ5 N := le_sup_left (a := L0 σ hσ5) hy
    have hJ := hv _ (Submodule.subset_span ⟨y, hyL, rfl⟩)
    rw [← hFx, J_Fv _ _ _ hD] at hJ
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hJ
    have e := val_eq hσ5 hD hN₀ hz₀ hr ho hNint hb hxN (hle hyL)
    rw [hm] at e
    refine ⟨m, ?_⟩
    push_cast at e
    linarith
  rw [← hFx]
  exact Submodule.subset_span ⟨x, hxL, rfl⟩

end Lagr

end SRG88O5O11.ModelLagr
