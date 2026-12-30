import SRG88O5O11.StructSpace

/-!
# The structure theorem, part 2: the trace form and the lattice `L₀`

* `B0_wv_wv`: `B₀(w_x, w_y) = T_{yx} − (1/5) Σ_j T(y, σʲx)`;
* `zeta_wv`: `ζ w_y = w_{σy}`;
* `herm_wv`: `B₀(w_x, w_y) − B₀(w_x, ζ w_y) = T_{yx} − T_{σy,x}` is an integer (Hermitian
  integrality), and `five_wv`: `5 B₀(w_x, w_y)` is an integer;
* `bE = 3 B₀ + B₀(·, ζ·) + B₀(·, ζ⁻¹·)`, the trace form: symmetric, positive definite
  (`bE x x = |x|² + |x + ζx|²`), `ζ`-invariant; `ζ` has no fixed vector and `1 + ζ + … + ζ⁴ = 0` on `E`.
-/

namespace SRG88O5O11.Struct

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.Census

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem pm_single (σ : G ≃g G) (x : Fin 88) :
    (pm ℚ σ).mulVec (Pi.single x 1) = Pi.single (σ x) (1 : ℚ) := by
  funext z
  have h := pm_mulVec σ (Pi.single x (1 : ℚ)) (σ.symm z)
  rw [RelIso.apply_symm_apply] at h
  rw [h]
  simp only [Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro hz; rw [← hz, RelIso.apply_symm_apply]
  · intro hz; rw [hz, RelIso.symm_apply_apply]

omit [DecidableRel G.Adj] in
theorem pm_pow_single (σ : G ≃g G) (j : ℕ) (x : Fin 88) :
    (pm ℚ σ ^ j).mulVec (Pi.single x 1) = Pi.single ((σ ^ j) x) (1 : ℚ) := by
  rw [pm_pow, pm_single]

omit [DecidableRel G.Adj] in
theorem avg_single (σ : G ≃g G) (x : Fin 88) :
    (avg σ).mulVec (Pi.single x 1) = (1 / 5 : ℚ) • ∑ j ∈ range 5, Pi.single ((σ ^ j) x) (1 : ℚ) := by
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [pm_pow_single]

theorem formVec_single (y x : Fin 88) : formVec G (Pi.single x 1) y = (censusForm G y x : ℚ) := by
  simp [formVec_apply, Pi.single_apply]

/-- **The Gram matrix of the vertex vectors in `E`.** -/
theorem B0_wv_wv (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Fin 88) :
    B0 σ (wv σ hσ5 x) (wv σ hσ5 y) =
      (censusForm G y x : ℚ) - (1 / 5) * ∑ j ∈ range 5, (censusForm G y ((σ ^ j) x) : ℚ) := by
  rw [B0_wv hG σ hσ5 _ (sub_avg_mem σ hσ5 _) y _ (wv_val σ hσ5 x)]
  have hlin : ∀ (v w : Fin 88 → ℚ), formVec G (v - w) y = formVec G v y - formVec G w y := by
    intro v w
    simp only [formVec_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hlin, formVec_single, avg_single]
  congr 1
  simp only [formVec_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.single_apply]
  ring

theorem zeta_wv (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y : Fin 88) :
    zetaE σ hσ5 (wv σ hσ5 y) = wv σ hσ5 (σ y) := by
  apply Subtype.ext
  have h1 : (pm ℚ σ).mulVec ((avg σ).mulVec (Pi.single y 1)) = (avg σ).mulVec (Pi.single y 1) := by
    rw [Matrix.mulVec_mulVec, pm_mul_avg σ hσ5]
  have h2 : (avg σ).mulVec (Pi.single (σ y) 1) = (avg σ).mulVec (Pi.single y (1 : ℚ)) := by
    rw [← pm_single, Matrix.mulVec_mulVec, avg_mul_pm σ hσ5]
  rw [zetaE_val, wv_val, wv_val, Matrix.mulVec_mulVec, pm_censusRoot, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, h1, pm_single, h2]

omit [DecidableRel G.Adj] in
theorem pow_succ_apply (σ : G ≃g G) (j : ℕ) (x : Fin 88) : (σ ^ (j + 1)) x = σ ((σ ^ j) x) := by
  rw [pow_succ']
  rfl

theorem censusForm_pow_shift (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y x : Fin 88) :
    ∑ j ∈ range 5, (censusForm G (σ y) ((σ ^ j) x) : ℚ) =
      ∑ j ∈ range 5, (censusForm G y ((σ ^ j) x) : ℚ) := by
  have h : ∀ j, (censusForm G (σ y) ((σ ^ (j + 1)) x) : ℚ) = censusForm G y ((σ ^ j) x) := by
    intro j
    rw [pow_succ_apply, censusForm_map]
  have h4 : (censusForm G y ((σ ^ 4) x) : ℚ) = censusForm G (σ y) x := by
    rw [← h 4, hσ5]
    rfl
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ]
  simp only [h]
  rw [h4, pow_zero]
  rfl

/-- **Hermitian integrality**: `B₀(w_x, w_y) − B₀(w_x, ζ w_y) = T_{yx} − T_{σy, x}`. -/
theorem herm_wv (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Fin 88) :
    B0 σ (wv σ hσ5 x) (wv σ hσ5 y) - B0 σ (wv σ hσ5 x) (zetaE σ hσ5 (wv σ hσ5 y)) =
      ((censusForm G y x - censusForm G (σ y) x : ℤ) : ℚ) := by
  rw [zeta_wv, B0_wv_wv hG, B0_wv_wv hG, censusForm_pow_shift σ hσ5]
  push_cast
  ring

/-- `5 B₀(w_x, w_y)` is an integer. -/
theorem five_wv (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Fin 88) :
    5 * B0 σ (wv σ hσ5 x) (wv σ hσ5 y) =
      ((5 * censusForm G y x - ∑ j ∈ range 5, censusForm G y ((σ ^ j) x) : ℤ) : ℚ) := by
  rw [B0_wv_wv hG]
  push_cast
  ring

/-! ### The trace form -/

/-- **The trace form** `b = 3 B₀ + B₀(·, ζ·) + B₀(·, ζ⁻¹·)`. -/
def bE (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : BilinForm ℚ (Esp σ) :=
  (3 : ℚ) • B0 σ + (B0 σ).compl₂ (zetaE σ hσ5).toLinearMap +
    (B0 σ).compl₂ (zetaE σ hσ5).symm.toLinearMap

set_option maxRecDepth 4096 in
theorem bE_apply (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    bE σ hσ5 x y = 3 * B0 σ x y + B0 σ x (zetaE σ hσ5 y) + B0 σ x ((zetaE σ hσ5).symm y) := rfl

theorem B0_zeta_symm (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    B0 σ x ((zetaE σ hσ5).symm y) = B0 σ (zetaE σ hσ5 x) y := by
  rw [← B0_zeta σ hσ5 x, LinearEquiv.apply_symm_apply]

theorem bE_symm (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : (bE σ hσ5).IsSymm := by
  constructor
  intro x y
  simp only [bE_apply]
  rw [B0_zeta_symm, B0_zeta_symm, (B0_symm σ).eq x y, (B0_symm σ).eq (zetaE σ hσ5 x) y,
    (B0_symm σ).eq x (zetaE σ hσ5 y)]
  ring

theorem bE_self (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    bE σ hσ5 x x = B0 σ x x + B0 σ (x + zetaE σ hσ5 x) (x + zetaE σ hσ5 x) := by
  rw [bE_apply, B0_zeta_symm]
  simp only [map_add, LinearMap.add_apply]
  rw [B0_zeta σ hσ5, (B0_symm σ).eq (zetaE σ hσ5 x) x]
  ring

theorem bE_pos (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) (hx : x ≠ 0) : 0 < bE σ hσ5 x x := by
  rw [bE_self]
  have h1 := B0_pos σ x hx
  have h2 : 0 ≤ B0 σ (x + zetaE σ hσ5 x) (x + zetaE σ hσ5 x) := by
    by_cases h : x + zetaE σ hσ5 x = 0
    · rw [h]; simp
    · exact (B0_pos σ _ h).le
  linarith

theorem bE_zeta (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    bE σ hσ5 (zetaE σ hσ5 x) (zetaE σ hσ5 y) = bE σ hσ5 x y := by
  simp only [bE_apply]
  rw [B0_zeta, B0_zeta, B0_zeta_symm, B0_zeta_symm, B0_zeta]

/-! ### `ζ` has order 5 and no fixed vector -/

theorem avg_censusRoot (σ : G ≃g G) : avg σ * censusRoot G = censusRoot G * avg σ := by
  have hpow : ∀ j : ℕ, pm ℚ σ ^ j * censusRoot G = censusRoot G * pm ℚ σ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, pm_censusRoot, ← mul_assoc, ih, mul_assoc]
  rw [avg, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hpow j

/-- `x + ζx + ζ²x + ζ³x + ζ⁴x = 0` on `E`. -/
theorem sum_zeta_pow (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    ∑ j ∈ range 5, ((zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) ^ j) x = 0 := by
  obtain ⟨c, hc, hcx⟩ := Submodule.mem_map.mp x.2
  apply Subtype.ext
  rw [Submodule.coe_sum]
  have hz : ∀ j, (((zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) ^ j) x).val = (pm ℚ σ ^ j).mulVec x.val := by
    intro j
    exact zetaL_pow_val σ hσ5 j x
  simp only [hz]
  rw [← Matrix.sum_mulVec]
  have h5 : (∑ j ∈ range 5, pm ℚ σ ^ j) = (5 : ℚ) • avg σ := by
    rw [avg, smul_smul]
    norm_num
  rw [h5, Matrix.smul_mulVec, ← hcx]
  change (5 : ℚ) • (avg σ).mulVec ((censusRoot G).mulVec c) = 0
  rw [Matrix.mulVec_mulVec, avg_censusRoot, ← Matrix.mulVec_mulVec, (mem_antiQ σ c).mp hc,
    Matrix.mulVec_zero, smul_zero]

/-- **`ζ` has no fixed vector on `E`.** -/
theorem zeta_nofix (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) (hx : zetaE σ hσ5 x = x) : x = 0 := by
  have hpow : ∀ j, ((zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) ^ j) x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      exact hx
  have h := sum_zeta_pow σ hσ5 x
  simp only [hpow, Finset.sum_const, Finset.card_range] at h
  have h5 : (5 : ℚ) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℚ] at h
    exact_mod_cast h
  exact (smul_eq_zero.mp h5).resolve_left (by norm_num)

/-! ### The lattice `L₀` -/

/-- **`L₀`: the lattice of the vertex vectors in `E`.** -/
def L0 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : Submodule ℤ (Esp σ) :=
  Submodule.span ℤ (Set.range (wv σ hσ5))

theorem censusForm_symm (x y : Fin 88) : censusForm G x y = censusForm G y x :=
  (censusForm_isSymm G).apply y x

end SRG88O5O11.Struct
