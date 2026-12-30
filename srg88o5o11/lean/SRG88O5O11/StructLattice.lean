import SRG88O5O11.StructForm

/-!
# The structure theorem, part 3: `E` has dimension 24 and `L₀` is a lattice in it

* `Esp_eq_range`: `E` is the range of `(1 − avg) W` (as `Census.space_eq_range` for the invariant part);
* `finrank_Esp`: **`dim E = 24`** (the idempotent `(1 − avg) W` has trace `33 − 9`);
* `L0_span`: the vertex vectors span `E`; `L0_fg`: `L₀` is finitely generated;
* `zeta_mem_L0`: `ζ L₀ ⊆ L₀`;
* `dual_L0`: **`45 L₀^{#b} ⊆ L₀`** (from the frame identity and `(3 + ζ + ζ⁻¹)(2 − ζ − ζ⁻¹) = 5`).
-/

namespace SRG88O5O11.Struct

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.Census

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

theorem censusRoot_mem_antiQ (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ antiQ σ) :
    (censusRoot G).mulVec c ∈ antiQ σ := by
  rw [mem_antiQ, Matrix.mulVec_mulVec, avg_censusRoot, ← Matrix.mulVec_mulVec, (mem_antiQ σ c).mp hc,
    Matrix.mulVec_zero]

/-- `E` is the range of `(1 − avg) W`. -/
theorem Esp_eq_range (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) :
    Esp σ = LinearMap.range ((1 - avg σ) * projW ℚ G).mulVecLin := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
    refine LinearMap.mem_range.mpr ⟨(censusRoot G).mulVec c, ?_⟩
    change ((1 - avg σ) * projW ℚ G).mulVec ((censusRoot G).mulVec c) = (censusRoot G).mulVec c
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec c (projW ℚ G), projW_mul_censusRoot hG,
      Matrix.sub_mulVec, Matrix.one_mulVec,
      (mem_antiQ σ _).mp (censusRoot_mem_antiQ σ c hc), sub_zero]
  · intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    change ((1 - avg σ) * projW ℚ G).mulVec v ∈ Esp σ
    have hc : (1 - avg σ) * projW ℚ G = projW ℚ G * (1 - avg σ) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, avg_mul_projW]
    rw [hc, ← Matrix.mulVec_mulVec, projW_mulVec hG]
    have ha : (1 - avg σ).mulVec v ∈ antiQ σ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_avg_mem σ hσ5 v
    exact Submodule.mem_map.mpr ⟨_, (antiQ σ).smul_mem _
      ((antiQ σ).sub_mem ((antiQ σ).smul_mem _ ha) (censusRoot_mem_antiQ σ _ ha)), rfl⟩

/-- **`E` has dimension 24.** -/
theorem finrank_Esp (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) :
    Module.finrank ℚ (Esp σ) = 24 := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  rw [Esp_eq_range hG σ hσ5]
  change ((1 - avg σ) * projW ℚ G).rank = 24
  have hWW := projW_mul_self ℚ hG
  have hAA := avg_mul_avg σ hσ5
  have hAW := avg_mul_projW σ
  have hidem : ((1 - avg σ) * projW ℚ G) * ((1 - avg σ) * projW ℚ G) = (1 - avg σ) * projW ℚ G := by
    have hc : (1 - avg σ) * projW ℚ G = projW ℚ G * (1 - avg σ) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hAW]
    rw [mul_assoc, ← mul_assoc (projW ℚ G), ← hc, mul_assoc _ (projW ℚ G), hWW, ← mul_assoc]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hAA, sub_self, sub_zero]
  have hrank := GraphCert.matrix_trace_eq_rank_of_idempotent _ hidem
  have hidem9 : (avg σ * projW ℚ G) * (avg σ * projW ℚ G) = avg σ * projW ℚ G := by
    rw [mul_assoc, ← mul_assoc (projW ℚ G), ← hAW, mul_assoc _ (projW ℚ G), hWW, ← mul_assoc, hAA]
  have h9 := GraphCert.matrix_trace_eq_rank_of_idempotent _ hidem9
  have hr9 : (avg σ * projW ℚ G).rank = 9 := rank_invariant_range hG σ hord
  have hW : (projW ℚ G).trace = 33 := by
    have h := trace_pm_projW ℚ (1 : G ≃g G)
    rw [pm_one, one_mul, phi_one, adjCount_one] at h
    rw [h]
    norm_num
  have htr : ((1 - avg σ) * projW ℚ G).trace = 24 := by
    rw [sub_mul, one_mul, Matrix.trace_sub, hW, h9, hr9]
    norm_num
  rw [htr] at hrank
  exact_mod_cast hrank.symm

/-- The vertex vectors span `E`. -/
theorem L0_span (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) :
    Submodule.span ℚ (Set.range (wv σ hσ5)) = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨c, hc, hcu⟩ := Submodule.mem_map.mp u.2
  have hu : u = ∑ y, c y • wv σ hσ5 y := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, wv_val, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    rw [← hcu]
    change (censusRoot G).mulVec c = _
    congr 1
    have hdec : ∑ y, c y • Pi.single y (1 : ℚ) = c := by
      funext z
      simp [Finset.sum_apply, Pi.single_apply]
    have havg : ∑ y, c y • (avg σ).mulVec (Pi.single y (1 : ℚ)) = 0 := by
      simp only [← Matrix.mulVec_smul]
      rw [← Matrix.mulVec_sum, hdec]
      exact (mem_antiQ σ c).mp hc
    simp only [smul_sub, Finset.sum_sub_distrib, hdec, havg, sub_zero]
  rw [hu]
  exact Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self y))

theorem L0_fg (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : (L0 σ hσ5).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem zeta_mem_L0 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) (hx : x ∈ L0 σ hσ5) :
    zetaE σ hσ5 x ∈ L0 σ hσ5 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    rw [zeta_wv]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [map_zsmul]; exact Submodule.smul_mem _ k ha

/-! ### The dual of `L₀` -/

theorem zeta_symm_eq (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    (zetaE σ hσ5).symm x = ((zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) ^ 4) x := rfl

theorem zeta_pow_mem_L0 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (j : ℕ) (x : Esp σ) (hx : x ∈ L0 σ hσ5) :
    ((zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) ^ j) x ∈ L0 σ hσ5 := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact zeta_mem_L0 σ hσ5 _ ih

theorem zeta_symm_mem_L0 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) (hx : x ∈ L0 σ hσ5) :
    (zetaE σ hσ5).symm x ∈ L0 σ hσ5 := by
  rw [zeta_symm_eq]
  exact zeta_pow_mem_L0 σ hσ5 4 x hx

/-- `b(u, 2w − ζw − ζ⁻¹w) = 5 B₀(u, w)`: `(3 + ζ + ζ⁻¹)(2 − ζ − ζ⁻¹) = 5` on `E`. -/
theorem bE_two_minus (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (u w : Esp σ) :
    bE σ hσ5 u ((2 : ℚ) • w - zetaE σ hσ5 w - (zetaE σ hσ5).symm w) = 5 * B0 σ u w := by
  set Z := (zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) with hZ
  have hs := sum_zeta_pow σ hσ5 w
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_apply_eq_self]
    at hs
  have h1 : zetaE σ hσ5 w = (Z ^ 1) w := by rw [pow_one]; rfl
  have h2 : zetaE σ hσ5 (zetaE σ hσ5 w) = (Z ^ 2) w := by rw [pow_two, mul_apply_eq_comp]; rfl
  have h4 : (zetaE σ hσ5).symm w = (Z ^ 4) w := rfl
  have h3 : (zetaE σ hσ5).symm ((zetaE σ hσ5).symm w) = (Z ^ 3) w := by
    rw [h4, zeta_symm_eq, ← mul_apply_eq_comp, ← pow_add]
    have : (Z ^ (4 + 4)) w = (Z ^ 3) w := by
      rw [show 4 + 4 = 5 + 3 by rfl, pow_add, mul_apply_eq_comp]
      have h5 : ∀ v, (Z ^ 5) v = v := fun v => by
        have := zetaL_pow_five σ hσ5
        change (zetaL σ hσ5 ^ 5) v = v
        rw [this]
        rfl
      exact h5 _
    exact this
  have hzs : zetaE σ hσ5 ((zetaE σ hσ5).symm w) = w := LinearEquiv.apply_symm_apply _ w
  have hsz : (zetaE σ hσ5).symm (zetaE σ hσ5 w) = w := LinearEquiv.symm_apply_apply _ w
  rw [bE_apply]
  simp only [map_sub, map_smul, hzs, hsz, smul_eq_mul]
  rw [h2, h3]
  have hB : B0 σ u w + B0 σ u (zetaE σ hσ5 w) + B0 σ u ((Z ^ 2) w) + B0 σ u ((Z ^ 3) w) +
      B0 σ u ((zetaE σ hσ5).symm w) = 0 := by
    have := congrArg (B0 σ u) hs
    rw [map_zero] at this
    simp only [map_add] at this
    rw [h1, h4]
    exact this
  linear_combination (-1 : ℚ) * hB

/-- **`45 L₀^{#b} ⊆ L₀`.** -/
theorem dual_L0 (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (u : Esp σ)
    (hu : u ∈ (bE σ hσ5).dualSubmodule (L0 σ hσ5)) : (45 : ℤ) • u ∈ L0 σ hσ5 := by
  have h5 : ∀ y, ∃ n : ℤ, 5 * B0 σ u (wv σ hσ5 y) = n := by
    intro y
    have hw : (wv σ hσ5 y) ∈ L0 σ hσ5 := Submodule.subset_span (Set.mem_range_self y)
    have hmem : (2 : ℚ) • wv σ hσ5 y - zetaE σ hσ5 (wv σ hσ5 y) - (zetaE σ hσ5).symm (wv σ hσ5 y) ∈
        L0 σ hσ5 := by
      have h2 : (2 : ℚ) • wv σ hσ5 y = (2 : ℤ) • wv σ hσ5 y := by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        norm_num
      rw [h2]
      exact sub_mem (sub_mem (Submodule.smul_mem _ _ hw) (zeta_mem_L0 σ hσ5 _ hw))
        (zeta_symm_mem_L0 σ hσ5 _ hw)
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hu _ hmem)
    exact ⟨n, by rw [← bE_two_minus σ hσ5, ← hn]; simp⟩
  choose n hn using h5
  have hframe := frame hG σ hσ5 u
  have h45 : (45 : ℤ) • u = ∑ y, n y • wv σ hσ5 y := by
    have : (45 : ℤ) • u = (5 : ℚ) • ((9 : ℚ) • u) := by
      rw [smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    rw [this, ← hframe, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [smul_smul, hn y, Int.cast_smul_eq_zsmul]
  rw [h45]
  exact Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self y))

end SRG88O5O11.Struct
