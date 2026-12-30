import SRG88O5O11.CensusLattice

/-!
# The structure theorem, part 1: the space `E` of the moving orbits

Let `σ` be an automorphism of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)`.
The vertices are the columns of `S` with `S² = T = 3 − A + J` (`CensusRealization`).  The census
lattice lives in the vectors `S c`, `c` constant on orbits (`Census.Space`).  Here:

* `antiQ σ`: the rational functions with zero averages over the orbits (the kernel of `avg σ`);
* `Esp σ`: the vectors `S c`, `c ∈ antiQ σ` — the part of the range of `T` without `σ`-fixed vectors
  (dimension 24);
* `B0`: the dot product on `Esp σ`; `zetaE`: the action of `σ` (`x ↦ P_σ x`);
* `wv y = S (e_y − avg e_y)`: the vertex vectors minus their orbit averages.

`frame`: **`Σ_y B₀(u, w_y) w_y = 9 u`** for every `u ∈ E` (from `T² = 9T + 40J`).
-/

namespace SRG88O5O11.Struct

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.Census

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-! ### Averaging -/

omit [DecidableRel G.Adj] in
theorem avg_mul_pm (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : avg σ * pm ℚ σ = avg σ := by
  have hc : pm ℚ σ * avg σ = avg σ * pm ℚ σ := by
    rw [avg, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← pow_succ', ← pow_succ]
  rw [← hc, pm_mul_avg σ hσ5]

omit [DecidableRel G.Adj] in
theorem avg_mul_avg (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : avg σ * avg σ = avg σ := by
  have hpow : ∀ j : ℕ, avg σ * pm ℚ σ ^ j = avg σ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, avg_mul_pm σ hσ5]
  conv_lhs => rw [avg]
  rw [Matrix.mul_smul, Finset.mul_sum]
  simp only [hpow]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

/-- The rational functions with zero averages over the orbits. -/
def antiQ (σ : G ≃g G) : Submodule ℚ (Fin 88 → ℚ) := LinearMap.ker (avg σ).mulVecLin

omit [DecidableRel G.Adj] in
theorem mem_antiQ (σ : G ≃g G) (c : Fin 88 → ℚ) : c ∈ antiQ σ ↔ (avg σ).mulVec c = 0 := Iff.rfl

omit [DecidableRel G.Adj] in
theorem sub_avg_mem (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Fin 88 → ℚ) :
    v - (avg σ).mulVec v ∈ antiQ σ := by
  rw [mem_antiQ, Matrix.mulVec_sub, Matrix.mulVec_mulVec, avg_mul_avg σ hσ5, sub_self]

omit [DecidableRel G.Adj] in
theorem pm_mem_antiQ (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (c : Fin 88 → ℚ) (hc : c ∈ antiQ σ) :
    (pm ℚ σ).mulVec c ∈ antiQ σ := by
  rw [mem_antiQ, Matrix.mulVec_mulVec, avg_mul_pm σ hσ5]
  exact hc

/-! ### The space `E` -/

/-- **The space `E`**: the vectors `S c` with `c` of zero orbit averages. -/
abbrev Esp (σ : G ≃g G) : Submodule ℚ (Fin 88 → ℚ) := (antiQ σ).map (censusRoot G).mulVecLin

/-- The dot product on `E`. -/
def B0 (σ : G ≃g G) : BilinForm ℚ (Esp σ) :=
  IntegralLattices.SubspaceDotForm.form (Esp σ)

set_option maxRecDepth 2048 in
theorem B0_apply (σ : G ≃g G) (x y : Esp σ) : B0 σ x y = x.val ⬝ᵥ y.val := rfl

theorem B0_symm (σ : G ≃g G) : (B0 σ).IsSymm := IntegralLattices.SubspaceDotForm.form_symm _

theorem B0_pos (σ : G ≃g G) (x : Esp σ) (hx : x ≠ 0) : 0 < B0 σ x x :=
  IntegralLattices.SubspaceDotForm.form_pos _ x hx

theorem pm_censusRoot (σ : G ≃g G) : pm ℚ σ * censusRoot G = censusRoot G * pm ℚ σ :=
  pm_commute ℚ σ _ (censusRoot_map σ)

theorem pm_mem_Esp (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Fin 88 → ℚ) (hx : x ∈ Esp σ) :
    (pm ℚ σ).mulVec x ∈ Esp σ := by
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
  refine Submodule.mem_map.mpr ⟨(pm ℚ σ).mulVec c, pm_mem_antiQ σ hσ5 c hc, ?_⟩
  change (censusRoot G).mulVec ((pm ℚ σ).mulVec c) = (pm ℚ σ).mulVec ((censusRoot G).mulVec c)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pm_censusRoot]

set_option maxRecDepth 4096 in
/-- `σ` on `E`, as a linear map. -/
def zetaL (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : Esp σ →ₗ[ℚ] Esp σ :=
  ((pm ℚ σ).mulVecLin).restrict (fun x hx => pm_mem_Esp σ hσ5 x hx)

set_option maxRecDepth 4096 in
theorem zetaL_apply (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    (zetaL σ hσ5 x).val = (pm ℚ σ).mulVec x.val := rfl

theorem zetaL_pow_val (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (k : ℕ) (x : Esp σ) :
    ((zetaL σ hσ5 ^ k) x).val = (pm ℚ σ ^ k).mulVec x.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, zetaL_apply, ih, Matrix.mulVec_mulVec, ← pow_succ']

theorem zetaL_pow_five (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : zetaL σ hσ5 ^ 5 = 1 := by
  ext x
  rw [zetaL_pow_val, pm_pow, hσ5, pm_one, Matrix.one_mulVec]
  rfl

set_option maxRecDepth 4096 in
/-- **`ζ`: the action of `σ` on `E`**, a linear equivalence. -/
def zetaE (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : Esp σ ≃ₗ[ℚ] Esp σ :=
  LinearEquiv.ofLinearMap (zetaL σ hσ5) (zetaL σ hσ5 ^ 4)
    (by rw [← Module.End.mul_eq_comp, ← pow_succ', zetaL_pow_five]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← pow_succ, zetaL_pow_five]; rfl)

set_option maxRecDepth 4096 in
theorem zetaE_val (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    (zetaE σ hσ5 x).val = (pm ℚ σ).mulVec x.val := rfl

omit [DecidableRel G.Adj] in
theorem dotProduct_pm (σ : G ≃g G) (v w : Fin 88 → ℚ) :
    (pm ℚ σ).mulVec v ⬝ᵥ (pm ℚ σ).mulVec w = v ⬝ᵥ w := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp σ.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  change (pm ℚ σ).mulVec v (σ x) * (pm ℚ σ).mulVec w (σ x) = v x * w x
  rw [pm_mulVec, pm_mulVec]

/-- `ζ` is an isometry of the dot product. -/
theorem B0_zeta (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    B0 σ (zetaE σ hσ5 x) (zetaE σ hσ5 y) = B0 σ x y := by
  rw [B0_apply, B0_apply, zetaE_val, zetaE_val, dotProduct_pm]

/-! ### The vertex vectors and the frame identity -/

omit [DecidableRel G.Adj] in
theorem sum_pm_mulVec (σ : G ≃g G) (v : Fin 88 → ℚ) : ∑ x, (pm ℚ σ).mulVec v x = ∑ x, v x := by
  rw [← Equiv.sum_comp σ.toEquiv]
  exact Finset.sum_congr rfl fun x _ => pm_mulVec σ v x

omit [DecidableRel G.Adj] in
theorem sum_pm_pow_mulVec (σ : G ≃g G) (j : ℕ) (v : Fin 88 → ℚ) :
    ∑ x, (pm ℚ σ ^ j).mulVec v x = ∑ x, v x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, sum_pm_mulVec, ih]

omit [DecidableRel G.Adj] in
theorem sum_avg_mulVec (σ : G ≃g G) (v : Fin 88 → ℚ) : ∑ x, (avg σ).mulVec v x = ∑ x, v x := by
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [sum_pm_pow_mulVec]
  rw [Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  push_cast
  ring

omit [DecidableRel G.Adj] in
theorem sum_eq_zero_of_mem_antiQ (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ antiQ σ) : ∑ x, c x = 0 := by
  rw [← sum_avg_mulVec, (mem_antiQ σ c).mp hc]
  simp

/-- `S (T c) = 9 S c` when `Σ c = 0`. -/
theorem censusRoot_formVec (hG : IsSRG88 G) (c : Fin 88 → ℚ) (hc : ∑ x, c x = 0) :
    (censusRoot G).mulVec (formVec G c) = (9 : ℚ) • (censusRoot G).mulVec c := by
  funext z
  rw [Pi.smul_apply, censusRoot_mulVec_apply, censusRoot_mulVec_apply, formVec_formVec hG,
    sum_formVec hG, hc, smul_eq_mul]
  ring

theorem formVec_comm_pm (σ : G ≃g G) (c : Fin 88 → ℚ) :
    formVec G ((pm ℚ σ).mulVec c) = (pm ℚ σ).mulVec (formVec G c) := by
  have h : pm ℚ σ * (censusForm G).map (Int.cast : ℤ → ℚ) =
      (censusForm G).map (Int.cast : ℤ → ℚ) * pm ℚ σ :=
    pm_commute ℚ σ _ (fun x y => by simp only [Matrix.map_apply, censusForm_map])
  have hf : ∀ v, formVec G v = ((censusForm G).map (Int.cast : ℤ → ℚ)).mulVec v := fun v => by
    funext z
    simp only [formVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

theorem formVec_comm_avg (σ : G ≃g G) (c : Fin 88 → ℚ) :
    formVec G ((avg σ).mulVec c) = (avg σ).mulVec (formVec G c) := by
  have hpow : ∀ j : ℕ, formVec G ((pm ℚ σ ^ j).mulVec c) = (pm ℚ σ ^ j).mulVec (formVec G c) := by
    intro j
    induction j generalizing c with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, formVec_comm_pm, ih, Matrix.mulVec_mulVec]
  have hlin : ∀ (a : ℚ) (v w : Fin 88 → ℚ), formVec G (a • v + w) = a • formVec G v + formVec G w := by
    intro a v w
    funext z
    simp only [formVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Fin 88 → ℚ),
      formVec G (∑ j ∈ s, f j) = ∑ j ∈ s, formVec G (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      funext z
      simp [formVec_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have := hlin 1 (f a) (∑ j ∈ s, f j)
      simpa using this
  have h0 : formVec G 0 = 0 := by
    funext z
    simp [formVec_apply]
  have hsm : ∀ (a : ℚ) (v : Fin 88 → ℚ), formVec G (a • v) = a • formVec G v := by
    intro a v
    have := hlin a v 0
    rw [add_zero, h0, add_zero] at this
    exact this
  rw [avg, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec, hsm, hsum]
  simp only [hpow]

theorem formVec_mem_antiQ (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ antiQ σ) :
    formVec G c ∈ antiQ σ := by
  rw [mem_antiQ, ← formVec_comm_avg, (mem_antiQ σ c).mp hc]
  funext z
  simp [formVec_apply]

omit [DecidableRel G.Adj] in
/-- Functions with zero orbit averages are orthogonal to the functions constant on orbits. -/
theorem dot_anti_inv (σ : G ≃g G) (a i : Fin 88 → ℚ) (ha : a ∈ antiQ σ) (hi : i ∈ invQ σ) :
    a ⬝ᵥ i = 0 := by
  have hj : ∀ j : ℕ, (pm ℚ σ ^ j).mulVec a ⬝ᵥ i = a ⬝ᵥ i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      conv_lhs => rw [← pm_mulVec_of_inv σ i hi]
      rw [dotProduct_pm, ih]
  have hsum : ∑ j ∈ range 5, (pm ℚ σ ^ j).mulVec a ⬝ᵥ i = (5 : ℚ) • ((avg σ).mulVec a ⬝ᵥ i) := by
    rw [← _root_.sum_dotProduct, avg, Matrix.smul_mulVec, smul_dotProduct, smul_smul,
      Matrix.sum_mulVec]
    norm_num
  rw [(mem_antiQ σ a).mp ha, zero_dotProduct, smul_zero] at hsum
  simp only [hj, Finset.sum_const, Finset.card_range] at hsum
  have h5 : (5 : ℚ) * (a ⬝ᵥ i) = 0 := by simpa [nsmul_eq_mul] using hsum
  linarith

/-- The vertex vector minus its orbit average, as an element of `E`. -/
def wv (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y : Fin 88) : Esp σ :=
  ⟨(censusRoot G).mulVec (Pi.single y 1 - (avg σ).mulVec (Pi.single y 1)),
    Submodule.mem_map.mpr ⟨_, sub_avg_mem σ hσ5 _, rfl⟩⟩

theorem wv_val (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y : Fin 88) :
    (wv σ hσ5 y).val = (censusRoot G).mulVec (Pi.single y 1 - (avg σ).mulVec (Pi.single y 1)) := rfl

/-- The pairing of `S c ∈ E` with a vertex vector is the `y`-th entry of `T c`. -/
theorem B0_wv (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (c : Fin 88 → ℚ)
    (hc : c ∈ antiQ σ) (y : Fin 88) (u : Esp σ) (hu : u.val = (censusRoot G).mulVec c) :
    B0 σ u (wv σ hσ5 y) = formVec G c y := by
  rw [B0_apply, hu, wv_val, censusRoot_dot' hG]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h0 : ∑ x, formVec G c x * (avg σ).mulVec (Pi.single y 1) x = 0 :=
    dot_anti_inv σ _ _ (formVec_mem_antiQ σ c hc) (avg_mulVec_mem σ hσ5 _)
  rw [h0, sub_zero]
  simp [Pi.single_apply]

/-- **The frame identity**: `Σ_y B₀(u, w_y) w_y = 9 u` on `E`. -/
theorem frame (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (u : Esp σ) :
    ∑ y, B0 σ u (wv σ hσ5 y) • wv σ hσ5 y = (9 : ℚ) • u := by
  obtain ⟨c, hc, hcu⟩ := Submodule.mem_map.mp u.2
  have hu : u.val = (censusRoot G).mulVec c := hcu.symm
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_smul]
  simp only [Submodule.coe_smul, B0_wv hG σ hσ5 c hc _ u hu, wv_val]
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [hu, ← censusRoot_formVec hG c (sum_eq_zero_of_mem_antiQ σ c hc)]
  congr 1
  have hdec : ∑ y, formVec G c y • Pi.single y (1 : ℚ) = formVec G c := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  have havg : ∑ y, formVec G c y • (avg σ).mulVec (Pi.single y (1 : ℚ)) = 0 := by
    simp only [← Matrix.mulVec_smul]
    rw [← Matrix.mulVec_sum, hdec]
    exact (mem_antiQ σ _).mp (formVec_mem_antiQ σ c hc)
  simp only [smul_sub, Finset.sum_sub_distrib, hdec, havg, sub_zero]

end SRG88O5O11.Struct
