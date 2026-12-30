import KovalSRG69.Venkov.Modular

/-!
# Venkov's identity for an even unimodular Gram matrix of rank 24

Let `Mz` be an even unimodular integer Gram matrix of rank 24 with integer inverse `P`, and let the
family `y_r` (`r ∈ R`) list the vectors of norm 2 (`e : R ≃ {x | xᵀMz x = 2}`).  Then for every real
vector `w`,

  `Σ_r (w·y_r)² = (#R/12) wᵀPw`                                      (`gram_venkov`).

By `coeff_one_eq_zero`, the left side `G(w)` depends only on `Q(w) = wᵀPw` (`rootSum_eq_of_dualNorm`).
Both are homogeneous of degree 2 and `Q` is positive definite, so `G = λ Q` (`rootSum_eq_mul`).
Polarization at `e_i`, `e_i + e_j` gives `Σ_r y_{r,i} y_{r,j} = λ P_ij`, and the trace against `Mz`
gives `2 #R = Σ_r y_rᵀ Mz y_r = λ tr(Mz P) = 24 λ`.
-/

open Complex Matrix IntegralLattices.GaussianPoisson IntegralLattices.LatticeThetaAnalytic
open scoped Real

namespace KovalSRG69.Venkov

variable {n : ℕ} {ι : Type*}

/-- `G(w) = Σ_r (w·y_r)²`. -/
noncomputable def rootSum (R : Finset ι) (y : ι → Fin n → ℤ) (w : Fin n → ℝ) : ℝ :=
  ∑ r ∈ R, (∑ i, w i * (y r i : ℝ)) ^ 2

/-- `Q(w) = wᵀPw`. -/
noncomputable def dualNorm (P : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * (P i j : ℝ) * w j

theorem quad_eq_dualNorm (P : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℝ) :
    quad (P.map (Int.cast : ℤ → ℝ)) (wC w) = (dualNorm P w : ℂ) := by
  simp only [quad, wC, dualNorm, Matrix.map_apply]
  push_cast
  rfl

/-- The fiber `halfNorm = 1` is the family `y`, so the coefficient at 1 is a finite sum over `R`. -/
theorem wCoeff_one_eq {Mz : Matrix (Fin n) (Fin n) ℤ} (hM : (Mz.map (Int.cast : ℤ → ℚ)).PosDef)
    (heven : ∀ i, Even (Mz i i)) {R : Finset ι} {y : ι → Fin n → ℤ}
    (e : {r // r ∈ R} ≃ {x : Fin n → ℤ // normZ Mz x = 2}) (he : ∀ r, (e r : Fin n → ℤ) = y r)
    (w₁ w₂ : Fin n → ℝ) :
    wCoeff (halfNorm Mz) (dWeight w₁ w₂) 1 = (rootSum R y w₁ : ℂ) - rootSum R y w₂ := by
  let e' : {r // r ∈ R} ≃ {x : Fin n → ℤ // halfNorm Mz x = 1} :=
    e.trans (Equiv.subtypeEquivRight fun x => (halfNorm_eq_one_iff Mz hM heven x).symm)
  have h1 : ∀ r : {r // r ∈ R}, ((e' r : {x // halfNorm Mz x = 1}) : Fin n → ℤ) = y r := fun r => he r
  rw [wCoeff, ← e'.tsum_eq]
  simp only [h1]
  rw [Finset.tsum_subtype R (fun r => dWeight w₁ w₂ (y r))]
  simp only [dWeight, rootSum, lin_eq, Finset.sum_sub_distrib]
  push_cast
  rfl

theorem rootSum_smul (R : Finset ι) (y : ι → Fin n → ℤ) (t : ℝ) (w : Fin n → ℝ) :
    rootSum R y (t • w) = t ^ 2 * rootSum R y w := by
  simp only [rootSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dualNorm_smul (P : Matrix (Fin n) (Fin n) ℤ) (t : ℝ) (w : Fin n → ℝ) :
    dualNorm P (t • w) = t ^ 2 * dualNorm P w := by
  simp only [dualNorm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem rootSum_zero (R : Finset ι) (y : ι → Fin n → ℤ) : rootSum R y 0 = 0 := by
  simp [rootSum]

theorem dualNorm_zero (P : Matrix (Fin n) (Fin n) ℤ) : dualNorm P 0 = 0 := by
  simp [dualNorm]

/-- `Q` is positive definite: `wᵀPw = (Pw)ᵀ Mz (Pw)`. -/
theorem dualNorm_pos {Mz P : Matrix (Fin n) (Fin n) ℤ} (hM : (Mz.map (Int.cast : ℤ → ℚ)).PosDef)
    (hMP : Mz * P = 1) {w : Fin n → ℝ} (hw : w ≠ 0) : 0 < dualNorm P w := by
  set MR := Mz.map (Int.cast : ℤ → ℝ)
  set PR := P.map (Int.cast : ℤ → ℝ)
  have hmul : (Mz * P).map (Int.cast : ℤ → ℝ) = MR * PR := Matrix.map_mul (f := Int.castRingHom ℝ)
  have hMPR : MR * PR = 1 := by
    rw [← hmul, hMP]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have hv : MR *ᵥ (PR *ᵥ w) = w := by rw [mulVec_mulVec, hMPR, one_mulVec]
  have hv0 : PR *ᵥ w ≠ 0 := fun h => hw (by rw [← hv, h, mulVec_zero])
  obtain ⟨lam, hlam, hq⟩ := exists_pos_le_quadR (posDef_real Mz hM)
  have h1 := hq (PR *ᵥ w)
  have h2 : 0 < ∑ i, (PR *ᵥ w) i ^ 2 := sum_sq_pos hv0
  have h3 : quadR MR (PR *ᵥ w) = dualNorm P w := by
    rw [quadR, ← dotProduct_mulVec_eq, hv, dotProduct_comm, dualNorm, dotProduct_mulVec_eq]
    rfl
  rw [← h3]
  nlinarith

variable {Mz P : Matrix (Fin n) (Fin n) ℤ} (hM : (Mz.map (Int.cast : ℤ → ℚ)).PosDef)
  (heven : ∀ i, Even (Mz i i)) (hdet : Mz.det = 1) (hMP : Mz * P = 1) (hPs : P.IsSymm)
  (hn : n = 2 * 12) {R : Finset ι} {y : ι → Fin n → ℤ}
  (e : {r // r ∈ R} ≃ {x : Fin n → ℤ // normZ Mz x = 2}) (he : ∀ r, (e r : Fin n → ℤ) = y r)

include hM heven hdet hMP hPs hn e he in
/-- **Equal dual norms give equal root sums** (`coeff_one_eq_zero`). -/
theorem rootSum_eq_of_dualNorm {w₁ w₂ : Fin n → ℝ} (hw : dualNorm P w₁ = dualNorm P w₂) :
    rootSum R y w₁ = rootSum R y w₂ := by
  have h := coeff_one_eq_zero hM heven w₁ w₂ P hdet hMP hPs
    (by rw [quad_eq_dualNorm, quad_eq_dualNorm, hw]) hn
  rw [wCoeff_one_eq hM heven e he, sub_eq_zero] at h
  exact_mod_cast h

include hM heven hdet hMP hPs hn e he in
/-- **The root sum is a multiple of the dual norm.** -/
theorem rootSum_eq_mul (w₀ : Fin n → ℝ) (hw₀ : w₀ ≠ 0) (w : Fin n → ℝ) :
    rootSum R y w = rootSum R y w₀ / dualNorm P w₀ * dualNorm P w := by
  have hq₀ := dualNorm_pos hM hMP hw₀
  rcases eq_or_ne w 0 with rfl | hw
  · rw [rootSum_zero, dualNorm_zero, mul_zero]
  have hq := dualNorm_pos hM hMP hw
  set t := Real.sqrt (dualNorm P w₀ / dualNorm P w)
  have ht2 : t ^ 2 = dualNorm P w₀ / dualNorm P w := Real.sq_sqrt (by positivity)
  have hnorm : dualNorm P (t • w) = dualNorm P w₀ := by
    rw [dualNorm_smul, ht2]
    field_simp
  have h := rootSum_eq_of_dualNorm hM heven hdet hMP hPs hn e he hnorm
  rw [rootSum_smul, ht2] at h
  field_simp at h ⊢
  linarith

theorem rootSum_single (R : Finset ι) (y : ι → Fin n → ℤ) (i : Fin n) :
    rootSum R y (Pi.single i 1) = ∑ r ∈ R, (y r i : ℝ) ^ 2 := by
  simp [rootSum, Pi.single_apply]

theorem rootSum_pair (R : Finset ι) (y : ι → Fin n → ℤ) (i j : Fin n) :
    rootSum R y (Pi.single i 1 + Pi.single j 1) = ∑ r ∈ R, ((y r i : ℝ) + y r j) ^ 2 := by
  simp [rootSum, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem dualNorm_single (P : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    dualNorm P (Pi.single i 1) = P i i := by
  simp [dualNorm, Pi.single_apply]

theorem dualNorm_pair (P : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    dualNorm P (Pi.single i 1 + Pi.single j 1) = P i i + P i j + P j i + P j j := by
  simp [dualNorm, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem single_ne_zero (i : Fin n) : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

include hM heven hdet hMP hPs hn e he in
/-- **Polarization**: `Σ_r y_{r,i} y_{r,j} = λ P_ij`. -/
theorem cross_eq (w₀ : Fin n → ℝ) (hw₀ : w₀ ≠ 0) (i j : Fin n) :
    ∑ r ∈ R, (y r i : ℝ) * y r j = rootSum R y w₀ / dualNorm P w₀ * P i j := by
  have hG := rootSum_eq_mul hM heven hdet hMP hPs hn e he w₀ hw₀
  rcases eq_or_ne i j with rfl | hij
  · have h := hG (Pi.single i 1)
    rw [rootSum_single, dualNorm_single] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => by ring
  · have hi := hG (Pi.single i 1)
    have hj := hG (Pi.single j 1)
    have hp := hG (Pi.single i 1 + Pi.single j 1)
    rw [rootSum_single, dualNorm_single] at hi hj
    rw [rootSum_pair R y i j, dualNorm_pair P i j] at hp
    have hs : (P j i : ℝ) = P i j := by exact_mod_cast hPs.apply i j
    have hexp : ∑ r ∈ R, ((y r i : ℝ) + y r j) ^ 2 =
        ∑ r ∈ R, (y r i : ℝ) ^ 2 + 2 * ∑ r ∈ R, (y r i : ℝ) * y r j + ∑ r ∈ R, (y r j : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hexp, hi, hj, hs] at hp
    linarith

include hM heven hdet hMP hPs hn e he in
/-- **Venkov's identity for the Gram matrix**: `Σ_r (w·y_r)² = (#R/12) wᵀPw`. -/
theorem gram_venkov (w : Fin n → ℝ) : rootSum R y w = (R.card : ℝ) / 12 * dualNorm P w := by
  have i0 : Fin n := ⟨0, by omega⟩
  set w₀ : Fin n → ℝ := Pi.single i0 1
  have hw₀ : w₀ ≠ 0 := single_ne_zero i0
  set lam := rootSum R y w₀ / dualNorm P w₀
  -- every root has norm 2
  have hnorm : ∀ r ∈ R, ∑ i, ∑ j, (y r i : ℝ) * (Mz i j : ℝ) * y r j = 2 := by
    intro r hr
    have h := (e ⟨r, hr⟩).2
    rw [he] at h
    have h' : ((normZ Mz (y r) : ℤ) : ℝ) = 2 := by rw [h]; norm_num
    rw [normZ] at h'
    push_cast at h'
    exact h'
  -- the trace of `Mz P`
  have htr : ∑ i, ∑ j, (Mz i j : ℝ) * (P i j : ℝ) = n := by
    have h1 : ∀ i, ∑ j, (Mz i j : ℝ) * (P i j : ℝ) = 1 := by
      intro i
      have h := congrFun (congrFun hMP i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have h' : ((∑ j, Mz i j * P j i : ℤ) : ℝ) = 1 := by rw [h]; norm_num
      push_cast at h'
      rw [← h']
      exact Finset.sum_congr rfl fun j _ => by rw [show (P i j : ℝ) = P j i by exact_mod_cast (hPs.apply i j).symm]
    simp [h1]
  have hcount : 2 * (R.card : ℝ) = lam * n := by
    calc 2 * (R.card : ℝ) = ∑ r ∈ R, ∑ i, ∑ j, (y r i : ℝ) * (Mz i j : ℝ) * y r j := by
          rw [Finset.sum_congr rfl hnorm, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = ∑ i, ∑ j, (Mz i j : ℝ) * ∑ r ∈ R, (y r i : ℝ) * y r j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i, ∑ j, (Mz i j : ℝ) * (lam * P i j) := by
          simp only [cross_eq hM heven hdet hMP hPs hn e he w₀ hw₀, lam]
      _ = lam * n := by
          rw [← htr, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hlam : lam = R.card / 12 := by
    have hn' : (n : ℝ) = 24 := by rw [hn]; norm_num
    rw [hn'] at hcount
    linarith
  rw [rootSum_eq_mul hM heven hdet hMP hPs hn e he w₀ hw₀ w, ← hlam]

end KovalSRG69.Venkov
