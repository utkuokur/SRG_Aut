import KovalSRG69.Leech.Classes
import IntegralLattices.LatticeThetaModular
import IntegralLattices.LatticeThetaExp
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The shells of a rootless even unimodular lattice of rank 24

For an integer Gram matrix `M` of size 24, positive definite, even, of determinant 1 and without vectors of norm 2,
the theta series `θ = Σ_x q^{xᵀMx/2}` is a modular form of weight 12 for `SL₂(ℤ)` (`thetaForm`, by Poisson
summation: `IntegralLattices.LatticeThetaModular`).  Its coefficients 0 and 1 are 1 and 0, and so are those of the
model `(7E₄³ + 5E₆²)/12`; by the Sturm bound the two forms agree (`thetaForm_eq_model`).  From
`E₄ = 1 + 240 Σ σ₃(n) qⁿ` and `E₆ = 1 − 504 Σ σ₅(n) qⁿ` the coefficients 2, 3, 4 of the model are 196560, 16773120
and 398034000 (`shellCounts`).
-/

namespace KovalSRG69.Leech

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ArithmeticFunction.sigma

noncomputable section

/-! ### The model `(7 E₄³ + 5 E₆²)/12` -/

/-- `E₄³`. -/
def E4cube : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.mul (E₄.mul E₄))

/-- `E₆²`. -/
def E6sq : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₆.mul E₆)

/-- `(7 E₄³ + 5 E₆²)/12`. -/
def model : ModularForm 𝒮ℒ 12 := (7 / 12 : ℂ) • E4cube + (5 / 12 : ℂ) • E6sq

theorem E4_coeff {m : ℕ} (hm : m ≠ 0) : (qExpansion 1 E₄).coeff m = 240 * (σ 3 m : ℂ) := by
  have h := E_qExpansion_coeff (show 3 ≤ 4 by omega) (show Even 4 from ⟨2, rfl⟩) m
  have h1 := E_qExpansion_coeff (show 3 ≤ 4 by omega) (show Even 4 from ⟨2, rfl⟩) 1
  have hE : (qExpansion 1 E₄).coeff 1 = 240 := E₄_qExpansion_coeff_one
  simp only [hm, one_ne_zero, ↓reduceIte] at h h1
  have hσ1 : (σ 3 1 : ℂ) = 1 := by simp [ArithmeticFunction.sigma_apply]
  rw [hσ1, mul_one] at h1
  rw [h1] at hE
  rw [h, hE]

theorem E6_coeff {m : ℕ} (hm : m ≠ 0) : (qExpansion 1 E₆).coeff m = -504 * (σ 5 m : ℂ) := by
  have h := E_qExpansion_coeff (show 3 ≤ 6 by omega) (show Even 6 from ⟨3, rfl⟩) m
  have h1 := E_qExpansion_coeff (show 3 ≤ 6 by omega) (show Even 6 from ⟨3, rfl⟩) 1
  have hE : (qExpansion 1 E₆).coeff 1 = -504 := E₆_qExpansion_coeff_one
  simp only [hm, one_ne_zero, ↓reduceIte] at h h1
  have hσ1 : (σ 5 1 : ℂ) = 1 := by simp [ArithmeticFunction.sigma_apply]
  rw [hσ1, mul_one] at h1
  rw [h1] at hE
  rw [h, hE]

theorem E4_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (show 3 ≤ 4 by omega) (show Even 4 from ⟨2, rfl⟩)

theorem E6_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (show 3 ≤ 6 by omega) (show Even 6 from ⟨3, rfl⟩)

theorem sigma3_2 : σ 3 2 = 9 := by decide
theorem sigma3_3 : σ 3 3 = 28 := by decide
theorem sigma3_4 : σ 3 4 = 73 := by decide
theorem sigma5_2 : σ 5 2 = 33 := by decide
theorem sigma5_3 : σ 5 3 = 244 := by decide
theorem sigma5_4 : σ 5 4 = 1057 := by decide

theorem coeff_mul_eq (φ ψ : PowerSeries ℂ) (n : ℕ) :
    (φ * ψ).coeff n = ∑ k ∈ Finset.range (n + 1), φ.coeff k * ψ.coeff (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The coefficients `0, …, 4` of a power series. -/
def first5 (φ : PowerSeries ℂ) (a₀ a₁ a₂ a₃ a₄ : ℂ) : Prop :=
  φ.coeff 0 = a₀ ∧ φ.coeff 1 = a₁ ∧ φ.coeff 2 = a₂ ∧ φ.coeff 3 = a₃ ∧ φ.coeff 4 = a₄

theorem first5_mul {φ ψ : PowerSeries ℂ} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℂ} (hφ : first5 φ a₀ a₁ a₂ a₃ a₄)
    (hψ : first5 ψ b₀ b₁ b₂ b₃ b₄) :
    first5 (φ * ψ) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
      (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hφ
  obtain ⟨g0, g1, g2, g3, g4⟩ := hψ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coeff_mul_eq, Finset.sum_range_succ, h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]

theorem E4_first5 : first5 (qExpansion 1 E₄) 1 240 2160 6720 17520 := by
  refine ⟨E4_coeff_zero, ?_, ?_, ?_, ?_⟩
  · rw [E4_coeff one_ne_zero]; simp [ArithmeticFunction.sigma_apply]
  · rw [E4_coeff (by norm_num), sigma3_2]; norm_num
  · rw [E4_coeff (by norm_num), sigma3_3]; norm_num
  · rw [E4_coeff (by norm_num), sigma3_4]; norm_num

theorem E6_first5 : first5 (qExpansion 1 E₆) 1 (-504) (-16632) (-122976) (-532728) := by
  refine ⟨E6_coeff_zero, ?_, ?_, ?_, ?_⟩
  · rw [E6_coeff one_ne_zero]; simp [ArithmeticFunction.sigma_apply]
  · rw [E6_coeff (by norm_num), sigma5_2]; norm_num
  · rw [E6_coeff (by norm_num), sigma5_3]; norm_num
  · rw [E6_coeff (by norm_num), sigma5_4]; norm_num

theorem model_first5 : first5 (qExpansion 1 model) 1 0 196560 16773120 398034000 := by
  have hE4sq := first5_mul E4_first5 E4_first5
  have hE4cube := first5_mul E4_first5 hE4sq
  have hE6sq := first5_mul E6_first5 E6_first5
  have hexp : qExpansion 1 model = (7 / 12 : ℂ) • (qExpansion 1 E₄ * (qExpansion 1 E₄ * qExpansion 1 E₄)) +
      (5 / 12 : ℂ) • (qExpansion 1 E₆ * qExpansion 1 E₆) := by
    rw [model, FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    change (7 / 12 : ℂ) • qExpansion 1 (E₄.mul (E₄.mul E₄)) + (5 / 12 : ℂ) • qExpansion 1 (E₆.mul E₆) = _
    rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  obtain ⟨c0, c1, c2, c3, c4⟩ := hE4cube
  obtain ⟨d0, d1, d2, d3, d4⟩ := hE6sq
  rw [hexp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, c0, c1, c2, c3, c4, d0, d1, d2, d3, d4] <;>
    norm_num

/-! ### The theta series -/

open IntegralLattices LatticeThetaAnalytic LatticeThetaModular Complex Matrix

variable {M : Matrix (Fin 24) (Fin 24) ℤ} (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
  (hdet : M.det = 1)

omit hM heven in
theorem thetaG_map (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i)) :
    thetaG (M.map (Int.cast : ℤ → ℚ)) = theta M := by
  funext τ
  rw [theta_eq_exp M hM heven, thetaG]
  refine tsum_congr fun x => ?_
  rw [normZ_cast]
  simp

include hM in
theorem M_symm : M.IsSymm := isSymm_of_posDef M hM

include hM hdet in
/-- The adjugate gives the integral inverse: `G⁻¹ = Pᵀ G P`. -/
theorem exists_dual :
    ∃ P : Matrix (Fin 24) (Fin 24) ℤ, IsUnit P.det ∧
      (M.map (Int.cast : ℤ → ℚ))⁻¹ = (P.map (Int.cast : ℤ → ℚ))ᵀ * M.map (Int.cast : ℤ → ℚ) * P.map Int.cast := by
  have hs := M_symm hM
  refine ⟨M.adjugate, ?_, ?_⟩
  · rw [Matrix.det_adjugate, hdet, one_pow]; exact isUnit_one
  · have hadj : M.adjugateᵀ * M * M.adjugate = M.adjugate := by
      rw [Matrix.adjugate_transpose, hs.eq, Matrix.adjugate_mul, hdet, one_smul, one_mul]
    have hinv : (M.map (Int.cast : ℤ → ℚ))⁻¹ = M.adjugate.map Int.cast := by
      have hadjmap := RingHom.map_adjugate (Int.castRingHom ℚ) M
      simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom] at hadjmap
      have : (M.map (Int.cast : ℤ → ℚ)).det = 1 := by
        rw [LatticeGramBasis.det_map_int, hdet]; simp
      rw [Matrix.inv_def, this, Ring.inverse_one, one_smul, hadjmap]
    have h2 := congrArg (fun A : Matrix (Fin 24) (Fin 24) ℤ => A.map (Int.castRingHom ℚ)) hadj
    rw [Matrix.map_mul, Matrix.map_mul] at h2
    rw [hinv, ← Matrix.transpose_map]
    exact h2.symm

include hM heven hdet in
/-- **The theta series as a modular form of weight 12.** -/
def thetaForm : ModularForm 𝒮ℒ 12 :=
  levelOneForm 12 (thetaG (M.map (Int.cast : ℤ → ℚ)))
    (by rw [thetaG_map hM heven]; exact theta_mdiff M hM heven)
    (by rw [thetaG_map hM heven]; exact theta_bounded M hM heven)
    (thetaG_slash_S (M.map (Int.cast : ℤ → ℚ)) (posDef_map_ratCast _ hM)
      (by rw [LatticeGramBasis.det_map_int, hdet]; simp) (exists_dual hM hdet)
      (k := 12) rfl ⟨3, rfl⟩)
    (thetaG_slash_T (M.map (Int.cast : ℤ → ℚ)) (fun i j => ⟨M i j, rfl⟩) ((M_symm hM).map (Int.cast : ℤ → ℚ))
      (fun i => by obtain ⟨r, hr⟩ := heven i; exact ⟨r, by simp [hr]; ring⟩) 12)

theorem thetaForm_coeff (m : ℕ) :
    (qExpansion 1 (thetaForm hM heven hdet)).coeff m = Nat.card {x : Fin 24 → ℤ // halfNorm M x = m} := by
  have : ⇑(thetaForm hM heven hdet) = theta M := thetaG_map hM heven
  rw [this, theta_coeff M hM heven, ThetaRegrouping.repCoeff_eq_card]

theorem qf_eq_normZ (x : Fin 24 → ℤ) : qf M x = normZ M x := by
  simp only [qf, bf, normZ, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

include hM heven in
theorem halfNorm_eq_iff (x : Fin 24 → ℤ) {m : ℕ} : halfNorm M x = m ↔ qf M x = 2 * m := by
  rw [qf_eq_normZ]
  have h2 := two_mul_halfNorm M hM heven x
  constructor
  · intro h; rw [← h2, h]
  · intro h; rw [h] at h2; omega

/-- **The theta series is the model** (Sturm bound: coefficients 0 and 1 agree). -/
theorem thetaForm_eq_model (hroot : ∀ x, qf M x ≠ 2) : thetaForm hM heven hdet = model := by
  rw [← sub_eq_zero]
  apply sturm_bound_levelOne_nat (k := 12)
  have hc : ∀ i : ℕ, i < 2 → (qExpansion 1 (thetaForm hM heven hdet - model)).coeff i = 0 := by
    intro i hi
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, thetaForm_coeff]
    obtain ⟨m0, m1, -, -, -⟩ := model_first5
    interval_cases i
    · rw [m0]
      have : Nat.card {x : Fin 24 → ℤ // halfNorm M x = 0} = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        refine ⟨⟨0, (halfNorm_eq_zero_iff M hM heven 0).2 rfl⟩, fun y => Subtype.ext ?_⟩
        exact (halfNorm_eq_zero_iff M hM heven y.1).1 y.2
      rw [this]; simp
    · rw [m1]
      have : Nat.card {x : Fin 24 → ℤ // halfNorm M x = 1} = 0 := by
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun y => hroot y.1 (by simpa using (halfNorm_eq_iff hM heven y.1).1 y.2)⟩
      rw [this]; simp
  have := PowerSeries.le_order _ (2 : ℕ∞) (fun i hi => hc i (by exact_mod_cast hi))
  exact lt_of_lt_of_le (by norm_num) this

end

/-- **The shells of norm 4, 6 and 8 of a rootless even unimodular lattice of rank 24** have 196,560, 16,773,120
and 398,034,000 vectors (the theta series is `(7E₄³ + 5E₆²)/12 = E₄³ − 720 Δ`).  Stated for the Gram matrix `M` of
a basis. -/
def ShellCounts : Prop :=
  ∀ M : Matrix (Fin 24) (Fin 24) ℤ, (M.map (Int.cast : ℤ → ℚ)).PosDef → (∀ i, Even (M i i)) → M.det = 1 →
    (∀ x, qf M x ≠ 2) → Nat.card {x // qf M x = 4} = 196560 ∧ Nat.card {x // qf M x = 6} = 16773120 ∧
      Nat.card {x // qf M x = 8} = 398034000

open IntegralLattices.LatticeThetaAnalytic in
theorem shellCounts : ShellCounts := by
  intro M hM heven hdet hroot
  have hθ := thetaForm_eq_model hM heven hdet hroot
  obtain ⟨-, -, m2, m3, m4⟩ := model_first5
  have hcount : ∀ m : ℕ, Nat.card {x // qf M x = 2 * m} = Nat.card {x // halfNorm M x = m} :=
    fun m => Nat.card_congr (Equiv.subtypeEquivRight fun x => (halfNorm_eq_iff hM heven x).symm)
  have key : ∀ m : ℕ, (Nat.card {x // halfNorm M x = m} : ℂ) = (qExpansion 1 model).coeff m := fun m => by
    rw [← thetaForm_coeff hM heven hdet m, hθ]
  refine ⟨?_, ?_, ?_⟩
  · have := key 2; rw [m2] at this
    rw [show (4 : ℤ) = 2 * (2 : ℕ) by norm_num, hcount 2]; exact_mod_cast this
  · have := key 3; rw [m3] at this
    rw [show (6 : ℤ) = 2 * (3 : ℕ) by norm_num, hcount 3]; exact_mod_cast this
  · have := key 4; rw [m4] at this
    rw [show (8 : ℤ) = 2 * (4 : ℕ) by norm_num, hcount 4]; exact_mod_cast this

end KovalSRG69.Leech
