import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Modular forms of weight 8 and level one

The space of modular forms of weight 8 for the full modular group has dimension one
(`weight_eight_rank_one`); it is spanned by `model = E₄²`, whose `q`-expansion begins `1 + 480 q`
(`model_coeff_zero`, `model_coeff_one`).  So a modular form of weight 8 with constant term 1 has
first coefficient 480 (`normalized_weight_eight_first_coeff`); `root_count_of_modular_theta` is this
statement for a form whose first coefficient counts a finite type.
-/

namespace IntegralLattices.Rank16ModularForm

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

noncomputable def model : ModularForm 𝒮ℒ 8 := E₄.mul E₄

theorem model_expansion : qExpansion 1 model = qExpansion 1 E₄ * qExpansion 1 E₄ :=
  ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL E₄ E₄

theorem model_coeff_zero : (qExpansion 1 model).coeff 0 = 1 := by
  rw [model_expansion]
  have h0 := E_qExpansion_coeff_zero (show 3 ≤ 4 by omega) (show Even 4 from ⟨2, rfl⟩)
  norm_num [PowerSeries.coeff_mul, h0]

theorem model_coeff_one : (qExpansion 1 model).coeff 1 = 480 := by
  rw [model_expansion]
  have h0 := E_qExpansion_coeff_zero (show 3 ≤ 4 by omega) (show Even 4 from ⟨2, rfl⟩)
  have h1 := ModularForm.E₄_qExpansion_coeff_one
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, h0, h1]

theorem weight_eight_rank_one : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
  have h := ModularForm.rank_eq_one_add_rank_cuspForm
    (show 3 ≤ 8 by omega) (show Even 8 from ⟨4, rfl⟩)
  rw [CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)] at h
  simpa using h

/-- Normalization fixes the scalar in the one-dimensional space. -/
theorem normalized_weight_eight_unique (f : ModularForm 𝒮ℒ 8)
    (h0 : (qExpansion 1 f).coeff 0 = 1) : f = model := by
  have hm : model ≠ 0 := by
    intro h
    have hz := model_coeff_zero
    rw [h] at hz
    simp [qExpansion_zero] at hz
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • model = f :=
    (finrank_eq_one_iff_of_ne_zero' model hm).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp weight_eight_rank_one) f
  have hcoef := congrArg (fun g : ModularForm 𝒮ℒ 8 => (qExpansion 1 g).coeff 0) hc
  rw [FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, model_coeff_zero, h0, smul_eq_mul, mul_one] at hcoef
  simpa [hcoef] using hc.symm

theorem normalized_weight_eight_first_coeff (f : ModularForm 𝒮ℒ 8)
    (h0 : (qExpansion 1 f).coeff 0 = 1) : (qExpansion 1 f).coeff 1 = 480 := by
  rw [normalized_weight_eight_unique f h0]
  exact model_coeff_one

/-- The number of roots from a modular form `theta` of weight eight with these two
coefficients.  `Rank16RootCount` supplies it: the theta series of the lattice. -/
theorem root_count_of_modular_theta {Roots : Type*} [Fintype Roots]
    (theta : ModularForm 𝒮ℒ 8)
    (h0 : (qExpansion 1 theta).coeff 0 = 1)
    (hroots : (qExpansion 1 theta).coeff 1 = (Fintype.card Roots : ℂ)) :
    Fintype.card Roots = 480 := by
  have h : (Fintype.card Roots : ℂ) = 480 :=
    hroots.symm.trans (normalized_weight_eight_first_coeff theta h0)
  exact_mod_cast h

end IntegralLattices.Rank16ModularForm
