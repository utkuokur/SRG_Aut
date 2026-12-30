import SRG88O5O11.WeightedTheta
import Mathlib.Algebra.Order.Floor.Semifield
import SpherePacking.ModularForms.DimensionFormulas
import SpherePacking.ModularForms.QExpansionLemmas.QExpansionAlgebra

/-!
# Venkov: the shells of an even unimodular lattice of rank 24 are spherical 2-designs

For a harmonic weight `(w·x)²` (`w` isotropic for `M⁻¹`) the theta series `Σ_x (w·x)² q^{Q(x)}` is a level-one
modular form of weight 14 (`WeightedTheta.thetaHForm`) with constant term 0, hence 0 (`dim M₁₄ = 1`, spanned by
`E₁₄` with constant term 1; vendored dimension formulas).  So every shell sum `Σ_{Q(x) = m} (w·x)²` vanishes
(`venkov_two`).
-/

namespace SRG88O5O11.VenkovDesign

open UpperHalfPlane ModularForm CongruenceSubgroup
open IntegralLattices.LatticeThetaAnalytic IntegralLattices.GaussianPoisson SRG88O5O11.HarmonicTheta
  SRG88O5O11.WeightedTheta
open scoped MatrixGroups

/-- Transport of a modular form along an equality of groups. -/
noncomputable def transferForm {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ = Γ')
    (F : ModularForm Γ k) : ModularForm Γ' k := h ▸ F

theorem coe_transferForm {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ = Γ')
    (F : ModularForm Γ k) : ⇑(transferForm h F) = ⇑F := by
  subst h; rfl

/-- **A level-one modular form of weight 14 with vanishing constant term is zero.** -/
theorem eq_zero_weight_fourteen (f : ModularForm Γ(1) ((14 : ℕ) : ℤ))
    (h0 : (qExpansion 1 f).coeff 0 = 0) : f = 0 := by
  have hr := ModularForm.dimension_level_one_SP 14 (by norm_num) (by decide)
  have h1 : Module.rank ℂ (ModularForm Γ(1) ((14 : ℕ) : ℤ)) = 1 := by
    rw [hr]
    norm_num
  have hE := Ek_ne_zero 14 (by norm_num) (by decide)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hE).1
    ((Module.rank_eq_one_iff_finrank_eq_one).1 h1) f
  have hq := congrArg (fun F : ModularForm Γ(1) ((14 : ℕ) : ℤ) => (qExpansion ((1 : ℕ) : ℝ) F).coeff 0)
    hc
  simp only [FunLike.coe_smul] at hq
  rw [← qExpansion_smul2, PowerSeries.coeff_smul, Nat.cast_one, Ek_q_exp_zero 14 (by norm_num) (by decide),
    h0, smul_eq_mul, mul_one] at hq
  rw [← hc, hq, zero_smul]

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)

theorem coefW_zero (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (w : Fin n → ℂ) {d : ℕ} (hd : d ≠ 0) : coefW (halfNorm M) (harmW w d) 0 = 0 := by
  unfold coefW
  have h : ∀ c : {x : Fin n → ℤ // halfNorm M x = 0}, harmW w d c = 0 := by
    rintro ⟨x, hx⟩
    have hx0 := (halfNorm_eq_zero_iff M hM heven x).1 hx
    subst hx0
    simp [harmW, dotC, hd]
  simp [h]

/-- **Venkov (degree 2, rank 24).** -/
theorem venkov_two (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (hn : n = 2 * 12) (w : Fin n → ℂ)
    (hw : quad (M.map (Int.cast : ℤ → ℝ))⁻¹ w = 0) (m : ℕ) :
    coefW (halfNorm M) (harmW w 2) m = 0 := by
  set F := transferForm Gamma_one_coe_eq_SL.symm (thetaHForm M hM heven hdet w hw 2 hn (by norm_num))
  have hF : ⇑F = thetaH M w 2 := by
    rw [coe_transferForm, coe_thetaHForm]
  have h0 : (qExpansion 1 F).coeff 0 = 0 := by
    rw [hF, thetaH_coeff M hM heven w 2 0]
    exact coefW_zero M hM heven w (by norm_num)
  have hz := eq_zero_weight_fourteen F h0
  rw [← thetaH_coeff M hM heven w 2 m, ← hF, hz, FunLike.coe_zero, qExpansion_zero]
  simp
