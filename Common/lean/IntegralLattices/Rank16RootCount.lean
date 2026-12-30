import IntegralLattices.EvenUnimodularRoots
import IntegralLattices.LatticeThetaExp
import IntegralLattices.LatticeThetaModular
import IntegralLattices.Rank16ModularForm

/-! The rank-sixteen root count. The theta series of a positive even unimodular
lattice of rank sixteen is a level-one modular form of weight eight with
constant term one, so the lattice has exactly `480` roots (`root_count`). -/

namespace IntegralLattices.Rank16RootCount

open LinearMap (BilinForm)
open Complex UpperHalfPlane MatrixGroups ModularForm EvenUnimodular LatticeGramBasis
  LatticeThetaAnalytic LatticeThetaModular IntegralLatticeRoots
open scoped Real

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {n : ℕ}

/-- The analytic theta series and the Gram-matrix theta series agree. -/
theorem latticeTheta_eq_thetaG (h : PositiveEvenUnimodular B L n) :
    latticeTheta h = thetaG (gram h) := by
  funext τ
  rw [latticeTheta_eq_exp h τ]
  rfl

/-- The theta series of a rank-sixteen lattice as a level-one modular form of weight eight. -/
noncomputable def thetaForm (h : PositiveEvenUnimodular B L 16) : ModularForm 𝒮ℒ 8 :=
  latticeThetaFormOfPosDef h
    (by rw [← latticeTheta_eq_thetaG h]; exact latticeTheta_mdiff h)
    (by rw [← latticeTheta_eq_thetaG h]; exact latticeTheta_bounded h)

theorem coe_thetaForm (h : PositiveEvenUnimodular B L 16) : ⇑(thetaForm h) = latticeTheta h := by
  rw [latticeTheta_eq_thetaG h]
  rfl

theorem thetaForm_coeff_zero (h : PositiveEvenUnimodular B L 16) :
    (qExpansion 1 (thetaForm h)).coeff 0 = 1 := by
  rw [coe_thetaForm]
  exact latticeTheta_coeff_zero h

theorem thetaForm_coeff_one (h : PositiveEvenUnimodular B L 16) :
    (qExpansion 1 (thetaForm h)).coeff 1 = Nat.card (Root B L) := by
  rw [coe_thetaForm]
  exact latticeTheta_coeff_one h

/-- Every positive even unimodular lattice of rank sixteen has exactly `480` roots. -/
theorem root_count (h : PositiveEvenUnimodular B L 16) : Nat.card (Root B L) = 480 := by
  have := h.finite_roots
  let : Fintype (Root B L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine Rank16ModularForm.root_count_of_modular_theta (thetaForm h) (thetaForm_coeff_zero h) ?_
  rw [thetaForm_coeff_one h, Nat.card_eq_fintype_card]

end IntegralLattices.Rank16RootCount

