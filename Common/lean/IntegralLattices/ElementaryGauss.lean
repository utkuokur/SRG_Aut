import IntegralLattices.CyclicGauss
import IntegralLattices.ElementaryModels

/-!
# Gauss sums of the model forms on groups killed by 2

`binary_gauss`, `plane_gauss`, `double_gauss`, `triple_gauss`, `linePlane_gauss`: the Gauss sums of
the model forms of `ElementaryModels`, for instance `gauss planeNorm = −2`.  `gauss_of_realizes`: a
form with the model `q` has the Gauss sum of `q`.
-/

namespace IntegralLattices.ElementaryGauss

open DiscriminantNorm ElementaryForms ElementaryModels GaussCharacter
open scoped BigOperators

/-- The independently developed branches use definitionally identical binary norms. -/
theorem binary_gauss (c : Fin 2) : gauss (binaryNorm c) = 1 + Complex.I^(2*c.val+1) :=
  CyclicGauss.binary_gauss c

theorem plane_gauss : gauss planeNorm = -2 := by
  unfold gauss
  change (∑ x : Fin 2 × Fin 2, phase (planeNorm x)) = -2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change phase (planeNorm (0, 0)) + phase (planeNorm (0, 1)) +
    (phase (planeNorm (1, 0)) + phase (planeNorm (1, 1))) = -2
  rw [planeNorm_zero, planeNorm_right, planeNorm_left, planeNorm_diag,
    phase.map_zero_eq_one, phase_half]
  norm_num

theorem double_gauss (c : Fin 2) :
    gauss (doubleNorm c) = (1 + Complex.I^(2*c.val+1))^2 := by
  change gauss (fun x : ZMod 2 × ZMod 2 => binaryNorm c x.1 + binaryNorm c x.2) = _
  rw [gauss_prod, binary_gauss]
  ring

theorem triple_gauss (c : Fin 2) :
    gauss (tripleNorm c) = (1 + Complex.I^(2*c.val+1))^3 := by
  change gauss (fun x : ZMod 2 × (ZMod 2 × ZMod 2) =>
    binaryNorm c x.1 + doubleNorm c x.2) = _
  rw [gauss_prod, binary_gauss, double_gauss]
  ring

theorem linePlane_gauss (c : Fin 2) :
    gauss (linePlaneNorm c) = -2 * (1 + Complex.I^(2*c.val+1)) := by
  change gauss (fun x : ZMod 2 × (ZMod 2 × ZMod 2) =>
    binaryNorm c x.1 + planeNorm x.2) = _
  rw [gauss_prod, binary_gauss, plane_gauss]
  ring

theorem gauss_of_realizes {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (Q : QuadraticMap ℤ A ModZ) (q : B → ModZ)
    (h : Realizes Q q) : gauss Q = gauss q := by
  obtain ⟨e, he⟩ := h
  exact gauss_equiv q Q e.toEquiv he

end IntegralLattices.ElementaryGauss
