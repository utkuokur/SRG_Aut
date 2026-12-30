import IntegralLattices.GaussCharacter

/-!
# Gauss sums and isotropic subgroups

For a finite quadratic module `Q : A → ℚ/ℤ` and a subgroup `H`, `perp Q H` is the orthogonal
complement of `H` for the polar pairing.

* `character_sum`: the sum of `phase (b(x, h))` over `h ∈ H` is `|H|` for `x ∈ perp Q H` and `0`
  otherwise.
* `gauss_eq_perp_sum`: if `H` is isotropic, the Gauss sum of `Q` is the sum of `phase (Q x)` over
  `perp Q H` (`isotropic_average` is the step behind it).
* `perp_card_mul`: `|perp Q H| · |H| = |A|` when the pairing is nondegenerate.
-/

namespace IntegralLattices.QuadraticGaussOrthogonality

open DiscriminantNorm GaussCharacter
open scoped BigOperators Classical

theorem phase_eq_one_iff (z : ModZ) : phase z = 1 ↔ z = 0 := by
  obtain ⟨r, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective z
  change phase (integerClass r) = 1 ↔ integerClass r = 0
  constructor
  · intro h
    rw [phase_integerClass] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    apply (integerClass_zero_iff r).mpr
    refine ⟨n, ?_⟩
    have hc : 2*(Real.pi : ℂ)*Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have he : (r : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hc
      linear_combination hn
    exact_mod_cast he
  · intro h
    rw [h, phase.map_zero_eq_one]

variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (H : Submodule ℤ A)

/-- Orthogonality for a bilinear map with values in Q/Z, not in the scalar ring. -/
def perp : Submodule ℤ A where
  carrier := {x | ∀ h : H, Q.polarBilin x h.val = 0}
  zero_mem' := by intro h; simp
  add_mem' := by intro x y hx hy h; simp [map_add, hx h, hy h]
  smul_mem' := by
    intro c x hx h
    rw [map_smul]
    change c • (Q.polarBilin x h.val) = 0
    rw [hx h, zsmul_zero]

noncomputable def pairingCharacter (x : A) : AddChar H ℂ :=
  phase.compAddMonoidHom ((Q.polarBilin x).comp H.subtype).toAddMonoidHom

theorem pairingCharacter_zero_iff (x : A) : pairingCharacter Q H x = 0 ↔ x ∈ perp Q H := by
  rw [AddChar.eq_zero_iff]
  change (∀ h : H, phase (Q.polarBilin x h.val) = 1) ↔ ∀ h : H, Q.polarBilin x h.val = 0
  simp only [phase_eq_one_iff]

theorem character_sum [Fintype H] (x : A) :
    (∑ h : H, phase (Q.polarBilin x h.val)) =
      if x ∈ perp Q H then (Fintype.card H : ℂ) else 0 := by
  classical
  change (∑ h : H, pairingCharacter Q H x h) = _
  simp only [AddChar.sum_eq_ite, pairingCharacter_zero_iff]

theorem quadratic_add (x y : A) : Q (x+y) = Q x + Q y + Q.polarBilin x y := by
  rw [QuadraticMap.polarBilin_apply_apply]
  change Q (x+y) = Q x + Q y + (Q (x+y)-Q x-Q y)
  abel

theorem isotropic_le_perp (hi : ∀ h : H, Q h.val = 0) : H ≤ perp Q H := by
  intro x hx y
  rw [QuadraticMap.polarBilin_apply_apply]
  change Q (x+y.val)-Q x-Q y.val = 0
  rw [hi ⟨x+y.val, H.add_mem hx y.property⟩, hi ⟨x, hx⟩, hi y]
  simp

theorem translated_sum [Fintype A] (h : A) :
    (∑ x : A, phase (Q (x+h))) = gauss Q :=
  Equiv.sum_comp (Equiv.addRight h) (fun x => phase (Q x))

theorem isotropic_average [Fintype H] (hi : ∀ h : H, Q h.val = 0) (x : A) :
    (∑ h : H, phase (Q (x+h.val))) =
      if x ∈ perp Q H then (Fintype.card H : ℂ)*phase (Q x) else 0 := by
  classical
  simp_rw [quadratic_add Q, hi, add_zero, phase.map_add_eq_mul]
  rw [← Finset.mul_sum, character_sum]
  split_ifs <;> ring

/-- Averaging over H cancels every contribution outside H-perp. -/
theorem gauss_eq_perp_sum [Fintype A] [Fintype (perp Q H)]
    (hi : ∀ h : H, Q h.val = 0) :
    gauss Q = ∑ x : perp Q H, phase (Q x.val) := by
  classical
  have he : (Fintype.card H : ℂ)*gauss Q =
      (Fintype.card H : ℂ)*(∑ x : perp Q H, phase (Q x.val)) := by
    calc
      _ = ∑ h : H, ∑ x : A, phase (Q (x+h.val)) := by simp_rw [translated_sum]; simp
      _ = ∑ x : A, ∑ h : H, phase (Q (x+h.val)) := Finset.sum_comm
      _ = ∑ x : A, if x ∈ perp Q H then (Fintype.card H : ℂ)*phase (Q x) else 0 := by
        simp_rw [isotropic_average Q H hi]
      _ = ∑ x : perp Q H, (Fintype.card H : ℂ)*phase (Q x.val) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun x => by simp) _
      _ = _ := by rw [Finset.mul_sum]
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := H)) he

/-- Orthogonality on the full group, using nondegeneracy of the polar map. -/
theorem full_character_sum [Fintype A] (hnd : Q.polarBilin.Nondegenerate) (h : A) :
    (∑ x : A, phase (Q.polarBilin h x)) =
      if h = 0 then (Fintype.card A : ℂ) else 0 := by
  let c : AddChar A ℂ := phase.compAddMonoidHom (Q.polarBilin h).toAddMonoidHom
  have hc : c = 0 ↔ h = 0 := by
    rw [AddChar.eq_zero_iff]
    change (∀ x, phase (Q.polarBilin h x) = 1) ↔ h = 0
    simp only [phase_eq_one_iff]
    exact ⟨hnd.1 h, fun hh x => by simp [hh]⟩
  change (∑ x, c x) = _
  simp only [AddChar.sum_eq_ite, hc]

/-- The size formula needs nondegeneracy, but not isotropy of H. -/
theorem perp_card_mul [Fintype A] [Fintype H] [Fintype (perp Q H)]
    (hnd : Q.polarBilin.Nondegenerate) :
    Fintype.card (perp Q H) * Fintype.card H = Fintype.card A := by
  have he : (Fintype.card (perp Q H) : ℂ) * Fintype.card H = Fintype.card A := by
    calc
      _ = ∑ x : A, ∑ h : H, phase (Q.polarBilin x h.val) := by
        simp_rw [character_sum Q H]
        rw [← Finset.sum_filter,
          Finset.sum_subtype (p := fun x => x ∈ perp Q H) (F := inferInstance)
            _ (fun x => by simp)]
        simp
      _ = ∑ h : H, ∑ x : A, phase (Q.polarBilin h.val x) := by
        rw [Finset.sum_comm]
        congr 1
        ext h
        congr 1
        ext x
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polar_comm]
      _ = ∑ h : H, if h = 0 then (Fintype.card A : ℂ) else 0 := by
        simp_rw [full_character_sum Q hnd]
        apply Finset.sum_congr rfl
        intro h _
        simp only [Submodule.coe_eq_zero]
      _ = _ := by simp
  exact_mod_cast he

end IntegralLattices.QuadraticGaussOrthogonality
