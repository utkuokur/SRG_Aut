import IntegralLattices.Doubling

/-! Exact Q/Z arithmetic for splitting off an order-four direction.
The half-norm and its polar pairing have different denominators. -/

namespace IntegralLattices.CyclicArithmetic

open DiscriminantNorm PrimarySplit Doubling

@[simp] theorem integerClass_one : integerClass 1 = 0 :=
  (integerClass_zero_iff 1).mpr ⟨1, rfl⟩

/-- Representatives for torsion in Q/Z, proved from rational
representatives and integer division, not an assumed finite table. -/
theorem torsion_representative (n : ℕ) (hn : 0 < n) (z : ModZ)
    (hz : (n : ℤ) • z = 0) : ∃ k : Fin n, z = integerClass ((k.val : ℚ)/n) := by
  obtain ⟨r, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective z
  change (n : ℤ) • integerClass r = 0 at hz
  rw [← map_smul, integerClass_zero_iff] at hz
  obtain ⟨m, hm⟩ := hz
  change (n : ℚ)*r = (m : ℚ) at hm
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  let k : Fin n := ⟨(m % (n : ℤ)).toNat, by
    have hlo := Int.emod_nonneg m (ne_of_gt hnz)
    have hhi := Int.emod_lt_of_pos m hnz
    omega⟩
  refine ⟨k, ?_⟩
  have hk : (k.val : ℤ) = m % (n : ℤ) := by
    dsimp [k]
    exact Int.toNat_of_nonneg (Int.emod_nonneg m (ne_of_gt hnz))
  have he : m = (m/(n : ℤ))*(n : ℤ)+(k.val : ℤ) := by
    rw [hk]
    exact (Int.ediv_mul_add_emod m (n : ℤ)).symm
  have heq : (m : ℚ) = ((m/(n : ℤ) : ℤ) : ℚ)*(n : ℚ)+(k.val : ℚ) := by
    exact_mod_cast he
  apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
  apply Submodule.mem_one.mpr
  refine ⟨m/(n : ℤ), ?_⟩
  change ((m/(n : ℤ) : ℤ) : ℚ) = r - (k.val : ℚ)/(n : ℚ)
  apply (eq_sub_iff_add_eq).mpr
  apply (mul_right_cancel₀ (ne_of_gt hnq))
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hnq)]
  nlinarith

theorem primitive_four_values (z : ModZ)
    (hz4 : (4 : ℤ) • z = 0) (hz2 : (2 : ℤ) • z = integerClass (1/2)) :
    z = integerClass (1/4) ∨ z = integerClass (3/4) := by
  obtain ⟨k, hk⟩ := torsion_representative 4 (by omega) z hz4
  fin_cases k
  · have hz0 : z = 0 := by simpa using hk
    rw [hz0] at hz2
    exact False.elim (halfClass_nonzero (by simpa only [two_zsmul, zero_add] using hz2.symm))
  · exact Or.inl (by simpa using hk)
  · rw [hk, ← map_smul] at hz2
    norm_num at hz2
    exact False.elim (halfClass_nonzero hz2.symm)
  · exact Or.inr (by simpa using hk)

theorem primitive_four_spans (z : ModZ)
    (hz : z = integerClass (1/4) ∨ z = integerClass (3/4))
    (w : ModZ) (hw : (4 : ℤ) • w = 0) : ∃ k : ℤ, k • z = w := by
  obtain ⟨i, hi⟩ := torsion_representative 4 (by omega) w hw
  rcases hz with hz | hz
  · refine ⟨i.val, ?_⟩
    rw [hz, hi, ← map_smul]
    congr 1
    change (i.val : ℚ)*(1/4) = (i.val : ℚ)/4
    ring
  · refine ⟨3*(i.val : ℤ), ?_⟩
    rw [hz, hi, ← map_smul]
    apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
    apply Submodule.mem_one.mpr
    refine ⟨2*(i.val : ℤ), ?_⟩
    change ((2*(i.val : ℤ) : ℤ) : ℚ) =
      ((3*(i.val : ℤ) : ℤ) : ℚ)*(3/4) - (i.val : ℚ)/4
    push_cast
    ring

theorem primitive_four_annihilator (z : ModZ)
    (hz : z = integerClass (1/4) ∨ z = integerClass (3/4))
    (k : ℤ) (hk : k • z = 0) : ∃ m : ℤ, k = 4*m := by
  rcases hz with hz | hz
  · rw [hz, ← map_smul, integerClass_zero_iff] at hk
    obtain ⟨m, hm⟩ := hk
    change (k : ℚ)*(1/4) = (m : ℚ) at hm
    refine ⟨m, ?_⟩
    have he : (k : ℚ) = 4*(m : ℚ) := by linarith
    exact_mod_cast he
  · rw [hz, ← map_smul, integerClass_zero_iff] at hk
    obtain ⟨m, hm⟩ := hk
    change (k : ℚ)*(3/4) = (m : ℚ) at hm
    have he : (3 : ℚ)*k = 4*(m : ℚ) := by linarith
    have hei : (3 : ℤ)*k = 4*m := by exact_mod_cast he
    refine ⟨k/4, ?_⟩
    omega

section Quadratic
variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h4 : ∀ x : A, (4 : ℤ) • x = 0)

include h4 in
theorem pairing_four_torsion (x a : A) : (4 : ℤ) • Q.polarBilin x a = 0 := by
  rw [← map_smul, h4]
  simp

include h4 in
theorem order_four_self_pairing (ha : Q.Anisotropic) (a : A)
    (ha2 : (2 : ℤ) • a ≠ 0) :
    Q.polarBilin a a = integerClass (1/4) ∨ Q.polarBilin a a = integerClass (3/4) := by
  apply primitive_four_values _ (pairing_four_torsion Q h4 a a)
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self]
  have h := nonzero_double_norm Q h4 ha a ha2
  rw [Q.map_smul] at h
  convert h using 1
  module

end Quadratic

end IntegralLattices.CyclicArithmetic
