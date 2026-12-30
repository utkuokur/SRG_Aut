import IntegralLattices.DiscriminantNorm
import IntegralLattices.PrimarySplit

/-!
# Doubles in an anisotropic quadratic module killed by 4

For a quadratic module `Q : A → ℚ/ℤ` with `4 • A = 0`: the doubles `2x` are pairwise orthogonal
(`doubles_orthogonal`), so `x ↦ Q (2x)` is additive (`doubleNorm`).  If `Q` is anisotropic, a
nonzero double has norm `1/2` (`nonzero_double_norm`) and any two nonzero doubles are equal
(`nonzero_doubles_equal`): doubling has at most two values (`doubles_at_most_two`).
-/

namespace IntegralLattices.Doubling

open DiscriminantNorm PrimarySplit

theorem halfClass_nonzero : integerClass (1/2) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (integerClass_zero_iff _).mp h
  have he : (2 : ℚ)*n=1 := by linarith
  have hi : (2 : ℤ)*n=1 := by exact_mod_cast he
  omega

/-- The only values in Q/Z killed by two are zero and one half. -/
theorem modZ_two_torsion (z : ModZ) (hz : (2 : ℤ) • z = 0) :
    z = 0 ∨ z = integerClass (1/2) := by
  obtain ⟨r, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective z
  change (2 : ℤ) • integerClass r = 0 at hz
  rw [← map_smul, integerClass_zero_iff] at hz
  obtain ⟨n, hn⟩ := hz
  change (2 : ℚ)*r = (n : ℚ) at hn
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm
  · left
    apply (integerClass_zero_iff r).mpr
    refine ⟨n/2, ?_⟩
    have he : n = 2*(n/2) := by omega
    have heq : (n : ℚ) = 2*((n/2 : ℤ) : ℚ) := by exact_mod_cast he
    linarith
  · right
    apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
    apply Submodule.mem_one.mpr
    refine ⟨n/2, ?_⟩
    change ((n/2 : ℤ) : ℚ) = r - 1/2
    have he : n = 2*(n/2)+1 := by omega
    have heq : (n : ℚ) = 2*((n/2 : ℤ) : ℚ)+1 := by exact_mod_cast he
    linarith

section General
variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h4 : ∀ x : A, (4 : ℤ) • x = 0)
include h4

theorem doubles_orthogonal (x y : A) :
    Q.polarBilin ((2 : ℤ) • x) ((2 : ℤ) • y) = 0 := by
  calc Q.polarBilin ((2 : ℤ) • x) ((2 : ℤ) • y) = Q.polarBilin ((4 : ℤ) • x) y := by
         simp only [map_smul]
         change (2 : ℤ) • ((2 : ℤ) • Q.polarBilin x y) =
           (4 : ℤ) • Q.polarBilin x y
         module
       _ = 0 := by rw [h4]; simp

theorem double_norm_add (x y : A) :
    Q ((2 : ℤ) • (x+y)) = Q ((2 : ℤ) • x) + Q ((2 : ℤ) • y) := by
  have h := doubles_orthogonal Q h4 x y
  change Q ((2 : ℤ) • x + (2 : ℤ) • y) - Q ((2 : ℤ) • x) - Q ((2 : ℤ) • y) = 0 at h
  rw [smul_add]
  exact sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using h)

def doubleNorm : A →+ ModZ where
  toFun x := Q ((2 : ℤ) • x)
  map_zero' := by simp
  map_add' := double_norm_add Q h4

theorem double_norm_two_torsion (x : A) : (2 : ℤ) • Q ((2 : ℤ) • x) = 0 := by
  have h := twice_exponent_kills_value Q 4 x (h4 x)
  rw [Q.map_smul]
  simpa only [smul_smul] using! h

theorem double_norm_detects_equality (ha : Q.Anisotropic) (x y : A)
    (hxy : Q ((2 : ℤ) • x) = Q ((2 : ℤ) • y)) : (2 : ℤ) • x = (2 : ℤ) • y := by
  have he : doubleNorm Q h4 (x-y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  have hzero := ha ((2 : ℤ) • (x-y)) he
  simpa only [smul_sub, sub_eq_zero] using hzero

theorem nonzero_double_norm (ha : Q.Anisotropic) (x : A) (hx : (2 : ℤ) • x ≠ 0) :
    Q ((2 : ℤ) • x) = integerClass (1/2) := by
  rcases modZ_two_torsion _ (double_norm_two_torsion Q h4 x) with h | h
  · exact False.elim (hx (ha _ h))
  · exact h

/-- All nonzero doubles coincide. This is stronger than merely being
killed by two, and rules out two independent order-four directions. -/
theorem nonzero_doubles_equal (ha : Q.Anisotropic) (x y : A)
    (hx : (2 : ℤ) • x ≠ 0) (hy : (2 : ℤ) • y ≠ 0) :
    (2 : ℤ) • x = (2 : ℤ) • y :=
  double_norm_detects_equality Q h4 ha x y
    ((nonzero_double_norm Q h4 ha x hx).trans (nonzero_double_norm Q h4 ha y hy).symm)

theorem doubles_at_most_two (ha : Q.Anisotropic) :
    ∃ t : A, ∀ x : A, (2 : ℤ) • x = 0 ∨ (2 : ℤ) • x = t := by
  classical
  by_cases h : ∃ y : A, (2 : ℤ) • y ≠ 0
  · obtain ⟨y, hy⟩ := h
    refine ⟨(2 : ℤ) • y, fun x => ?_⟩
    by_cases hx : (2 : ℤ) • x = 0
    · exact Or.inl hx
    · exact Or.inr (nonzero_doubles_equal Q h4 ha x y hx hy)
  · refine ⟨0, fun x => Or.inl ?_⟩
    by_contra hx
    exact h ⟨x, hx⟩

end General

end IntegralLattices.Doubling
