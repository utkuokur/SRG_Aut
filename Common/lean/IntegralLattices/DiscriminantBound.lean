import IntegralLattices.TwoTorsion
import Mathlib.GroupTheory.PGroup

/-!
# An anisotropic quadratic module killed by 4 has at most eight elements

For an anisotropic quadratic module `Q : A → ℚ/ℤ` with `4 • A = 0`: doubling is a homomorphism
`doublingHom` whose kernel, the part killed by 2, carries an anisotropic form
(`twoQuadratic_anisotropic`); if some element has a nonzero double, this kernel has at most four
elements (`two_kernel_card_le_four_of_nonzero_double`).  Together with the bounds of `TwoTorsion`
and `Doubling`: `Nat.card A ≤ 8` (`four_exponent_card_le_eight`).
-/

namespace IntegralLattices.DiscriminantBound

open DiscriminantNorm PrimarySplit Doubling TwoTorsion

section General
variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h4 : ∀ x : A, (4 : ℤ) • x = 0)

def doublingHom : A →+ A := (2 : ℤ) • AddMonoidHom.id A

def twoQuadratic : QuadraticMap ℤ (doublingHom (A := A)).ker ModZ :=
  Q.comp (doublingHom.ker.subtype.toIntLinearMap)

theorem twoQuadratic_anisotropic (ha : Q.Anisotropic) : (twoQuadratic Q).Anisotropic :=
  fun x hx => Subtype.ext (ha x.val hx)

theorem two_kernel_exponent (x : (doublingHom (A := A)).ker) : (2 : ℤ) • x = 0 :=
  Subtype.ext x.property

include h4 in
theorem double_mem_two_kernel (a : A) : (2 : ℤ) • a ∈ (doublingHom (A := A)).ker := by
  change (2 : ℤ) • ((2 : ℤ) • a) = 0
  simpa only [smul_smul] using! h4 a

include h4 in
theorem double_in_restricted_radical (a : A) (x : (doublingHom (A := A)).ker) :
    (twoQuadratic Q).polarBilin x ⟨(2 : ℤ) • a, double_mem_two_kernel h4 a⟩ = 0 := by
  change Q.polarBilin x.val ((2 : ℤ) • a) = 0
  have hx : (2 : ℤ) • x.val = 0 := x.property
  calc Q.polarBilin x.val ((2 : ℤ) • a) = Q.polarBilin ((2 : ℤ) • x.val) a := by
         simp only [map_smul]
         rfl
       _ = 0 := by rw [hx]; simp

include h4 in
theorem two_kernel_card_le_four_of_nonzero_double (ha : Q.Anisotropic) (a : A)
    (ha2 : (2 : ℤ) • a ≠ 0) : Nat.card (doublingHom (A := A)).ker ≤ 4 := by
  apply elementary_card_le_four_of_radical_half (twoQuadratic Q) two_kernel_exponent
    (twoQuadratic_anisotropic Q ha) ⟨(2 : ℤ) • a, double_mem_two_kernel h4 a⟩
  · exact nonzero_double_norm Q h4 ha a ha2
  · exact double_in_restricted_radical Q h4 a

include h4 in
/-- The entire anisotropic exponent-four group has at most eight
elements: the order-four case sharpens the two-torsion kernel bound. -/
theorem four_exponent_card_le_eight (ha : Q.Anisotropic) : Nat.card A ≤ 8 := by
  classical
  by_cases hex : ∃ a : A, (2 : ℤ) • a ≠ 0
  · obtain ⟨a, ha2⟩ := hex
    obtain ⟨t, ht⟩ := doubles_at_most_two Q h4 ha
    rw [card_eq_range_mul_ker (doublingHom (A := A))]
    exact (Nat.mul_le_mul (card_range_le_two_of_values doublingHom t ht)
      (two_kernel_card_le_four_of_nonzero_double Q h4 ha a ha2)).trans (by norm_num)
  · have h2 : ∀ x : A, (2 : ℤ) • x = 0 := by
      intro x
      by_contra hx
      exact hex ⟨x, hx⟩
    exact elementary_card_le_eight Q h2 ha

end General

end IntegralLattices.DiscriminantBound
