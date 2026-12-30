import IntegralLattices.Doubling
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Anisotropic quadratic modules killed by 2

Size bounds for an anisotropic quadratic module `Q : A → ℚ/ℤ` in which every element is killed by 2,
used in the classification of `ElementaryForms`.  Twice the norm takes the values `0` and `1/2`
(`twiceNorm_values`); a module whose norm takes only the values `0` and `1/2` has at most four
elements (`half_valued_card_le_four`).
-/

namespace IntegralLattices.TwoTorsion

open DiscriminantNorm PrimarySplit Doubling

theorem half_add_half : integerClass (1/2) + integerClass (1/2) = 0 := by
  rw [← map_add]
  apply (integerClass_zero_iff _).mpr
  exact ⟨1, by norm_num⟩

section Group
variable {A : Type*} [AddCommGroup A]

theorem neg_eq_self_of_two (x : A) (hx : (2 : ℤ) • x = 0) : -x = x := by
  apply neg_eq_iff_add_eq_zero.mpr
  simpa only [two_zsmul] using hx

theorem add_eq_zero_iff_eq_of_two (h2 : ∀ x : A, (2 : ℤ) • x = 0) (x y : A) :
    x+y=0 ↔ x=y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_of_two y (h2 y)]

theorem card_le_two_of_cover (t : A) (hc : ∀ x : A, x=0 ∨ x=t) : Nat.card A ≤ 2 := by
  let f : Fin 2 → A := ![0, t]
  have hf : Function.Surjective f := by
    intro x
    rcases hc x with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
  simpa using Nat.card_le_card_of_surjective f hf

theorem card_le_four_of_cover (a b : A)
    (hc : ∀ x : A, x=0 ∨ x=a ∨ x=b ∨ x=a+b) : Nat.card A ≤ 4 := by
  let f : Fin 4 → A := ![0, a, b, a+b]
  have hf : Function.Surjective f := by
    intro x
    rcases hc x with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  simpa using Nat.card_le_card_of_surjective f hf

end Group

section HomCard
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem card_eq_range_mul_ker (f : A →+ B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem card_range_le_two_of_values (f : A →+ B) (v : B)
    (hv : ∀ x : A, f x=0 ∨ f x=v) : Nat.card f.range ≤ 2 := by
  classical
  let tag : f.range → Fin 2 := fun x => if x.val=0 then 0 else 1
  have hi : Function.Injective tag := by
    intro x y h
    apply Subtype.ext
    by_cases hx : x.val=0 <;> by_cases hy : y.val=0
    · exact hx.trans hy.symm
    · simp only [tag, ite_eq_left hx, ite_eq_right hy] at h
      exact False.elim (by cases h)
    · simp only [tag, ite_eq_right hx, ite_eq_left hy] at h
      exact False.elim (by cases h)
    · obtain ⟨a, ha⟩ := x.property
      obtain ⟨b, hb⟩ := y.property
      have hxa : x.val=v := (ha ▸ hv a).resolve_left hx
      have hyb : y.val=v := (hb ▸ hv b).resolve_left hy
      exact hxa.trans hyb.symm
  simpa using Nat.card_le_card_of_injective tag hi

end HomCard

section HalfValued
variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (ha : Q.Anisotropic) (h2 : ∀ x : A, (2 : ℤ) • x = 0)
    (hv : ∀ x : A, Q x = 0 ∨ Q x = integerClass (1/2))

include ha hv in
theorem half_norm_of_ne_zero (x : A) (hx : x ≠ 0) : Q x = integerClass (1/2) := by
  rcases hv x with h | h
  · exact False.elim (hx (ha x h))
  · exact h

include ha h2 hv in
theorem half_pairing (x y : A) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    Q.polarBilin x y = integerClass (1/2) := by
  have hxy : x+y ≠ 0 := fun h => hne ((add_eq_zero_iff_eq_of_two h2 x y).mp h)
  change Q (x+y) - Q x - Q y = integerClass (1/2)
  rw [half_norm_of_ne_zero Q ha hv _ hxy, half_norm_of_ne_zero Q ha hv x hx,
    half_norm_of_ne_zero Q ha hv y hy, sub_self, zero_sub]
  exact neg_eq_iff_add_eq_zero.mpr half_add_half

include ha h2 hv in
/-- A half-valued anisotropic form has no three independent binary
directions: otherwise bilinearity gives both b(x,y+z)=1/2 and zero. -/
theorem half_valued_four_cover :
    ∃ a b : A, ∀ x : A, x=0 ∨ x=a ∨ x=b ∨ x=a+b := by
  classical
  by_cases hex : ∃ a : A, a ≠ 0
  · obtain ⟨a, ha0⟩ := hex
    by_cases hey : ∃ b : A, b ≠ 0 ∧ b ≠ a
    · obtain ⟨b, hb0, hba⟩ := hey
      refine ⟨a, b, fun x => ?_⟩
      by_cases hx0 : x=0
      · exact Or.inl hx0
      by_cases hxa : x=a
      · exact Or.inr (Or.inl hxa)
      by_cases hxb : x=b
      · exact Or.inr (Or.inr (Or.inl hxb))
      by_cases hxab : x=a+b
      · exact Or.inr (Or.inr (Or.inr hxab))
      have hbx0 : b+x ≠ 0 := fun h => hxb ((add_eq_zero_iff_eq_of_two h2 b x).mp h).symm
      have habx : a ≠ b+x := by
        intro h
        apply hxab
        calc x = b+(b+x) := by
               rw [← add_assoc, (add_eq_zero_iff_eq_of_two h2 b b).mpr rfl, zero_add]
             _ = a+b := by rw [← h, add_comm]
      have hp := half_pairing Q ha h2 hv a (b+x) ha0 hbx0 habx
      rw [map_add, half_pairing Q ha h2 hv a b ha0 hb0 (Ne.symm hba),
        half_pairing Q ha h2 hv a x ha0 hx0 (Ne.symm hxa), half_add_half] at hp
      exact False.elim (halfClass_nonzero hp.symm)
    · refine ⟨a, 0, fun x => ?_⟩
      by_cases hx0 : x=0
      · exact Or.inl hx0
      have hxa : x=a := by by_contra h; exact hey ⟨x, hx0, h⟩
      exact Or.inr (Or.inl hxa)
  · refine ⟨0, 0, fun x => Or.inl ?_⟩
    by_contra h
    exact hex ⟨x, h⟩

include ha h2 hv in
theorem half_valued_card_le_four : Nat.card A ≤ 4 := by
  obtain ⟨a, b, hc⟩ := half_valued_four_cover Q ha h2 hv
  exact card_le_four_of_cover a b hc

end HalfValued

section ElementaryTwo
variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h2 : ∀ x : A, (2 : ℤ) • x = 0)

include h2 in
theorem twice_norm_add (x y : A) :
    (2 : ℤ) • Q (x+y) = (2 : ℤ) • Q x + (2 : ℤ) • Q y := by
  have hb : (2 : ℤ) • Q.polarBilin x y = 0 := by
    rw [← map_smul, h2]
    simp
  change (2 : ℤ) • (Q (x+y)-Q x-Q y) = 0 at hb
  simp only [two_zsmul] at hb ⊢
  have he : (Q (x+y)+Q (x+y)) - (Q x+Q x) - (Q y+Q y) = 0 := by
    convert hb using 1
    abel
  exact sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using he)

def twiceNorm : A →+ ModZ where
  toFun x := (2 : ℤ) • Q x
  map_zero' := by simp only [map_zero, two_zsmul, zero_add]
  map_add' := twice_norm_add Q h2

include h2 in
theorem twiceNorm_values (x : A) :
    twiceNorm Q h2 x = 0 ∨ twiceNorm Q h2 x = integerClass (1/2) := by
  apply modZ_two_torsion
  change (2 : ℤ) • ((2 : ℤ) • Q x) = 0
  simpa only [smul_smul] using twice_exponent_kills_value Q 2 x (h2 x)

include h2 in
theorem twiceNorm_ker_card_le_four (ha : Q.Anisotropic) :
    Nat.card (twiceNorm Q h2).ker ≤ 4 := by
  let R := Q.comp (twiceNorm Q h2).ker.subtype.toIntLinearMap
  have hRa : R.Anisotropic := fun x hx => Subtype.ext (ha x.val hx)
  have hR2 : ∀ x : (twiceNorm Q h2).ker, (2 : ℤ) • x = 0 :=
    fun x => Subtype.ext (h2 x.val)
  apply half_valued_card_le_four R hRa hR2
  intro x
  exact modZ_two_torsion (Q x.val) x.property

include h2 in
/-- An anisotropic quadratic group killed by two has at most eight
elements. This uses a kernel of size at most four and an image of size
at most two, not an assumed finite-form table. -/
theorem elementary_card_le_eight (ha : Q.Anisotropic) : Nat.card A ≤ 8 := by
  rw [card_eq_range_mul_ker (twiceNorm Q h2)]
  exact (Nat.mul_le_mul (card_range_le_two_of_values _ _ (twiceNorm_values Q h2))
    (twiceNorm_ker_card_le_four Q h2 ha)).trans (by norm_num)

include h2 in
/-- A radical vector of norm one half leaves only two possibilities
in the kernel of the doubled-norm homomorphism. -/
theorem radical_half_kernel_cover (ha : Q.Anisotropic) (t : A)
    (ht : Q t = integerClass (1/2)) (ho : ∀ x : A, Q.polarBilin x t = 0) :
    ∃ u : (twiceNorm Q h2).ker, ∀ x : (twiceNorm Q h2).ker, x=0 ∨ x=u := by
  have htk : t ∈ (twiceNorm Q h2).ker := by
    change (2 : ℤ) • Q t = 0
    rw [ht, two_zsmul, half_add_half]
  refine ⟨⟨t, htk⟩, fun x => ?_⟩
  rcases modZ_two_torsion (Q x.val) x.property with hx | hx
  · exact Or.inl (Subtype.ext (ha x.val hx))
  · right
    apply Subtype.ext
    have hb := ho x.val
    change Q (x.val+t) - Q x.val - Q t = 0 at hb
    have he : Q (x.val+t) = Q x.val + Q t :=
      sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using hb)
    rw [hx, ht, half_add_half] at he
    exact (add_eq_zero_iff_eq_of_two h2 x.val t).mp (ha _ he)

include h2 in
theorem elementary_card_le_four_of_radical_half (ha : Q.Anisotropic) (t : A)
    (ht : Q t = integerClass (1/2)) (ho : ∀ x : A, Q.polarBilin x t = 0) :
    Nat.card A ≤ 4 := by
  obtain ⟨u, hu⟩ := radical_half_kernel_cover Q h2 ha t ht ho
  rw [card_eq_range_mul_ker (twiceNorm Q h2)]
  exact (Nat.mul_le_mul (card_range_le_two_of_values _ _ (twiceNorm_values Q h2))
    (card_le_two_of_cover u hu)).trans (by norm_num)

end ElementaryTwo

end IntegralLattices.TwoTorsion
