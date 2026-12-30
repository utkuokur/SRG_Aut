import IntegralLattices.CyclicClassification
import IntegralLattices.ElementaryModels

/-!
# Anisotropic forms on groups killed by 2, and the forms killed by 4

`HasElementaryModel Q`: the form `Q` is one of ten model forms on `0`, `ℤ/2`, `(ℤ/2)²`, `(ℤ/2)³`
(`ElementaryModels`); the list may contain isometric forms twice.

* `elementary_models`: a finite anisotropic quadratic module killed by 2 with nondegenerate pairing
  has such a model (the step of `ElementaryForms`, applied at most three times;
  `models_card_le_two`, `models_card_le_four` bound the sizes on the way).
* `two_primary_models`: a finite anisotropic quadratic module killed by 4 with nondegenerate pairing
  has an elementary model or a model with an element of order four (`HasCyclicModel`).
-/

namespace IntegralLattices.ElementaryClassification

open DiscriminantNorm ElementaryForms ElementaryModels CyclicSplit CyclicRemainder TwoTorsion

variable {A : Type*} [AddCommGroup A] [Finite A]
variable (Q : QuadraticMap ℤ A ModZ) (h2 : ∀ x : A, (2 : ℤ) • x = 0)
    (ha : Q.Anisotropic) (hnd : Q.polarBilin.Nondegenerate)

include h2 ha hnd in
/-- The two-element bound ends the splitting process after one line. -/
theorem models_card_le_two (hcard : Nat.card A ≤ 2) :
    (∀ x : A, x = 0) ∨ ∃ c : Fin 2, Realizes Q (binaryNorm c) := by
  rcases elementary_step Q h2 ha hnd with hq | hz | hp
  · obtain ⟨a, c, hc, _, _, _, e, he⟩ := hq
    have hr := quarter_remainder_card Q h2 a c hc
    have hb : Nat.card (orthogonalPart Q a) ≤ 1 := by omega
    exact Or.inr ⟨c, remove_zero_remainder Q (remainderQuadratic Q a) _ e he
      (zero_of_card_le_one hb)⟩
  · exact Or.inl hz
  · have hc : Nat.card A = 4 := by simpa using realizes_card Q planeNorm hp
    omega

include h2 ha hnd in
/-- At most four elements: trivial, one line, two equal-sign lines, or plane. -/
theorem models_card_le_four (hcard : Nat.card A ≤ 4) :
    (∀ x : A, x = 0) ∨
    (∃ c : Fin 2, Realizes Q (binaryNorm c)) ∨
    (∃ c : Fin 2, Realizes Q (doubleNorm c)) ∨ Realizes Q planeNorm := by
  rcases elementary_step Q h2 ha hnd with hq | hz | hp
  · obtain ⟨a, c, hc, h2r, har, hndr, e, he⟩ := hq
    have hr := quarter_remainder_card Q h2 a c hc
    have hb : Nat.card (orthogonalPart Q a) ≤ 2 := by omega
    rcases models_card_le_two (remainderQuadratic Q a) h2r har hndr hb with hz | hl
    · exact Or.inr (Or.inl ⟨c, remove_zero_remainder Q (remainderQuadratic Q a)
        _ e he hz⟩)
    · obtain ⟨d, hd⟩ := hl
      have hm := prepend_model Q (remainderQuadratic Q a) c e he (binaryNorm d) hd
      have hcd := double_signs_equal Q ha c d hm
      subst d
      exact Or.inr (Or.inr (Or.inl ⟨c, hm⟩))
  · exact Or.inl hz
  · exact Or.inr (Or.inr (Or.inr hp))

/-- Ten parameter choices: trivial, plane, and four two-sign families.
All nontrivial alternatives carry an explicit norm-preserving linear equivalence. -/
def HasElementaryModel : Prop :=
  (∀ x : A, x = 0) ∨ Realizes Q planeNorm ∨
  (∃ c : Fin 2, Realizes Q (binaryNorm c)) ∨
  (∃ c : Fin 2, Realizes Q (doubleNorm c)) ∨
  (∃ c : Fin 2, Realizes Q (tripleNorm c)) ∨
  (∃ c : Fin 2, Realizes Q (linePlaneNorm c))

include h2 ha hnd in
/-- The cover uses only exponent two, anisotropy, nondegeneracy and
finiteness. Its size bound is proved, not a supplied model enumeration. -/
theorem elementary_models : HasElementaryModel Q := by
  have hcard := elementary_card_le_eight Q h2 ha
  rcases elementary_step Q h2 ha hnd with hq | hz | hp
  · obtain ⟨a, c, hc, h2r, har, hndr, e, he⟩ := hq
    have hr := quarter_remainder_card Q h2 a c hc
    have hb : Nat.card (orthogonalPart Q a) ≤ 4 := by omega
    rcases models_card_le_four (remainderQuadratic Q a) h2r har hndr hb with
      hz | hl | hd | hp
    · right; right; left
      exact ⟨c, remove_zero_remainder Q (remainderQuadratic Q a) _ e he hz⟩
    · obtain ⟨d, hd⟩ := hl
      have hm := prepend_model Q (remainderQuadratic Q a) c e he (binaryNorm d) hd
      have hcd := double_signs_equal Q ha c d hm
      subst d
      right; right; right; left
      exact ⟨c, hm⟩
    · obtain ⟨d, hd⟩ := hd
      have hm := prepend_model Q (remainderQuadratic Q a) c e he (doubleNorm d) hd
      have hcd := triple_signs_equal Q ha c d hm
      subst d
      right; right; right; right; left
      exact ⟨c, hm⟩
    · right; right; right; right; right
      exact ⟨c, prepend_model Q (remainderQuadratic Q a) c e he planeNorm hp⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hp)

open CyclicClassification

include ha hnd in
/-- Both two-primary branches together; no signature hypothesis
or lattice classification is an input to this statement. -/
theorem two_primary_models (h4 : ∀ x : A, (4 : ℤ) • x = 0) :
    HasElementaryModel Q ∨ HasCyclicModel Q := by
  rcases elementary_or_cyclic_models Q h4 ha with h2 | hm
  · exact Or.inl (elementary_models Q h2 ha hnd)
  · exact Or.inr hm

end IntegralLattices.ElementaryClassification
