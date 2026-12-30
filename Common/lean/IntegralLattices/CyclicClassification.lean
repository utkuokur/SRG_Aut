import IntegralLattices.CyclicModels
import IntegralLattices.CyclicNormValues

/-!
# Anisotropic forms with an element of order four

`HasCyclicModel Q`: the form `Q` is one of the models `cyclicNorm c` on `ℤ/4` (four parameters) or
`pairNorm c d` on `ℤ/4 × ℤ/2` (eight parameters); the list may contain isometric forms twice.

* `order_four_models`: a finite anisotropic quadratic module killed by 4 with an element of order
  four has such a model.
* `elementary_or_cyclic_models`: a finite anisotropic quadratic module killed by 4 is killed by 2 or
  has such a model.
-/

namespace IntegralLattices.CyclicClassification

open DiscriminantNorm CyclicNormValues CyclicModels CyclicSplit CyclicRemainder

variable {A : Type*} [AddCommGroup A]

/-- Every value of Q is identified, under an actual linear equivalence,
with one of twelve explicit parameter choices on standard finite groups. -/
def HasCyclicModel (Q : QuadraticMap ℤ A ModZ) : Prop :=
  (∃ (c : Fin 4) (e : ZMod 4 ≃ₗ[ℤ] A), ∀ x, Q (e x) = cyclicNorm c x) ∨
  (∃ (c : Fin 4) (d : Fin 2) (e : (ZMod 4 × ZMod 2) ≃ₗ[ℤ] A),
    ∀ x, Q (e x) = pairNorm c d x)

variable (Q : QuadraticMap ℤ A ModZ) (h4 : ∀ x : A, (4 : ℤ) • x = 0)
    (ha : Q.Anisotropic) (a : A) (ha2 : (2 : ℤ) • a ≠ 0)

include h4 ha ha2 in
theorem order_four_models [Finite A] : HasCyclicModel Q := by
  classical
  obtain ⟨c, hc⟩ := generator_norm Q h4 ha a ha2
  by_cases hex : ∃ b : orthogonalPart Q a, b ≠ 0
  · obtain ⟨b, hb⟩ := hex
    obtain ⟨d, hd⟩ := remainder_generator_norm Q h4 ha a ha2 b hb
    let eb : ZMod 2 ≃ₗ[ℤ] orthogonalPart Q a :=
      binaryCoordinates (orthogonal_card_le_two Q h4 ha a ha2) b
        (orthogonal_exponent_two Q h4 ha a ha2 b) hb
    let e : (ZMod 4 × ZMod 2) ≃ₗ[ℤ] A :=
      ((cyclicCoordinates Q h4 ha a ha2).prodCongr eb).trans
        (cyclicEquiv Q h4 ha a ha2)
    refine Or.inr ⟨c, d, e, fun x => ?_⟩
    change Q (cyclicEquiv Q h4 ha a ha2
      (cyclicCoordinates Q h4 ha a ha2 x.1, eb x.2)) = pairNorm c d x
    rw [cyclicEquiv_norm, cyclicCoordinates_norm Q h4 ha a ha2 c hc]
    unfold pairNorm
    congr 1
    dsimp only [eb]
    rw [binaryCoordinates_apply]
    change Q ((x.2.val : ℤ) • (b : A)) =
      integerClass (((2*(d.val : ℚ)+1)*(x.2.val : ℚ)^2)/4)
    rw [Q.map_smul, hd, ← map_smul]
    congr 1
    change (((x.2.val : ℤ)*(x.2.val : ℤ) : ℤ) : ℚ)*((2*(d.val : ℚ)+1)/4) =
      ((2*(d.val : ℚ)+1)*(x.2.val : ℚ)^2)/4
    push_cast
    ring
  · have hz : ∀ x : orthogonalPart Q a, x = 0 := by
      intro x
      by_contra hx
      exact hex ⟨x, hx⟩
    let : Unique (orthogonalPart Q a) := ⟨⟨0⟩, hz⟩
    let e : ZMod 4 ≃ₗ[ℤ] A :=
      (cyclicCoordinates Q h4 ha a ha2).trans
        ((LinearEquiv.prodUnique (R := ℤ) (M := cyclicPart a)
          (M₂ := orthogonalPart Q a)).symm.trans (cyclicEquiv Q h4 ha a ha2))
    refine Or.inl ⟨c, e, fun x => ?_⟩
    change Q (cyclicEquiv Q h4 ha a ha2
      (cyclicCoordinates Q h4 ha a ha2 x, 0)) = cyclicNorm c x
    rw [cyclicEquiv_norm]
    simpa only [ZeroMemClass.coe_zero, map_zero, add_zero] using
      cyclicCoordinates_norm Q h4 ha a ha2 c hc x

include h4 ha in
theorem elementary_or_cyclic_models [Finite A] :
    (∀ x : A, (2 : ℤ) • x = 0) ∨ HasCyclicModel Q := by
  classical
  by_cases h2 : ∀ x : A, (2 : ℤ) • x = 0
  · exact Or.inl h2
  · push Not at h2
    obtain ⟨a, ha2⟩ := h2
    exact Or.inr (order_four_models Q h4 ha a ha2)

end IntegralLattices.CyclicClassification
