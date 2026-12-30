import IntegralLattices.ElementaryForms

/-! Explicit elementary-two model functions and transport helpers.
The final cover is proved in `ElementaryClassification`. -/

namespace IntegralLattices.ElementaryModels

open DiscriminantNorm ElementaryForms

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A value-preserving linear equivalence, not merely equality of group orders. -/
def Realizes (Q : QuadraticMap ℤ A ModZ) (q : B → ModZ) : Prop :=
  ∃ e : B ≃ₗ[ℤ] A, ∀ x, Q (e x) = q x

def doubleNorm (c : Fin 2) (x : ZMod 2 × ZMod 2) : ModZ :=
  binaryNorm c x.1 + binaryNorm c x.2

def tripleNorm (c : Fin 2) (x : ZMod 2 × (ZMod 2 × ZMod 2)) : ModZ :=
  binaryNorm c x.1 + doubleNorm c x.2

def linePlaneNorm (c : Fin 2) (x : ZMod 2 × (ZMod 2 × ZMod 2)) : ModZ :=
  binaryNorm c x.1 + planeNorm x.2

theorem binary_zero (c : Fin 2) : binaryNorm c 0 = 0 := by
  unfold binaryNorm
  change integerClass (((2*(c.val : ℚ)+1)*((0 : ℕ) : ℚ)^2)/4) = 0
  norm_num

theorem binary_one (c : Fin 2) :
    binaryNorm c 1 = integerClass ((2*(c.val : ℚ)+1)/4) := by
  unfold binaryNorm
  change integerClass (((2*(c.val : ℚ)+1)*((1 : ℕ) : ℚ)^2)/4) = _
  norm_num

theorem mixed_binary_sum (c d : Fin 2) (h : c ≠ d) :
    binaryNorm c 1 + binaryNorm d 1 = 0 := by
  rw [binary_one, binary_one, ← map_add]
  apply (integerClass_zero_iff _).mpr
  refine ⟨1, ?_⟩
  fin_cases c <;> fin_cases d
  all_goals norm_num at h
  all_goals norm_num

theorem realizes_anisotropic (Q : QuadraticMap ℤ A ModZ) (ha : Q.Anisotropic)
    (q : B → ModZ) (h : Realizes Q q) (x : B) (hx : q x = 0) : x = 0 := by
  obtain ⟨e, he⟩ := h
  apply e.injective
  rw [map_zero]
  exact ha (e x) ((he x).trans hx)

theorem realizes_card (Q : QuadraticMap ℤ A ModZ) (q : B → ModZ)
    (h : Realizes Q q) : Nat.card A = Nat.card B := by
  obtain ⟨e, _⟩ := h
  exact (Nat.card_congr e.toEquiv).symm

theorem zero_of_card_le_one [Finite A] (h : Nat.card A ≤ 1) (x : A) : x = 0 := by
  let := Fintype.ofFinite A
  have hc : Fintype.card A ≤ 1 := by simpa only [Nat.card_eq_fintype_card] using h
  let := Fintype.card_le_one_iff_subsingleton.mp hc
  exact Subsingleton.elim _ _

/-- Remove a zero remainder without discarding its value-preserving map. -/
theorem remove_zero_remainder (Q : QuadraticMap ℤ A ModZ)
    (R : QuadraticMap ℤ B ModZ) (q : C → ModZ)
    (e : (C × B) ≃ₗ[ℤ] A) (he : ∀ x, Q (e x) = q x.1 + R x.2)
    (hz : ∀ x : B, x = 0) : Realizes Q q := by
  let : Unique B := ⟨⟨0⟩, hz⟩
  refine ⟨(LinearEquiv.prodUnique (R := ℤ) (M := C) (M₂ := B)).symm.trans e, ?_⟩
  intro x
  change Q (e (x, 0)) = q x
  simpa only [map_zero, add_zero] using he (x, 0)

theorem prepend_model (Q : QuadraticMap ℤ A ModZ) (R : QuadraticMap ℤ B ModZ)
    (c : Fin 2) (e : (ZMod 2 × B) ≃ₗ[ℤ] A)
    (he : ∀ x, Q (e x) = binaryNorm c x.1 + R x.2)
    (q : C → ModZ) (hr : Realizes R q) :
    Realizes Q (fun x : ZMod 2 × C => binaryNorm c x.1 + q x.2) := by
  obtain ⟨f, hf⟩ := hr
  refine ⟨((LinearEquiv.refl ℤ (ZMod 2)).prodCongr f).trans e, ?_⟩
  intro x
  change Q (e (x.1, f x.2)) = _
  rw [he, hf]

/-- Opposite quarter signs would create a nonzero isotropic vector (1,1). -/
theorem double_signs_equal (Q : QuadraticMap ℤ A ModZ) (ha : Q.Anisotropic)
    (c d : Fin 2)
    (h : Realizes Q (fun x : ZMod 2 × ZMod 2 => binaryNorm c x.1 + binaryNorm d x.2)) :
    c = d := by
  by_contra hcd
  have hz := realizes_anisotropic Q ha _ h (1, 1) (mixed_binary_sum c d hcd)
  have h1 := congrArg Prod.fst hz
  norm_num at h1

/-- The same obstruction in three coordinates uses (1,(1,0)). -/
theorem triple_signs_equal (Q : QuadraticMap ℤ A ModZ) (ha : Q.Anisotropic)
    (c d : Fin 2)
    (h : Realizes Q (fun x : ZMod 2 × (ZMod 2 × ZMod 2) =>
      binaryNorm c x.1 + doubleNorm d x.2)) : c = d := by
  by_contra hcd
  have hn : binaryNorm c 1 + doubleNorm d (1, 0) = 0 := by
    simpa only [doubleNorm, binary_zero, add_zero] using mixed_binary_sum c d hcd
  have hz := realizes_anisotropic Q ha _ h (1, (1, 0)) hn
  have h1 := congrArg Prod.fst hz
  norm_num at h1

end IntegralLattices.ElementaryModels
