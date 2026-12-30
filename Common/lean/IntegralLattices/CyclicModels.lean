import IntegralLattices.CyclicRemainder

/-! Explicit coordinates for the order-four branch. The model values
are functions on standard finite abelian groups; the classification
maps below are linear equivalences preserving every quadratic value. -/

namespace IntegralLattices.CyclicModels

open DiscriminantNorm CyclicSplit CyclicRemainder

variable {A : Type*} [AddCommGroup A]

def generatorHom (n : ℕ) (a : A) (hn : (n : ℤ) • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, hn⟩

theorem generatorHom_intCast (n : ℕ) (a : A) (hn : (n : ℤ) • a = 0) (k : ℤ) :
    generatorHom n a hn (k : ZMod n) = k • a := by
  rw [generatorHom, ZMod.lift_coe]
  rfl

theorem generatorHom_val (n : ℕ) [NeZero n] (a : A) (hn : (n : ℤ) • a = 0)
    (x : ZMod n) : generatorHom n a hn x = (x.val : ℤ) • a := by
  have hx : ((x.val : ℤ) : ZMod n) = x := by simp
  calc generatorHom n a hn x = generatorHom n a hn ((x.val : ℤ) : ZMod n) :=
         congrArg (generatorHom n a hn) hx.symm
       _ = (x.val : ℤ) • a := generatorHom_intCast n a hn x.val

def cyclicNorm (c : Fin 4) (x : ZMod 4) : ModZ :=
  integerClass (((2*(c.val : ℚ)+1)*(x.val : ℚ)^2)/8)

def pairNorm (c : Fin 4) (d : Fin 2) (x : ZMod 4 × ZMod 2) : ModZ :=
  cyclicNorm c x.1 + integerClass (((2*(d.val : ℚ)+1)*(x.2.val : ℚ)^2)/4)

theorem two_element_cover [Finite A] (hc : Nat.card A ≤ 2) (b : A) (hb : b ≠ 0) :
    ∀ x : A, x = 0 ∨ x = b := by
  have hp : 0 < Nat.card A := Nat.card_pos
  have hn : Nat.card A ≠ 1 := by
    intro h
    exact hb ((Nat.card_eq_one_iff_unique.mp h).1.elim b 0)
  have hcard : Nat.card A = 2 := by omega
  obtain ⟨c, _, hu⟩ := (Nat.card_eq_two_iff' (0 : A)).mp hcard
  intro x
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((hu x hx).trans (hu b hb).symm)

theorem binaryHom_injective (b : A) (hb2 : (2 : ℤ) • b = 0) (hb : b ≠ 0) :
    Function.Injective (generatorHom 2 b hb2) := by
  intro x y h
  fin_cases x <;> fin_cases y
  · rfl
  · have h' : (0 : ℤ) • b = (1 : ℤ) • b :=
      ((generatorHom_val 2 b hb2 0).symm.trans h).trans (generatorHom_val 2 b hb2 1)
    exact False.elim (hb (by simpa only [zero_zsmul, one_zsmul] using h'.symm))
  · have h' : (1 : ℤ) • b = (0 : ℤ) • b :=
      ((generatorHom_val 2 b hb2 1).symm.trans h).trans (generatorHom_val 2 b hb2 0)
    exact False.elim (hb (by simpa only [zero_zsmul, one_zsmul] using h'))
  · rfl

theorem binaryHom_surjective [Finite A] (hc : Nat.card A ≤ 2)
    (b : A) (hb2 : (2 : ℤ) • b = 0) (hb : b ≠ 0) :
    Function.Surjective (generatorHom 2 b hb2) := by
  intro x
  rcases two_element_cover hc b hb x with hx | hx
  · refine ⟨0, ?_⟩
    rw [generatorHom_val]
    change (0 : ℤ) • b = x
    rw [zero_zsmul, hx]
  · refine ⟨1, ?_⟩
    rw [generatorHom_val]
    change (1 : ℤ) • b = x
    rw [one_zsmul, hx]

noncomputable def binaryCoordinates [Finite A] (hc : Nat.card A ≤ 2)
    (b : A) (hb2 : (2 : ℤ) • b = 0) (hb : b ≠ 0) : ZMod 2 ≃ₗ[ℤ] A :=
  (AddEquiv.ofBijective (generatorHom 2 b hb2)
    ⟨binaryHom_injective b hb2 hb, binaryHom_surjective hc b hb2 hb⟩).toIntLinearEquiv

theorem binaryCoordinates_apply [Finite A] (hc : Nat.card A ≤ 2)
    (b : A) (hb2 : (2 : ℤ) • b = 0) (hb : b ≠ 0) (x : ZMod 2) :
    binaryCoordinates hc b hb2 hb x = (x.val : ℤ) • b := generatorHom_val 2 b hb2 x

variable (Q : QuadraticMap ℤ A ModZ) (h4 : ∀ x : A, (4 : ℤ) • x = 0)
    (ha : Q.Anisotropic) (a : A) (ha2 : (2 : ℤ) • a ≠ 0)

def cyclicHom : ZMod 4 →+ cyclicPart a :=
  generatorHom 4 ⟨a, Submodule.mem_span_singleton_self a⟩ (Subtype.ext (h4 a))

theorem cyclicHom_apply (x : ZMod 4) :
    (cyclicHom h4 a x : A) = (x.val : ℤ) • a := by
  rw [cyclicHom, generatorHom_val]
  rfl

include ha ha2 in
theorem cyclicHom_injective : Function.Injective (cyclicHom h4 a) := by
  intro x y h
  have hv := congrArg Subtype.val h
  rw [cyclicHom_apply, cyclicHom_apply] at hv
  have hi : (⟨x.val, ZMod.val_lt x⟩ : Fin 4) = ⟨y.val, ZMod.val_lt y⟩ :=
    cyclicResidue_injective Q h4 ha a ha2 (Subtype.ext hv)
  exact ZMod.val_injective 4 (congrArg Fin.val hi)

theorem cyclicHom_surjective : Function.Surjective (cyclicHom h4 a) := by
  intro x
  obtain ⟨i, hi⟩ := cyclicResidue_surjective h4 a x
  refine ⟨i.val, Subtype.ext ?_⟩
  rw [cyclicHom_apply, ZMod.val_natCast_of_lt i.isLt]
  exact congrArg Subtype.val hi

noncomputable def cyclicCoordinates : ZMod 4 ≃ₗ[ℤ] cyclicPart a :=
  (AddEquiv.ofBijective (cyclicHom h4 a)
    ⟨cyclicHom_injective Q h4 ha a ha2, cyclicHom_surjective h4 a⟩).toIntLinearEquiv

theorem cyclicCoordinates_apply (x : ZMod 4) :
    (cyclicCoordinates Q h4 ha a ha2 x : A) = (x.val : ℤ) • a :=
  cyclicHom_apply h4 a x

theorem cyclicCoordinates_norm (c : Fin 4)
    (hc : Q a = integerClass ((2*(c.val : ℚ)+1)/8)) (x : ZMod 4) :
    Q (cyclicCoordinates Q h4 ha a ha2 x : A) = cyclicNorm c x := by
  rw [cyclicCoordinates_apply, Q.map_smul, hc, ← map_smul]
  unfold cyclicNorm
  congr 1
  change (((x.val : ℤ)*(x.val : ℤ) : ℤ) : ℚ)*((2*(c.val : ℚ)+1)/8) =
    ((2*(c.val : ℚ)+1)*(x.val : ℚ)^2)/8
  push_cast
  ring

end IntegralLattices.CyclicModels
