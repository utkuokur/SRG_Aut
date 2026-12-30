import IntegralLattices.DSimpleRoots
import IntegralLattices.PositiveDiagramCover

/-! Reindexing between the three-arm vertex type with two arms of length one
and the `Fin n` indexing of the `D_n` Cartan matrix, in any arm order, and
the invariance of norm-two code counts under such reindexing. -/

namespace IntegralLattices.DThreeArm

open scoped BigOperators
open IntegralGramCoordinates ThreeArmCartan DSimpleRoots

/-! ### Code counts are invariant under reindexing -/

theorem pairing_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix ι ι ℚ)
    (D : Matrix κ κ ℚ) (e : ι ≃ κ) (hC : ∀ i j, C i j = D (e i) (e j)) (x : ι → ℤ) :
    pairing D (x ∘ e.symm) (x ∘ e.symm) = pairing C x x := by
  unfold pairing
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp [hC]

theorem code_card_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix ι ι ℚ)
    (D : Matrix κ κ ℚ) (e : ι ≃ κ) (hC : ∀ i j, C i j = D (e i) (e j)) :
    Nat.card {x : ι → ℤ // pairing C x x = 2} = Nat.card {y : κ → ℤ // pairing D y y = 2} := by
  apply Nat.card_congr
  refine {
    toFun := fun x => ⟨x.val ∘ e.symm, (pairing_reindex C D e hC x.val).trans x.property⟩
    invFun := fun y => ⟨y.val ∘ e, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h := pairing_reindex C D e hC (y.val ∘ e)
    rw [show (y.val ∘ e) ∘ e.symm = y.val from by ext a; simp] at h
    rw [← h]
    exact y.property
  · intro x
    apply Subtype.ext
    ext i
    simp
  · intro y
    apply Subtype.ext
    ext a
    simp

/-! ### Two arms of length one -/

/-- The smaller and the larger of the two arm indices other than `r₀`. -/
def lowIdx : Fin 3 → Fin 3 := ![1, 0, 0]
def highIdx : Fin 3 → Fin 3 := ![2, 2, 1]

theorem lowIdx_ne (r₀ : Fin 3) : lowIdx r₀ ≠ r₀ := by fin_cases r₀ <;> decide
theorem highIdx_ne (r₀ : Fin 3) : highIdx r₀ ≠ r₀ := by fin_cases r₀ <;> decide
theorem lowIdx_ne_highIdx (r₀ : Fin 3) : lowIdx r₀ ≠ highIdx r₀ := by fin_cases r₀ <;> decide
theorem eq_lowIdx_or_highIdx (r₀ r : Fin 3) (h : r ≠ r₀) : r = lowIdx r₀ ∨ r = highIdx r₀ := by
  fin_cases r₀ <;> fin_cases r <;> simp_all [lowIdx, highIdx]

variable (len : Fin 3 → ℕ) (r₀ : Fin 3)

/-- Natural-number position of a vertex in the `D` ordering: the long arm
occupies `0, …, k-1` from its far end, the branch is `k`, the two short arms
are `k+1` and `k+2`. -/
def toNat : Vertex len → ℕ
  | none => len r₀
  | some ⟨r, i⟩ => if r = r₀ then len r₀ - 1 - i.val else if r = lowIdx r₀ then len r₀ + 1
      else len r₀ + 2

theorem toNat_none : toNat len r₀ none = len r₀ := rfl

theorem toNat_some (r : Fin 3) (i : Fin (len r)) :
    toNat len r₀ (some ⟨r, i⟩) = if r = r₀ then len r₀ - 1 - i.val
      else if r = lowIdx r₀ then len r₀ + 1 else len r₀ + 2 := rfl

theorem toNat_lt (x : Vertex len) : toNat len r₀ x < len r₀ + 3 := by
  rcases x with _ | ⟨r, i⟩
  · rw [toNat_none]; omega
  · rw [toNat_some]; split_ifs <;> omega

def toFin (x : Vertex len) : Fin (len r₀ + 3) := ⟨toNat len r₀ x, toNat_lt len r₀ x⟩

variable (hD : ∀ r, r ≠ r₀ → len r = 1) (hk : 0 < len r₀)

include hD in
theorem short_arm_val {r : Fin 3} (hr : r ≠ r₀) (i : Fin (len r)) : i.val = 0 := by
  have h1 := hD r hr
  have h2 := i.isLt
  omega

theorem toFin_val (x : Vertex len) : (toFin len r₀ x).val = toNat len r₀ x := rfl

theorem toNat_short {r : Fin 3} (hr : r ≠ r₀) (i : Fin (len r)) :
    toNat len r₀ (some ⟨r, i⟩) = if r = lowIdx r₀ then len r₀ + 1 else len r₀ + 2 := by
  rw [toNat_some, ite_eq_right hr]

theorem toNat_low (i : Fin (len (lowIdx r₀))) :
    toNat len r₀ (some ⟨lowIdx r₀, i⟩) = len r₀ + 1 := by
  rw [toNat_short len r₀ (lowIdx_ne r₀), ite_eq_left rfl]

theorem toNat_high (i : Fin (len (highIdx r₀))) :
    toNat len r₀ (some ⟨highIdx r₀, i⟩) = len r₀ + 2 := by
  rw [toNat_short len r₀ (highIdx_ne r₀), ite_eq_right (Ne.symm (lowIdx_ne_highIdx r₀))]

include hD in
theorem toFin_injective : Function.Injective (toFin len r₀) := by
  intro x y hxy
  have h : toNat len r₀ x = toNat len r₀ y := congrArg Fin.val hxy
  rcases x with _ | ⟨r, i⟩ <;> rcases y with _ | ⟨s, j⟩
  · rfl
  · exfalso
    have hj := j.isLt
    by_cases hs : r₀ = s
    · subst hs
      rw [toNat_none, toNat_some, ite_eq_left rfl] at h
      omega
    · rw [toNat_none, toNat_short len r₀ (Ne.symm hs)] at h
      split_ifs at h <;> omega
  · exfalso
    have hi := i.isLt
    by_cases hr : r₀ = r
    · subst hr
      rw [toNat_none, toNat_some, ite_eq_left rfl] at h
      omega
    · rw [toNat_none, toNat_short len r₀ (Ne.symm hr)] at h
      split_ifs at h <;> omega
  · by_cases hr : r = r₀ <;> by_cases hs : s = r₀
    · subst hr
      subst hs
      rw [toNat_some, toNat_some, ite_eq_left rfl, ite_eq_left rfl] at h
      have hi := i.isLt
      have hj := j.isLt
      have : i = j := Fin.ext (by omega)
      rw [this]
    · exfalso
      rw [toNat_some, toNat_some, ite_eq_left hr, ite_eq_right hs] at h
      split_ifs at h <;> omega
    · exfalso
      rw [toNat_some, toNat_some, ite_eq_right hr, ite_eq_left hs] at h
      split_ifs at h <;> omega
    · have hi := short_arm_val len r₀ hD hr i
      have hj := short_arm_val len r₀ hD hs j
      rcases eq_lowIdx_or_highIdx r₀ r hr with h1 | h1 <;>
        rcases eq_lowIdx_or_highIdx r₀ s hs with h2 | h2
      · subst h1; subst h2
        have : i = j := Fin.ext (by omega)
        rw [this]
      · exfalso
        subst h1; subst h2
        rw [toNat_low, toNat_high] at h
        omega
      · exfalso
        subst h1; subst h2
        rw [toNat_low, toNat_high] at h
        omega
      · subst h1; subst h2
        have : i = j := Fin.ext (by omega)
        rw [this]

include hD in
theorem toFin_surjective : Function.Surjective (toFin len r₀) := by
  intro j
  have hj := j.isLt
  by_cases h1 : j.val < len r₀
  · refine ⟨some ⟨r₀, ⟨len r₀ - 1 - j.val, by omega⟩⟩, Fin.ext ?_⟩
    rw [toFin_val, toNat_some, ite_eq_left rfl, Fin.val_mk]
    omega
  by_cases h2 : j.val = len r₀
  · exact ⟨none, Fin.ext h2.symm⟩
  by_cases h3 : j.val = len r₀ + 1
  · refine ⟨some ⟨lowIdx r₀, ⟨0, by rw [hD _ (lowIdx_ne r₀)]; omega⟩⟩, Fin.ext ?_⟩
    rw [toFin_val, toNat_low]
    omega
  · refine ⟨some ⟨highIdx r₀, ⟨0, by rw [hD _ (highIdx_ne r₀)]; omega⟩⟩, Fin.ext ?_⟩
    rw [toFin_val, toNat_high]
    omega

/-- The vertex equivalence for two arms of length one. -/
noncomputable def vertexEquiv : Vertex len ≃ Fin (len r₀ + 3) :=
  Equiv.ofBijective (toFin len r₀) ⟨toFin_injective len r₀ hD, toFin_surjective len r₀ hD⟩

theorem matrix_none_some (r : Fin 3) (i : Fin (len r)) :
    matrix len none (some ⟨r, i⟩) = if i.val = 0 then -1 else 0 := rfl

theorem matrix_some_none (r : Fin 3) (i : Fin (len r)) :
    matrix len (some ⟨r, i⟩) none = if i.val = 0 then -1 else 0 := rfl

include hD hk in
/-- The three-arm Cartan matrix is the `D_n` Cartan matrix in these coordinates. -/
theorem matrix_eq_dCartan (x y : Vertex len) :
    matrix len x y = dCartan (len r₀ + 3) (toFin len r₀ x) (toFin len r₀ y) := by
  rcases x with _ | ⟨r, i⟩ <;> rcases y with _ | ⟨s, j⟩
  · simp [matrix, dCartan]
  · have hj := j.isLt
    rw [matrix_none_some]
    by_cases hs : r₀ = s
    · subst hs
      simp only [dCartan, dAdj, Fin.ext_iff, true_and, toFin_val, toNat_none, toNat_some]
      split_ifs <;> first | omega | norm_num
    · have h0 := short_arm_val len r₀ hD (Ne.symm hs) j
      simp only [dCartan, dAdj, Fin.ext_iff, true_and, toFin_val, toNat_none,
        toNat_short len r₀ (Ne.symm hs)]
      split_ifs <;> first | omega | norm_num
  · have hi := i.isLt
    rw [matrix_some_none]
    by_cases hr : r₀ = r
    · subst hr
      simp only [dCartan, dAdj, Fin.ext_iff, true_and, toFin_val, toNat_none, toNat_some]
      split_ifs <;> first | omega | norm_num
    · have h0 := short_arm_val len r₀ hD (Ne.symm hr) i
      simp only [dCartan, dAdj, Fin.ext_iff, true_and, toFin_val, toNat_none,
        toNat_short len r₀ (Ne.symm hr)]
      split_ifs <;> first | omega | norm_num
  · have hi := i.isLt
    have hj := j.isLt
    by_cases hrs : r = s
    · subst hrs
      rw [matrix_same_arm, PathCartanHarmonic.pathCartan]
      by_cases hr : r₀ = r
      · subst hr
        simp only [dCartan, dAdj, Fin.ext_iff, toFin_val, toNat_some]
        split_ifs <;> first | omega | norm_num
      · have h0 := short_arm_val len r₀ hD (Ne.symm hr) i
        have h0' := short_arm_val len r₀ hD (Ne.symm hr) j
        simp only [dCartan, dAdj, Fin.ext_iff, toFin_val, toNat_short len r₀ (Ne.symm hr)]
        split_ifs <;> first | omega | norm_num
    · rw [matrix_different_arm len hrs]
      by_cases hr : r₀ = r <;> by_cases hs : r₀ = s
      · exact absurd (hr.symm.trans hs) hrs
      · subst hr
        have h0 := short_arm_val len r₀ hD (Ne.symm hs) j
        simp only [dCartan, dAdj, Fin.ext_iff, toFin_val, toNat_some,
          toNat_short len r₀ (Ne.symm hs)]
        split_ifs <;> first | omega | norm_num
      · subst hs
        have h0 := short_arm_val len r₀ hD (Ne.symm hr) i
        simp only [dCartan, dAdj, Fin.ext_iff, toFin_val, toNat_some,
          toNat_short len r₀ (Ne.symm hr)]
        split_ifs <;> first | omega | norm_num
      · have h0 := short_arm_val len r₀ hD (Ne.symm hr) i
        have h0' := short_arm_val len r₀ hD (Ne.symm hs) j
        rcases eq_lowIdx_or_highIdx r₀ r (Ne.symm hr) with h1 | h1 <;>
          rcases eq_lowIdx_or_highIdx r₀ s (Ne.symm hs) with h2 | h2
        · exact absurd (h1.trans h2.symm) hrs
        · subst h1; subst h2
          simp only [dCartan, dAdj, Fin.ext_iff, true_and, and_true, toFin_val, toNat_low, toNat_high]
          split_ifs <;> first | omega | norm_num
        · subst h1; subst h2
          simp only [dCartan, dAdj, Fin.ext_iff, true_and, and_true, toFin_val, toNat_low, toNat_high]
          split_ifs <;> first | omega | norm_num
        · exact absurd (h1.trans h2.symm) hrs

include hD hk in
/-- Norm-two codes of the three-arm matrix with two short arms are counted by
the `D_n` Cartan matrix, `n = k + 3`. -/
theorem code_card_eq_dCartan :
    Nat.card {x : Vertex len → ℤ // pairing (matrix len) x x = 2} =
      Nat.card {y : Fin (len r₀ + 3) → ℤ // pairing (dCartan (len r₀ + 3)) y y = 2} :=
  code_card_reindex _ _ (vertexEquiv len r₀ hD) (matrix_eq_dCartan len r₀ hD hk)

/-! ### The allowed arm lists split into the `D` shape and the three exceptional shapes -/

/-- Two arms of length one: the `D_{k+3}` diagram, `k` the remaining length. -/
def DShape (len : Fin 3 → ℕ) : Prop := ∃ r₀ : Fin 3, ∀ r, r ≠ r₀ → len r = 1

/-- Arms `1, 2, c` with `c ∈ {2, 3, 4}`: the `E_6, E_7, E_8` diagrams. -/
def EShape (len : Fin 3 → ℕ) : Prop :=
  ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ len a = 1 ∧ len b = 2 ∧
    (len c = 2 ∨ len c = 3 ∨ len c = 4)

theorem dShape_of_two_ones (len : Fin 3 → ℕ) (a b : Fin 3) (hab : a ≠ b)
    (ha : len a = 1) (hb : len b = 1) : DShape len := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, fun r hr => by fin_cases r <;> simp_all⟩
  · exact ⟨1, fun r hr => by fin_cases r <;> simp_all⟩
  · exact ⟨2, fun r hr => by fin_cases r <;> simp_all⟩
  · exact absurd rfl hab
  · exact ⟨0, fun r hr => by fin_cases r <;> simp_all⟩
  · exact ⟨1, fun r hr => by fin_cases r <;> simp_all⟩
  · exact ⟨0, fun r hr => by fin_cases r <;> simp_all⟩
  · exact absurd rfl hab

theorem allowed_cases {a b c : ℕ} (h : ThreeArmLengths.Allowed a b c) :
    (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2 ∧ (c = 2 ∨ c = 3 ∨ c = 4)) := by
  unfold ThreeArmLengths.Allowed at h
  rcases h with ⟨ha, hb | ⟨hb, hc⟩⟩
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb, hc⟩

/-- Every allowed unordered arm list is a `D` shape or an `E` shape. -/
theorem allowedUnordered_shape (len : Fin 3 → ℕ)
    (h : PositiveDiagramCover.AllowedUnordered (len 0) (len 1) (len 2)) :
    DShape len ∨ EShape len := by
  unfold PositiveDiagramCover.AllowedUnordered at h
  rcases h with h | h | h | h | h | h <;> rcases allowed_cases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (dShape_of_two_ones len 0 1 (by decide) h1 h2)
  · exact Or.inr ⟨0, 1, 2, by decide, by decide, by decide, h1, h2, h3⟩
  · exact Or.inl (dShape_of_two_ones len 0 2 (by decide) h1 h2)
  · exact Or.inr ⟨0, 2, 1, by decide, by decide, by decide, h1, h2, h3⟩
  · exact Or.inl (dShape_of_two_ones len 1 0 (by decide) h1 h2)
  · exact Or.inr ⟨1, 0, 2, by decide, by decide, by decide, h1, h2, h3⟩
  · exact Or.inl (dShape_of_two_ones len 1 2 (by decide) h1 h2)
  · exact Or.inr ⟨1, 2, 0, by decide, by decide, by decide, h1, h2, h3⟩
  · exact Or.inl (dShape_of_two_ones len 2 0 (by decide) h1 h2)
  · exact Or.inr ⟨2, 0, 1, by decide, by decide, by decide, h1, h2, h3⟩
  · exact Or.inl (dShape_of_two_ones len 2 1 (by decide) h1 h2)
  · exact Or.inr ⟨2, 1, 0, by decide, by decide, by decide, h1, h2, h3⟩

end IntegralLattices.DThreeArm
