import IntegralLattices.E8Lattice
import IntegralLattices.ThreeArmRestriction

/-! Root counts of `E7` and `E6` from the `E8` lattice. The coweights
`omega7 = e_6 + e_7` and `omega6 = e_5 + e_6 + 2 e_7` pair to `1` with the
last, respectively the second-to-last, simple root of the long arm and to
`0` with all other simple roots, so a coordinate vector vanishes at those
vertices exactly when its root is orthogonal to the coweights. The
orthogonal roots are counted through the integer/sign decomposition of the
`E8` roots: `62 + 64 = 126` for `E7` and `40 + 32 = 72` for `E6`. -/

namespace IntegralLattices.ExceptionalRootCount

open RootLatticeD E8Lattice ThreeArmCartan IntegralGramCoordinates ThreeArmRestrict
open IntegerSphereTwo
open scoped BigOperators

/-! ### The coweights -/

/-- The coweight dual to the last vertex of the long arm. -/
def omega7 : E 8 := e 6 + e 7

/-- The coweight dual to the second-to-last vertex of the long arm. -/
def omega6 : E 8 := e 5 + e 6 + (2 : ℚ) • e 7

theorem dotForm_omega7 (x : E 8) : dotForm 8 x omega7 = x 6 + x 7 := by
  simp [omega7, dotForm_e_right]

theorem dotForm_omega6 (x : E 8) : dotForm 8 x omega6 = x 5 + x 6 + 2 * x 7 := by
  simp [omega6, dotForm_e_right]

theorem last_three : last 3 = some ⟨2, ⟨3, by decide⟩⟩ := rfl

theorem incl_last_two : incl 3 (last 2) = some ⟨2, ⟨2, by decide⟩⟩ := rfl

theorem dotForm_simple_omega7 (v : Vertex ![1, 2, 4]) :
    dotForm 8 (e8Simple v) omega7 = if v = last 3 then 1 else 0 := by
  rcases vertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [↓e8Simple_none, ↓e8Simple_arm0, ↓e8Simple_arm1_zero, ↓e8Simple_arm1_one,
      ↓e8Simple_arm2_zero, ↓e8Simple_arm2_one, ↓e8Simple_arm2_two, ↓e8Simple_arm2_three] <;>
    simp [dotForm_omega7, e_apply, alpha_apply, last_three, neg_div, one_div] <;> decide

theorem dotForm_simple_omega6 (v : Vertex ![1, 2, 4]) :
    dotForm 8 (e8Simple v) omega6 = if v = incl 3 (last 2) then 1 else 0 := by
  rcases vertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [↓e8Simple_none, ↓e8Simple_arm0, ↓e8Simple_arm1_zero, ↓e8Simple_arm1_one,
      ↓e8Simple_arm2_zero, ↓e8Simple_arm2_one, ↓e8Simple_arm2_two, ↓e8Simple_arm2_three] <;>
    simp [dotForm_omega6, e_apply, alpha_apply, incl_last_two] <;> decide

theorem coord_last (x : Vertex ![1, 2, 4] → ℤ) :
    dotForm 8 (e8Coordinates x : E 8) omega7 = (x (last 3) : ℚ) := by
  rw [e8Coordinates_apply, map_sum, LinearMap.sum_apply]
  simp only [map_zsmul, LinearMap.smul_apply, dotForm_simple_omega7]
  simp only [zsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem coord_prev (x : Vertex ![1, 2, 4] → ℤ) :
    dotForm 8 (e8Coordinates x : E 8) omega6 = (x (incl 3 (last 2)) : ℚ) := by
  rw [e8Coordinates_apply, map_sum, LinearMap.sum_apply]
  simp only [map_zsmul, LinearMap.smul_apply, dotForm_simple_omega6]
  simp only [zsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-! ### Codes and roots -/

/-- The norm-two coordinate vectors of the `E8` Cartan matrix. -/
abbrev CodeE8 := {x : Vertex ![1, 2, 4] → ℤ // pairing (matrix ![1, 2, 4]) x x = 2}

/-- The concrete code/root bijection of `E8`, through the simple-root coordinates. -/
noncomputable def e8CodeEquiv : CodeE8 ≃ Root8 where
  toFun x := ⟨(e8Coordinates x.val : E 8), (e8Coordinates x.val).property,
    (e8Coordinates_pairing x.val x.val).trans x.property⟩
  invFun r := ⟨e8Coordinates.symm ⟨r.val, r.property.1⟩, by
    rw [← e8Coordinates_pairing, e8Coordinates.apply_symm_apply]
    exact r.property.2⟩
  left_inv x := Subtype.ext (e8Coordinates.symm_apply_apply x.val)
  right_inv r := by
    apply Subtype.ext
    show (e8Coordinates (e8Coordinates.symm ⟨r.val, r.property.1⟩) : E 8) = r.val
    rw [e8Coordinates.apply_symm_apply]

theorem e8CodeEquiv_apply_val (x : CodeE8) :
    (e8CodeEquiv x).val = (e8Coordinates x.val : E 8) := rfl

theorem e8CodeEquiv_omega7 (x : CodeE8) :
    dotForm 8 (e8CodeEquiv x).val omega7 = 0 ↔ x.val (last 3) = 0 := by
  rw [e8CodeEquiv_apply_val, coord_last, Int.cast_eq_zero]

theorem e8CodeEquiv_omega6 (x : CodeE8) :
    dotForm 8 (e8CodeEquiv x).val omega6 = 0 ↔ x.val (incl 3 (last 2)) = 0 := by
  rw [e8CodeEquiv_apply_val, coord_prev, Int.cast_eq_zero]

/-- Codes vanishing at the last vertex are the roots orthogonal to `omega7`. -/
noncomputable def orthCodesE7Equiv :
    {y : Vertex ![1, 2, 4] → ℤ // pairing (matrix ![1, 2, 4]) y y = 2 ∧ y (last 3) = 0} ≃
      {r : Root8 // dotForm 8 r.val omega7 = 0} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (e8CodeEquiv.subtypeEquiv fun x => (e8CodeEquiv_omega7 x).symm)

/-- Codes vanishing at the last two vertices of the long arm are the roots
orthogonal to both coweights. -/
noncomputable def orthCodesE6Equiv :
    {y : Vertex ![1, 2, 4] → ℤ // pairing (matrix ![1, 2, 4]) y y = 2 ∧
      y (last 3) = 0 ∧ y (incl 3 (last 2)) = 0} ≃
      {r : Root8 // dotForm 8 r.val omega7 = 0 ∧ dotForm 8 r.val omega6 = 0} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (e8CodeEquiv.subtypeEquiv fun x =>
      and_congr (e8CodeEquiv_omega7 x).symm (e8CodeEquiv_omega6 x).symm)

/-- A code of `![1, 2, 2]` extends by zero to a code of `![1, 2, 4]` vanishing
at the last two vertices of the long arm. -/
noncomputable def restrictTwiceEquiv :
    {x : Vertex ![1, 2, 2] → ℤ // pairing (matrix ![1, 2, 2]) x x = 2} ≃
      {y : Vertex ![1, 2, 4] → ℤ // pairing (matrix ![1, 2, 4]) y y = 2 ∧
        y (last 3) = 0 ∧ y (incl 3 (last 2)) = 0} :=
  (restrictEquiv 2).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
      ((restrictEquiv 3).subtypeEquiv fun x => by
        rw [restrictEquiv_apply_val, extendZero_incl]).trans <|
        (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
          (Equiv.subtypeEquivRight fun y => and_assoc)

/-- The codes of `E7` as roots of `E8` orthogonal to `omega7`. -/
noncomputable def codesE7Equiv :
    {x : Vertex ![1, 2, 3] → ℤ // pairing (matrix ![1, 2, 3]) x x = 2} ≃
      {r : Root8 // dotForm 8 r.val omega7 = 0} :=
  (restrictEquiv 3).trans orthCodesE7Equiv

/-- The codes of `E6` as roots of `E8` orthogonal to both coweights. -/
noncomputable def codesE6Equiv :
    {x : Vertex ![1, 2, 2] → ℤ // pairing (matrix ![1, 2, 2]) x x = 2} ≃
      {r : Root8 // dotForm 8 r.val omega7 = 0 ∧ dotForm 8 r.val omega6 = 0} :=
  restrictTwiceEquiv.trans orthCodesE6Equiv

/-! ### Norm-two integer vectors supported on an initial segment -/

variable {n m : ℕ}

/-- Extension by zero from `Fin n` to `Fin m`. -/
def extZero (m : ℕ) (y : Fin n → ℤ) : Fin m → ℤ :=
  fun i => if hi : i.val < n then y ⟨i.val, hi⟩ else 0

theorem extZero_castLE (h : n ≤ m) (y : Fin n → ℤ) (j : Fin n) :
    extZero m y (Fin.castLE h j) = y j := by
  simp [extZero]

theorem extZero_of_le (y : Fin n → ℤ) (i : Fin m) (hi : n ≤ i.val) :
    extZero m y i = 0 := by
  simp [extZero, not_lt.mpr hi]

theorem extZero_restrict (h : n ≤ m) (y : Fin m → ℤ)
    (hy : ∀ i : Fin m, n ≤ i.val → y i = 0) : extZero m (y ∘ Fin.castLE h) = y := by
  funext i
  by_cases hi : i.val < n
  · simp [extZero, hi]
  · rw [extZero_of_le _ i (not_lt.mp hi), hy i (not_lt.mp hi)]

theorem extZero_norm (h : n ≤ m) (y : Fin n → ℤ) :
    ∑ i, extZero m y i ^ 2 = ∑ j, y j ^ 2 := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    have hle : n ≤ i.val := by
      by_contra hlt
      exact hi ⟨⟨i.val, not_le.mp hlt⟩, Fin.ext rfl⟩
    simp [extZero_of_le y i hle]
  · intro j
    simp [extZero_castLE h]

/-- Norm-two vectors on `Fin n` are the norm-two vectors on `Fin m` vanishing
from coordinate `n` on. -/
def extZeroEquiv (h : n ≤ m) :
    Sphere (Fin n) ≃ {y : Sphere (Fin m) // ∀ i : Fin m, n ≤ i.val → y.val i = 0} where
  toFun y := ⟨⟨extZero m y.val, by rw [extZero_norm h]; exact y.property⟩,
    fun i hi => extZero_of_le y.val i hi⟩
  invFun y := ⟨y.val.val ∘ Fin.castLE h, by
    have hn := y.val.property
    rw [← extZero_restrict h y.val.val y.property, extZero_norm h] at hn
    exact hn⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    exact extZero_castLE h y.val j
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact extZero_restrict h y.val.val y.property

theorem card_sphere_vanishing (h : n ≤ m) :
    Nat.card {y : Sphere (Fin m) // ∀ i : Fin m, n ≤ i.val → y.val i = 0} =
      2 * n * (n - 1) := by
  rw [← Nat.card_congr (extZeroEquiv h), sphere_fin_card]

/-- A norm-two vector with two nonzero coordinates vanishes elsewhere. -/
theorem eq_zero_of_two_ne {ι : Type*} [Fintype ι] (y : ι → ℤ)
    (hn : ∑ i, y i ^ 2 = 2) {a b : ι} (hab : a ≠ b) (ha : y a ≠ 0) (hb : y b ≠ 0)
    {i : ι} (hia : i ≠ a) (hib : i ≠ b) : y i = 0 := by
  classical
  have hsub : ({a, b} : Finset ι) ⊆ IntegerSphereTwo.support y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (le_of_eq (by rw [support_card y hn, Finset.card_pair hab]))
  by_contra h
  have hmem : i ∈ IntegerSphereTwo.support y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [← heq] at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · exact hia h
  · exact hib (Finset.mem_singleton.mp h)

/-! ### The integer roots orthogonal to the coweights -/

theorem orth7_vanish_iff (y : Fin 8 → ℤ) :
    (y 6 + y 7 = 0 ∧ y 7 = 0) ↔ ∀ i : Fin 8, 6 ≤ i.val → y i = 0 := by
  constructor
  · rintro ⟨h67, h7⟩ i hi
    have h6 : y 6 = 0 := by omega
    fin_cases i <;> first | exact absurd hi (by decide) | exact h6 | exact h7
  · intro h
    have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    omega

theorem orth76_vanish_iff (y : Fin 8 → ℤ) (hn : ∑ i, y i ^ 2 = 2) :
    (y 6 + y 7 = 0 ∧ y 5 + y 6 + 2 * y 7 = 0) ↔ ∀ i : Fin 8, 5 ≤ i.val → y i = 0 := by
  constructor
  · rintro ⟨h67, h567⟩
    have h7 : y 7 = 0 := by
      by_contra h7
      have h6 : y 6 ≠ 0 := by omega
      have h5 := eq_zero_of_two_ne y hn (by decide : (6 : Fin 8) ≠ 7) h6 h7
        (by decide : (5 : Fin 8) ≠ 6) (by decide : (5 : Fin 8) ≠ 7)
      omega
    have h6 : y 6 = 0 := by omega
    have h5 : y 5 = 0 := by omega
    intro i hi
    fin_cases i <;> first | exact absurd hi (by decide) | exact h5 | exact h6 | exact h7
  · intro h
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    omega

/-- The two norm-two vectors `±(e_7 - e_6)`. -/
def pairVec (b : Bool) : Fin 8 → ℤ :=
  fun i => if i = 7 then IntegerSphereTwo.sign b else if i = 6 then -IntegerSphereTwo.sign b else 0

theorem pairVec_seven (b : Bool) : pairVec b 7 = IntegerSphereTwo.sign b := by simp [pairVec]

theorem pairVec_six (b : Bool) : pairVec b 6 = -IntegerSphereTwo.sign b := by simp [pairVec]

theorem pairVec_norm (b : Bool) : ∑ i, pairVec b i ^ 2 = 2 := by
  simp [Fin.sum_univ_eight, pairVec, sign_sq]

/-- The integer roots orthogonal to `omega7` with a nonzero last coordinate. -/
def pairEquiv : Bool ≃ {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0 ∧ ¬ y.val 7 = 0} where
  toFun b := ⟨⟨pairVec b, pairVec_norm b⟩, by simp [pairVec_six, pairVec_seven, sign_ne_zero]⟩
  invFun y := decide (y.val.val 7 = -1)
  left_inv b := by
    show decide (pairVec b 7 = -1) = b
    rw [pairVec_seven]
    cases b <;> simp [IntegerSphereTwo.sign]
  right_inv y := by
    obtain ⟨⟨y, hn⟩, h67, h7⟩ := y
    change y 6 + y 7 = 0 at h67
    change ¬ y 7 = 0 at h7
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change pairVec (decide (y 7 = -1)) i = y i
    have h6 : y 6 ≠ 0 := fun h => h7 (by omega)
    have h7v : IntegerSphereTwo.sign (decide (y 7 = -1)) = y 7 := by
      rcases IntegerNormTwo.coordinate_bound y hn 7 with h | h | h
      · simp [h, IntegerSphereTwo.sign]
      · exact absurd h h7
      · simp [h, IntegerSphereTwo.sign]
    by_cases hi7 : i = 7
    · subst hi7
      rw [pairVec_seven, h7v]
    · by_cases hi6 : i = 6
      · subst hi6
        rw [pairVec_six, h7v]
        omega
      · rw [eq_zero_of_two_ne y hn (by decide) h6 h7 hi6 hi7]
        simp [pairVec, hi6, hi7]

theorem sphere_orth7_card : Nat.card {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0} = 62 := by
  classical
  have : Finite (Sphere (Fin 8)) := sphere_finite
  have e : {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0} ≃
      {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0 ∧ y.val 7 = 0} ⊕
        {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0 ∧ ¬ y.val 7 = 0} :=
    (Equiv.sumCompl fun y : {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0} =>
      y.val.val 7 = 0).symm.trans
      (Equiv.sumCongr
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun y : Sphere (Fin 8) => y.val 6 + y.val 7 = 0) (fun y => y.val 7 = 0))
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun y : Sphere (Fin 8) => y.val 6 + y.val 7 = 0) (fun y => ¬ y.val 7 = 0)))
  have h1 : Nat.card {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0 ∧ y.val 7 = 0} = 60 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun y : Sphere (Fin 8) => orth7_vanish_iff y.val),
      card_sphere_vanishing (by norm_num : 6 ≤ 8)]
  have h2 : Nat.card {y : Sphere (Fin 8) // y.val 6 + y.val 7 = 0 ∧ ¬ y.val 7 = 0} = 2 := by
    rw [← Nat.card_congr pairEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr e, Nat.card_sum, h1, h2]

theorem sphere_orth76_card :
    Nat.card {y : Sphere (Fin 8) //
      y.val 6 + y.val 7 = 0 ∧ y.val 5 + y.val 6 + 2 * y.val 7 = 0} = 40 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      fun y : Sphere (Fin 8) => orth76_vanish_iff y.val y.property),
    card_sphere_vanishing (by norm_num : 5 ≤ 8)]

/-! ### Halving sign vectors by a flip -/

/-- Flip the sign at coordinate `j`. -/
def flipAt (j : Fin n) (s : Fin n → Bool) : Fin n → Bool := Function.update s j (!s j)

theorem flipAt_self (j : Fin n) (s : Fin n → Bool) : flipAt j s j = !s j := by
  simp [flipAt]

theorem flipAt_of_ne (j : Fin n) (s : Fin n → Bool) (i : Fin n) (h : i ≠ j) :
    flipAt j s i = s i :=
  Function.update_of_ne h _ _

theorem flipAt_flipAt (j : Fin n) (s : Fin n → Bool) : flipAt j (flipAt j s) = s := by
  funext i
  by_cases h : i = j
  · subst h
    simp [flipAt]
  · rw [flipAt_of_ne j _ i h, flipAt_of_ne j s i h]

theorem card_filter_erase (j : Fin n) (s : Fin n → Bool) :
    (Finset.univ.filter (fun i => s i)).card =
      (if s j then 1 else 0) + ∑ i ∈ Finset.univ.erase j, if s i then 1 else 0 := by
  rw [Finset.card_filter]
  exact (Finset.add_sum_erase Finset.univ (fun i => if s i then 1 else 0)
    (Finset.mem_univ j)).symm

theorem even_flipAt_iff (j : Fin n) (s : Fin n → Bool) :
    Even (Finset.univ.filter (fun i => flipAt j s i)).card ↔
      ¬ Even (Finset.univ.filter (fun i => s i)).card := by
  rw [card_filter_erase j (flipAt j s), card_filter_erase j s, flipAt_self]
  have hR : ∑ i ∈ Finset.univ.erase j, (if flipAt j s i then 1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if s i then 1 else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [flipAt_of_ne j s i (Finset.ne_of_mem_erase hi)]
  rw [hR, Nat.even_iff, Nat.even_iff]
  cases s j <;> simp <;> omega

/-- A flip preserving `Q` and negating `P` halves the count. -/
theorem card_flip_half (Q P : (Fin n → Bool) → Prop) (j : Fin n)
    (hQ : ∀ s, Q (flipAt j s) ↔ Q s) (hP : ∀ s, P (flipAt j s) ↔ ¬ P s) :
    Nat.card {s // Q s} = 2 * Nat.card {s // Q s ∧ P s} := by
  classical
  have e1 : {s // Q s} ≃ {s // Q s ∧ P s} ⊕ {s // Q s ∧ ¬ P s} :=
    (Equiv.sumCompl fun s : {s // Q s} => P s.val).symm.trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter Q P)
        (Equiv.subtypeSubtypeEquivSubtypeInter Q fun s => ¬ P s))
  have e2 : {s // Q s ∧ P s} ≃ {s // Q s ∧ ¬ P s} :=
    { toFun := fun s => ⟨flipAt j s.val, (hQ s.val).mpr s.property.1,
        fun h => (hP s.val).mp h s.property.2⟩
      invFun := fun s => ⟨flipAt j s.val, (hQ s.val).mpr s.property.1,
        (hP s.val).mpr s.property.2⟩
      left_inv := fun s => Subtype.ext (flipAt_flipAt j s.val)
      right_inv := fun s => Subtype.ext (flipAt_flipAt j s.val) }
  rw [Nat.card_congr e1, Nat.card_sum, ← Nat.card_congr e2, two_mul]

theorem card_signs_true : Nat.card (Subtype fun _ : Fin 8 → Bool => True) = 256 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card]
  simp

theorem card_signs_ne : Nat.card {s : Fin 8 → Bool // s 6 ≠ s 7} = 128 := by
  have h := card_flip_half (n := 8) (fun _ => True) (fun s => s 6 ≠ s 7) 7 (fun _ => Iff.rfl)
    fun s => by
      rw [flipAt_self, flipAt_of_ne 7 s 6 (by decide)]
      cases s 6 <;> cases s 7 <;> simp
  rw [card_signs_true,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.of_eq (true_and _))] at h
  omega

theorem card_signs_ne_even :
    Nat.card {s : Fin 8 → Bool //
      s 6 ≠ s 7 ∧ Even (Finset.univ.filter (fun i => s i)).card} = 64 := by
  have h := card_flip_half (n := 8) (fun s => s 6 ≠ s 7)
    (fun s => Even (Finset.univ.filter (fun i => s i)).card) 0
    (fun s => by
      rw [flipAt_of_ne 0 s 6 (by decide), flipAt_of_ne 0 s 7 (by decide)])
    (even_flipAt_iff 0)
  rw [card_signs_ne] at h
  omega

theorem card_signs_ne_eq : Nat.card {s : Fin 8 → Bool // s 6 ≠ s 7 ∧ s 5 = s 6} = 64 := by
  have h := card_flip_half (n := 8) (fun s => s 6 ≠ s 7) (fun s => s 5 = s 6) 5
    (fun s => by
      rw [flipAt_of_ne 5 s 6 (by decide), flipAt_of_ne 5 s 7 (by decide)])
    fun s => by
      rw [flipAt_self, flipAt_of_ne 5 s 6 (by decide)]
      cases s 5 <;> cases s 6 <;> simp
  rw [card_signs_ne] at h
  omega

theorem card_signs_ne_eq_even :
    Nat.card {s : Fin 8 → Bool //
      (s 6 ≠ s 7 ∧ s 5 = s 6) ∧ Even (Finset.univ.filter (fun i => s i)).card} = 32 := by
  have h := card_flip_half (n := 8) (fun s => s 6 ≠ s 7 ∧ s 5 = s 6)
    (fun s => Even (Finset.univ.filter (fun i => s i)).card) 0
    (fun s => by
      rw [flipAt_of_ne 0 s 5 (by decide), flipAt_of_ne 0 s 6 (by decide),
        flipAt_of_ne 0 s 7 (by decide)])
    (even_flipAt_iff 0)
  rw [card_signs_ne_eq] at h
  omega

theorem signs_orth7_card : Nat.card {s : EvenSigns // s.val 6 ≠ s.val 7} = 64 := by
  have e : {s : EvenSigns // s.val 6 ≠ s.val 7} ≃
      {s : Fin 8 → Bool // s 6 ≠ s 7 ∧ Even (Finset.univ.filter (fun i => s i)).card} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun s : Fin 8 → Bool => Even (Finset.univ.filter (fun i => s i)).card)
      (fun s => s 6 ≠ s 7)).trans (Equiv.subtypeEquivRight fun _ => and_comm)
  rw [Nat.card_congr e, card_signs_ne_even]

theorem signs_orth76_card :
    Nat.card {s : EvenSigns // s.val 6 ≠ s.val 7 ∧ s.val 5 = s.val 6} = 32 := by
  have e : {s : EvenSigns // s.val 6 ≠ s.val 7 ∧ s.val 5 = s.val 6} ≃
      {s : Fin 8 → Bool //
        (s 6 ≠ s 7 ∧ s 5 = s 6) ∧ Even (Finset.univ.filter (fun i => s i)).card} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun s : Fin 8 → Bool => Even (Finset.univ.filter (fun i => s i)).card)
      (fun s => s 6 ≠ s 7 ∧ s 5 = s 6)).trans (Equiv.subtypeEquivRight fun _ => and_comm)
  rw [Nat.card_congr e, card_signs_ne_eq_even]

/-! ### Roots orthogonal to the coweights -/

/-- Orthogonality to `omega7` on the two root types. -/
def orth7Cond : Sphere (Fin 8) ⊕ EvenSigns → Prop :=
  Sum.elim (fun y => y.val 6 + y.val 7 = 0) (fun s => s.val 6 ≠ s.val 7)

/-- Orthogonality to both coweights on the two root types. -/
def orth76Cond : Sphere (Fin 8) ⊕ EvenSigns → Prop :=
  Sum.elim (fun y => y.val 6 + y.val 7 = 0 ∧ y.val 5 + y.val 6 + 2 * y.val 7 = 0)
    (fun s => s.val 6 ≠ s.val 7 ∧ s.val 5 = s.val 6)

theorem orth7_iff (r : Root8) : dotForm 8 r.val omega7 = 0 ↔ orth7Cond (e8RootEquiv r) := by
  obtain ⟨x, rfl⟩ := e8RootEquiv.symm.surjective r
  rw [Equiv.apply_symm_apply]
  rcases x with y | s
  · rw [e8RootEquiv_symm_inl, dotForm_omega7]
    dsimp only [orth7Cond, Sum.elim_inl]
    norm_cast
  · rw [e8RootEquiv_symm_inr, dotForm_omega7]
    dsimp only [orth7Cond, Sum.elim_inr]
    cases s.val 6 <;> cases s.val 7 <;> norm_num

theorem orth76_iff (r : Root8) :
    (dotForm 8 r.val omega7 = 0 ∧ dotForm 8 r.val omega6 = 0) ↔
      orth76Cond (e8RootEquiv r) := by
  obtain ⟨x, rfl⟩ := e8RootEquiv.symm.surjective r
  rw [Equiv.apply_symm_apply]
  rcases x with y | s
  · rw [e8RootEquiv_symm_inl, dotForm_omega7, dotForm_omega6]
    dsimp only [orth76Cond, Sum.elim_inl]
    norm_cast
  · rw [e8RootEquiv_symm_inr, dotForm_omega7, dotForm_omega6]
    dsimp only [orth76Cond, Sum.elim_inr]
    cases s.val 5 <;> cases s.val 6 <;> cases s.val 7 <;> norm_num

/-- The `E8` roots orthogonal to `omega7` number `126`. -/
theorem orth7_card : Nat.card {r : Root8 // dotForm 8 r.val omega7 = 0} = 126 := by
  have : Finite (Sphere (Fin 8)) := sphere_finite
  have h1 : Nat.card {y : Sphere (Fin 8) // orth7Cond (Sum.inl y)} = 62 := sphere_orth7_card
  have h2 : Nat.card {s : EvenSigns // orth7Cond (Sum.inr s)} = 64 := signs_orth7_card
  rw [Nat.card_congr ((e8RootEquiv.subtypeEquiv orth7_iff).trans Equiv.subtypeSum),
    Nat.card_sum, h1, h2]

/-- The `E8` roots orthogonal to both coweights number `72`. -/
theorem orth76_card :
    Nat.card {r : Root8 // dotForm 8 r.val omega7 = 0 ∧ dotForm 8 r.val omega6 = 0} = 72 := by
  have : Finite (Sphere (Fin 8)) := sphere_finite
  have h1 : Nat.card {y : Sphere (Fin 8) // orth76Cond (Sum.inl y)} = 40 := sphere_orth76_card
  have h2 : Nat.card {s : EvenSigns // orth76Cond (Sum.inr s)} = 32 := signs_orth76_card
  rw [Nat.card_congr ((e8RootEquiv.subtypeEquiv orth76_iff).trans Equiv.subtypeSum),
    Nat.card_sum, h1, h2]

/-! ### The exceptional code counts -/

/-- The norm-two coordinate vectors of the `E7` Cartan matrix number `126`. -/
theorem e7_code_count :
    Nat.card {x : Vertex ![1, 2, 3] → ℤ // pairing (matrix ![1, 2, 3]) x x = 2} = 126 :=
  (Nat.card_congr codesE7Equiv).trans orth7_card

/-- The norm-two coordinate vectors of the `E6` Cartan matrix number `72`. -/
theorem e6_code_count :
    Nat.card {x : Vertex ![1, 2, 2] → ℤ // pairing (matrix ![1, 2, 2]) x x = 2} = 72 :=
  (Nat.card_congr codesE6Equiv).trans orth76_card

end IntegralLattices.ExceptionalRootCount

