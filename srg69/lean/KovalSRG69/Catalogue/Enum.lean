import KovalSRG69.Catalogue.Level

/-!
# Correctness of the enumeration

For a valid certificate `S` (`Setup.Valid`), the states of `go` are described by `StateOK`: the coordinates
`j ≥ k` of a vector `y` are fixed, in range, packed into `X`; `E sc_k + T_k y = c Λ`; and `z` says that they are all
zero.  Then

* `go_sound`: every record of `go` is `bad`, from the accumulator, or `(pack x, q)` for an `x ≠ 0` in range with
  `q Λ = T_0 x`;
* `go_complete`: for every `x` with `T_0 x ≤ c Λ` which agrees with `y` on the fixed coordinates (and whose highest
  nonzero free coordinate is positive when `z` holds), the output contains `bad` or the record of `x`.
-/

namespace KovalSRG69.Catalogue

open Finset

namespace Setup

variable {S : Setup}

/-- A valid state at level `k` for the partial vector `y`. -/
def StateOK (S : Setup) (k X E : ℕ) (z : Bool) (y : ℕ → ℤ) : Prop :=
  S.InRange k y ∧ X = S.packFrom k y ∧ (E : ℤ) * S.sc k + S.T k y = S.c * S.Λ ∧
    (z = true ↔ ∀ j ∈ Ico k S.n, y j = 0)

/-- A genuine record: a nonzero vector in range with its form value. -/
def Genuine (S : Setup) (r : ℕ × ℕ) : Prop :=
  ∃ x : ℕ → ℤ, S.InRange 0 x ∧ (∃ j < S.n, x j ≠ 0) ∧ r.1 = S.packFrom 0 x ∧ (r.2 : ℤ) * S.Λ = S.T 0 x

/-- The highest nonzero coordinate below `k` is positive. -/
def Pos (k : ℕ) (x : ℕ → ℤ) : Prop := ∃ m < k, 0 < x m ∧ ∀ j, m < j → j < k → x j = 0

theorem goL_nil (K : Consts) (leaf : ℕ → ℕ → Bool → List (ℕ × ℕ) → List (ℕ × ℕ)) (X E : ℕ) (z : Bool)
    (acc : List (ℕ × ℕ)) : goL K leaf [] X E z acc = leaf X E z acc := rfl

/-- The levels of the coordinates `k0 + m - 1, …, k0`. -/
def levelsSeg (S : Setup) (k0 m : ℕ) : List Level := ((List.range' k0 m).reverse).map S.mkLevel

theorem levelsSeg_zero (k0 : ℕ) : S.levelsSeg k0 0 = [] := rfl

theorem levelsSeg_succ (k0 m : ℕ) : S.levelsSeg k0 (m + 1) = S.mkLevel (k0 + m) :: S.levelsSeg k0 m := by
  simp [levelsSeg, List.range'_concat]

theorem levelsBelow_eq (k : ℕ) : S.levelsBelow k = S.levelsSeg 0 k := by
  simp [levelsBelow, levelsSeg, List.range_eq_range']

theorem goL_cons (K : Consts) (leaf : ℕ → ℕ → Bool → List (ℕ × ℕ) → List (ℕ × ℕ)) (hd : Level) (rest : List Level) (X E : ℕ) (z : Bool) (acc : List (ℕ × ℕ)) :
    goL K leaf (hd :: rest) X E z acc =
      if Pof K hd X ≤ Bof K hd X then
        (if (if z then K.OFF else 0) ≤ (Bof K hd X - Pof K hd X) / hd.D then
          scanDown hd.D (Pof K hd X) (Bof K hd X) (E * hd.dk) (if z then K.OFF else 0) K.TOP
            (child K.OFF hd (goL K leaf rest) X (E * hd.dk) z) K.fuel ((Bof K hd X - Pof K hd X) / hd.D)
            (scanUp hd.D (Pof K hd X) (Bof K hd X) (E * hd.dk) K.TOP (child K.OFF hd (goL K leaf rest) X (E * hd.dk) z)
              K.fuel ((Bof K hd X - Pof K hd X) / hd.D + 1) acc)
         else scanUp hd.D (Pof K hd X) (Bof K hd X) (E * hd.dk) K.TOP (child K.OFF hd (goL K leaf rest) X (E * hd.dk) z)
            K.fuel (if z then K.OFF else 0) acc)
      else bad :: acc := by
  show levelStep K hd (goL K leaf rest) X z acc (Pof K hd X) (Bof K hd X) (Nat.mul E hd.dk)
    (Nat.div (Nat.sub (Bof K hd X) (Pof K hd X)) hd.D) (cond z K.OFF 0) = _
  unfold levelStep
  have hz : cond z K.OFF 0 = if z then K.OFF else 0 := by cases z <;> rfl
  rw [hz]
  by_cases h1 : Pof K hd X ≤ Bof K hd X
  · rw [ble_true h1, ite_eq_left h1]
    by_cases h2 : (if z then K.OFF else 0) ≤ (Bof K hd X - Pof K hd X) / hd.D
    · rw [ite_eq_left h2]
      rw [show Nat.ble (if z = true then K.OFF else 0) (Nat.div (Nat.sub (Bof K hd X) (Pof K hd X)) hd.D) = true
        from ble_true h2]; rfl
    · rw [ite_eq_right h2]
      rw [show Nat.ble (if z = true then K.OFF else 0) (Nat.div (Nat.sub (Bof K hd X) (Pof K hd X)) hd.D) = false
        from ble_false h2]; rfl
  · rw [ble_false h1, ite_eq_right h1]; rfl

theorem child_eq (OFF : ℕ) (hd : Level) (ih : ℕ → ℕ → Bool → List (ℕ × ℕ) → List (ℕ × ℕ)) (X R : ℕ) (z : Bool)
    (v uu : ℕ) (acc : List (ℕ × ℕ)) :
    child OFF hd ih X R z v uu acc =
      if (R - uu) % hd.D = 0 then ih (X + v * hd.w) ((R - uu) / hd.D) (z && decide (v = OFF)) acc
      else bad :: acc := by
  unfold child
  have hb : Nat.beq v OFF = decide (v = OFF) := by
    by_cases h : v = OFF
    · rw [beq_true h, decide_eq_true h]
    · rw [beq_false h, decide_eq_false h]
  by_cases h : (R - uu) % hd.D = 0
  · rw [ite_eq_left h, show Nat.beq (Nat.mod (Nat.sub R uu) hd.D) 0 = true from beq_true h, hb]; rfl
  · rw [ite_eq_right h, show Nat.beq (Nat.mod (Nat.sub R uu) hd.D) 0 = false from beq_false h]; rfl

/-! ### The square `u²` -/

theorem uSq_eq_sq (D P B v : ℕ) : ((uSq D P B v : ℕ) : ℤ) = ((D * v + P : ℕ) - (B : ℤ)) ^ 2 := by
  unfold uSq
  rw [absU_eq]
  push_cast
  rcases le_total B (D * v + P) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

/-- `u² = (ℓ_k · (y with y_k = v - OFF))²`. -/
theorem Valid.uSq_eq (hv : S.Valid) (fuel k : ℕ) (hk : k < S.n) (y : ℕ → ℤ) (hy : S.InRange (k + 1) y) (v : ℕ) :
    ((uSq (S.d (k + 1)) (Pof (S.consts fuel) (S.mkLevel k) (S.packFrom (k + 1) y))
      (Bof (S.consts fuel) (S.mkLevel k) (S.packFrom (k + 1) y)) v : ℕ) : ℤ) =
        S.ldot k (upd y k (v - S.OFF)) ^ 2 := by
  rw [uSq_eq_sq, hv.center_eq fuel k hk y hy v]

/-! ### The child state -/

theorem packFrom_succ (k : ℕ) (hk : k < S.n) (y : ℕ → ℤ) (a : ℤ) :
    S.packFrom k (upd y k a) = S.packFrom (k + 1) y + (a + S.OFF).toNat * 2 ^ (S.F * k) := by
  unfold packFrom
  rw [sum_eq_sum_Ico_succ_bot hk, add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    simp only [upd]; rw [ite_eq_right (by have := (mem_Ico.1 hj).1; omega)]
  · simp [upd]

theorem upd_agree (y : ℕ → ℤ) (k : ℕ) (a : ℤ) : ∀ j ∈ Ico (k + 1) S.n, upd y k a j = y j := by
  intro j hj; simp only [upd]; rw [ite_eq_right (by have := (mem_Ico.1 hj).1; omega)]

theorem Valid.child_ok (hv : S.Valid) (fuel k X E : ℕ) (hk : k < S.n) (z : Bool) (y : ℕ → ℤ)
    (hst : S.StateOK (k + 1) X E z y) (v : ℕ)
    (hadm : uSq (S.d (k + 1)) (Pof (S.consts fuel) (S.mkLevel k) X) (Bof (S.consts fuel) (S.mkLevel k) X) v ≤
      E * S.d k)
    (hv0 : 0 < v) (hvT : v < 2 * S.OFF)
    (hdiv : (E * S.d k - uSq (S.d (k + 1)) (Pof (S.consts fuel) (S.mkLevel k) X)
      (Bof (S.consts fuel) (S.mkLevel k) X) v) % S.d (k + 1) = 0) :
    S.StateOK k (X + v * 2 ^ (S.F * k))
      ((E * S.d k - uSq (S.d (k + 1)) (Pof (S.consts fuel) (S.mkLevel k) X)
        (Bof (S.consts fuel) (S.mkLevel k) X) v) / S.d (k + 1))
      (z && decide (v = S.OFF)) (upd y k (v - S.OFF)) := by
  obtain ⟨hin, hX, hinv, hz⟩ := hst
  subst hX
  set uu := uSq (S.d (k + 1)) (Pof (S.consts fuel) (S.mkLevel k) (S.packFrom (k + 1) y))
    (Bof (S.consts fuel) (S.mkLevel k) (S.packFrom (k + 1) y)) v with huu
  have hu : (uu : ℤ) = S.ldot k (upd y k (v - S.OFF)) ^ 2 := hv.uSq_eq fuel k hk y hin v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk; simp only [upd, ite_true]; constructor <;> omega
    · simp only [upd, ite_eq_right hjk]
      exact hin j (mem_Ico.2 ⟨by have := (mem_Ico.1 hj).1; omega, (mem_Ico.1 hj).2⟩)
  · rw [packFrom_succ k hk y _]
    congr 1
    rw [show ((v : ℤ) - S.OFF + S.OFF) = v by ring, Int.toNat_natCast]
  · have hdpos := hv.dpos (k + 1) hk
    have hsc := hv.sc_eq hk
    have hsc1 := hv.sc_succ_eq hk
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
    rw [hq, Nat.mul_div_cancel_left _ hdpos]
    have hq' : ((S.d (k + 1) : ℤ) * q) = (E : ℤ) * S.d k - uu := by
      rw [← Nat.cast_mul, ← hq, Nat.cast_sub hadm]; push_cast; ring
    rw [T_succ k hk, hv.T_congr (k + 1) _ y (upd_agree y k _), ← hu, hsc]
    rw [hsc1] at hinv
    push_cast at hinv ⊢
    linear_combination hinv + (S.w k : ℤ) * hq'
  · rw [Bool.and_eq_true, decide_eq_true_iff, hz]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjk : j = k
      · subst hjk; simp [upd, h2]
      · simp only [upd, ite_eq_right hjk]
        exact h1 j (mem_Ico.2 ⟨by have := (mem_Ico.1 hj).1; omega, (mem_Ico.1 hj).2⟩)
    · intro h
      have hk' := h k (mem_Ico.2 ⟨le_rfl, hk⟩)
      simp only [upd, ite_true] at hk'
      refine ⟨fun j hj => ?_, by omega⟩
      have := h j (mem_Ico.2 ⟨by have := (mem_Ico.1 hj).1; omega, (mem_Ico.1 hj).2⟩)
      rwa [upd_agree y k _ j hj] at this

/-! ### Soundness -/

theorem Valid.sc_zero (hv : S.Valid) : S.sc 0 = S.Λ := by
  have := hv.scd 0 (Nat.zero_le _); rwa [hv.d0, mul_one] at this

theorem Valid.w_pos (hv : S.Valid) {k : ℕ} (hk : k < S.n) : 0 < S.w k := by
  have := hv.wd k hk
  rcases Nat.eq_zero_or_pos (S.w k) with h | h
  · rw [h, zero_mul, zero_mul] at this; exact absurd this.symm hv.Λpos.ne'
  · exact h

/-- The record of a leaf. -/
theorem Valid.leaf_genuine (hv : S.Valid) (X E : ℕ) (y : ℕ → ℤ) (hst : S.StateOK 0 X E false y) :
    S.Genuine (X, S.c - E) ∧ E ≤ S.c := by
  obtain ⟨hin, hX, hinv, hz⟩ := hst
  rw [hv.sc_zero] at hinv
  have hT := T_nonneg (S := S) 0 y
  have hE : E ≤ S.c := by
    have : (E : ℤ) * S.Λ ≤ S.c * S.Λ := by linarith
    exact_mod_cast le_of_mul_le_mul_right this (by exact_mod_cast hv.Λpos)
  refine ⟨⟨y, hin, ?_, hX, ?_⟩, hE⟩
  · by_contra h
    push Not at h
    have := hz.2 fun j hj => h j (mem_Ico.1 hj).2
    exact Bool.false_ne_true this
  · simp only; rw [Nat.cast_sub hE]; linarith

/-- Generic soundness: below a segment of levels, every record is from `acc`, `bad`, or from a leaf. -/
theorem Valid.goL_sound (hv : S.Valid) (fuel k0 : ℕ) (leaf : ℕ → ℕ → Bool → List (ℕ × ℕ) → List (ℕ × ℕ))
    (Q : ℕ × ℕ → Prop)
    (hleaf : ∀ X E z y, S.StateOK k0 X E z y → ∀ acc, ∀ r ∈ leaf X E z acc, r ∈ acc ∨ r = bad ∨ Q r) :
    ∀ m, k0 + m ≤ S.n → ∀ X E z y, S.StateOK (k0 + m) X E z y → ∀ acc,
      ∀ r ∈ goL (S.consts fuel) leaf (S.levelsSeg k0 m) X E z acc, r ∈ acc ∨ r = bad ∨ Q r := by
  intro m
  induction m with
  | zero =>
    intro _ X E z y hst acc r hr
    rw [levelsSeg_zero, goL_nil] at hr
    exact hleaf X E z y hst acc r hr
  | succ m ih =>
    intro hk X E z y hst acc r hr
    rw [levelsSeg_succ, goL_cons] at hr
    set K := S.consts fuel
    let Inv : ℕ × ℕ → Prop := fun r => r ∈ acc ∨ r = bad ∨ Q r
    have hbad : Inv bad := Or.inr (Or.inl rfl)
    have hf : ∀ v acc', uSq (S.mkLevel (k0 + m)).D (Pof K (S.mkLevel (k0 + m)) X) (Bof K (S.mkLevel (k0 + m)) X) v ≤
        E * (S.mkLevel (k0 + m)).dk → 0 < v → v < K.TOP → (∀ r ∈ acc', Inv r) →
        ∀ r ∈ child K.OFF (S.mkLevel (k0 + m)) (goL K leaf (S.levelsSeg k0 m)) X (E * (S.mkLevel (k0 + m)).dk) z v
          (uSq (S.mkLevel (k0 + m)).D (Pof K (S.mkLevel (k0 + m)) X) (Bof K (S.mkLevel (k0 + m)) X) v) acc',
          Inv r := by
      intro v acc' hadm hv0 hvT hacc' r hr
      rw [child_eq] at hr
      split_ifs at hr with hdiv
      · have hst' := hv.child_ok fuel (k0 + m) X E (by omega) z y hst v hadm hv0 hvT hdiv
        rcases ih (by omega) _ _ _ _ hst' acc' r hr with h | h
        · exact hacc' r h
        · exact Or.inr h
      · rcases List.mem_cons.1 hr with h | h
        · exact h ▸ hbad
        · exact hacc' r h
    have hacc : ∀ r ∈ acc, Inv r := fun r h => Or.inl h
    by_cases h1 : Pof K (S.mkLevel (k0 + m)) X ≤ Bof K (S.mkLevel (k0 + m)) X
    · rw [ite_eq_left h1] at hr
      by_cases h2 : (if z = true then K.OFF else 0) ≤
          (Bof K (S.mkLevel (k0 + m)) X - Pof K (S.mkLevel (k0 + m)) X) / (S.mkLevel (k0 + m)).D
      · rw [ite_eq_left h2] at hr
        have hup := scanUp_inv _ _ _ _ K.TOP _ Inv hbad 0
          (fun v acc' a b c _ e => hf v acc' a b c e) K.fuel
          ((Bof K (S.mkLevel (k0 + m)) X - Pof K (S.mkLevel (k0 + m)) X) / (S.mkLevel (k0 + m)).D + 1)
          (Nat.zero_le _) acc hacc
        exact scanDown_inv _ _ _ _ _ K.TOP _ Inv hbad (fun v acc' a b c _ e => hf v acc' a b c e)
          K.fuel _ h2 _ hup r hr
      · rw [ite_eq_right h2] at hr
        exact scanUp_inv _ _ _ _ K.TOP _ Inv hbad 0 (fun v acc' a b c _ e => hf v acc' a b c e)
          K.fuel _ (Nat.zero_le _) acc hacc r hr
    · rw [ite_eq_right h1] at hr
      rcases List.mem_cons.1 hr with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h

/-- The enumeration only puts records which are `bad` or genuine in front of `acc`. -/
theorem Valid.go_sound (hv : S.Valid) (fuel : ℕ) :
    ∀ k, k ≤ S.n → ∀ X E z y, S.StateOK k X E z y → ∀ acc,
      ∀ r ∈ go (S.consts fuel) (S.levelsBelow k) X E z acc, r ∈ acc ∨ r = bad ∨ S.Genuine r := by
  intro k hk X E z y hst acc r hr
  rw [levelsBelow_eq] at hr
  refine hv.goL_sound fuel 0 _ S.Genuine (fun X E z y hst acc r hr => ?_) k (by omega) X E z y
    (by rw [Nat.zero_add]; exact hst) acc r hr
  show r ∈ acc ∨ r = bad ∨ S.Genuine r
  change r ∈ recLeaf _ X E z acc at hr
  unfold recLeaf at hr
  cases z
  · rcases List.mem_cons.1 hr with h | h
    · exact Or.inr (Or.inr (h ▸ (hv.leaf_genuine X E y hst).1))
    · exact Or.inl h
  · exact Or.inl hr

/-! ### Completeness -/

/-- `goL` keeps the accumulator when the leaf does. -/
theorem goL_keeps (K : Consts) (leaf : ℕ → ℕ → Bool → List (ℕ × ℕ) → List (ℕ × ℕ))
    (hkeep : ∀ X E z acc, ∀ r ∈ acc, r ∈ leaf X E z acc) :
    ∀ (lv : List Level) X E z acc, ∀ r ∈ acc, r ∈ goL K leaf lv X E z acc := by
  intro lv
  induction lv with
  | nil => intro X E z acc r hr; rw [goL_nil]; exact hkeep X E z acc r hr
  | cons hd rest ih =>
    intro X E z acc r hr
    have hf : ∀ v uu acc', ∀ r ∈ acc', r ∈ child K.OFF hd (goL K leaf rest) X (E * hd.dk) z v uu acc' := by
      intro v uu acc' r hr
      rw [child_eq]; split_ifs
      · exact ih _ _ _ _ r hr
      · exact List.mem_cons_of_mem _ hr
    rw [goL_cons]
    by_cases h1 : Pof K hd X ≤ Bof K hd X
    · rw [ite_eq_left h1]
      by_cases h2 : (if z = true then K.OFF else 0) ≤ (Bof K hd X - Pof K hd X) / hd.D
      · rw [ite_eq_left h2]
        exact scanDown_keeps _ _ _ _ _ _ _ hf _ _ _ r (scanUp_keeps _ _ _ _ _ _ hf _ _ _ r hr)
      · rw [ite_eq_right h2]
        exact scanUp_keeps _ _ _ _ _ _ hf _ _ _ r hr
    · rw [ite_eq_right h1]; exact List.mem_cons_of_mem _ hr

theorem recLeaf_keeps (K : Consts) : ∀ X E z acc, ∀ r ∈ acc, r ∈ recLeaf K X E z acc := by
  intro X E z acc r hr; unfold recLeaf; cases z
  · exact List.mem_cons_of_mem _ hr
  · exact hr

theorem packFrom_congr (k : ℕ) (x y : ℕ → ℤ) (h : ∀ j ∈ Ico k S.n, x j = y j) :
    S.packFrom k x = S.packFrom k y :=
  sum_congr rfl fun j hj => by rw [h j hj]

theorem T_le {k : ℕ} (hk : k ≤ S.n) (x : ℕ → ℤ) : S.T k x ≤ S.T 0 x := by
  unfold T
  rw [← sum_Ico_consecutive _ (Nat.zero_le k) hk]
  have : 0 ≤ ∑ i ∈ Ico 0 k, (S.w i : ℤ) * S.ldot i x ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- The output contains `bad` or the record of `x`. -/
def GoodFor (S : Setup) (x : ℕ → ℤ) (L : List (ℕ × ℕ)) : Prop :=
  bad ∈ L ∨ (S.InRange 0 x ∧ ∃ q : ℕ, (q : ℤ) * S.Λ = S.T 0 x ∧ (S.packFrom 0 x, q) ∈ L)

theorem goodFor_closed (x : ℕ → ℤ) : GoodClosed (GoodFor S x) := by
  refine ⟨fun L h => Or.inl h, fun L L' h hsub => ?_⟩
  rcases h with h | ⟨hin, q, hq, hm⟩
  · exact Or.inl (hsub _ h)
  · exact Or.inr ⟨hin, q, hq, hsub _ hm⟩

/-- Generic completeness: below a segment of levels, the output is good for `x` if every leaf for a state of `x`
is. -/
theorem Valid.goL_complete (hv : S.Valid) (fuel : ℕ) (hfuel : 2 * S.OFF < fuel) (k0 : ℕ)
    (leaf : ℕ → ℕ → Bool → List (ℕ × ℕ) → List (ℕ × ℕ)) (x : ℕ → ℤ) (Good : List (ℕ × ℕ) → Prop)
    (hGc : GoodClosed Good) (hkeep : ∀ X E z acc, ∀ r ∈ acc, r ∈ leaf X E z acc)
    (hleaf : ∀ X E z y, S.StateOK k0 X E z y → (∀ j ∈ Ico k0 S.n, x j = y j) → (z = true → Pos k0 x) →
      ∀ acc, Good (leaf X E z acc)) :
    ∀ m, k0 + m ≤ S.n → ∀ X E z y, S.StateOK (k0 + m) X E z y → (∀ j ∈ Ico (k0 + m) S.n, x j = y j) →
      S.T 0 x ≤ S.c * S.Λ → (z = true → Pos (k0 + m) x) → ∀ acc,
        Good (goL (S.consts fuel) leaf (S.levelsSeg k0 m) X E z acc) := by
  intro m
  induction m with
  | zero =>
    intro _ X E z y hst hxy _ hpos acc
    rw [levelsSeg_zero, goL_nil]
    exact hleaf X E z y hst hxy hpos acc
  | succ m ih =>
    intro hk X E z y hst hxy hshort hpos acc
    rw [levelsSeg_succ, goL_cons]
    set k := k0 + m with hkdef
    have e1 : k0 + (m + 1) = k + 1 := by omega
    rw [e1] at hk hst hxy hpos
    have hkn : k < S.n := by omega
    set K := S.consts fuel with hK
    have hKT : K.TOP = 2 * S.OFF := rfl
    have hKO : K.OFF = S.OFF := rfl
    have hKf : K.fuel = fuel := rfl
    set P := Pof K (S.mkLevel k) X with hP
    set B := Bof K (S.mkLevel k) X with hB
    have hD : (S.mkLevel k).D = S.d (k + 1) := rfl
    have hdk : (S.mkLevel k).dk = S.d k := rfl
    have hDpos : 0 < S.d (k + 1) := hv.dpos (k + 1) hk
    obtain ⟨hin, hX, hinv, hz⟩ := hst
    -- the centre: `D v + P - B = D (v - OFF) + s`
    set s := ∑ j ∈ Ioo k S.n, S.L k j * y j with hs
    have hc : ∀ v : ℕ, ((S.d (k + 1) * v + P : ℕ) : ℤ) - B = S.d (k + 1) * ((v : ℤ) - S.OFF) + s := by
      intro v
      rw [hP, hB, hX, hv.center_eq fuel k hkn y hin v, hv.ldot_split k hkn]
      congr 1
      · simp [upd]
      · exact sum_congr rfl fun j hj => by
          simp only [upd]; rw [ite_eq_right (by have := (mem_Ioo.1 hj).1; omega)]
    have hsq : ∀ v : ℕ, ((uSq (S.d (k + 1)) P B v : ℕ) : ℤ) = (S.d (k + 1) * ((v : ℤ) - S.OFF) + s) ^ 2 := by
      intro v; rw [uSq_eq_sq, hc v]
    -- the target
    set t : ℤ := x k + S.OFF with ht
    have hlx : S.ldot k x = S.d (k + 1) * (t - S.OFF) + s := by
      rw [hv.ldot_split k hkn, ht]
      congr 1
      · ring
      · exact sum_congr rfl fun j hj => by rw [hxy j (by rw [← Ioo_eq_Ico]; exact hj)]
    have hadm_t : (S.d (k + 1) * (t - S.OFF) + s) ^ 2 ≤ (E : ℤ) * S.d k := by
      have h1 := T_succ (S := S) k hkn x
      have h2 := T_le (S := S) hkn.le x
      have h3 : S.T (k + 1) x = S.T (k + 1) y := hv.T_congr (k + 1) x y hxy
      have hsc1 := hv.sc_succ_eq hkn
      rw [hsc1] at hinv
      have hw := hv.w_pos hkn
      rw [← hlx]
      have : (S.w k : ℤ) * S.ldot k x ^ 2 ≤ (S.w k : ℤ) * ((E : ℤ) * S.d k) := by
        push_cast at hinv; linarith
      exact le_of_mul_le_mul_left this (by exact_mod_cast hw)
    have hR : ∀ v : ℕ, (S.d (k + 1) * ((v : ℤ) - S.OFF) + s) ^ 2 ≤ (S.d (k + 1) * (t - S.OFF) + s) ^ 2 →
        uSq (S.d (k + 1)) P B v ≤ E * S.d k := by
      intro v h
      have := hsq v
      have : ((uSq (S.d (k + 1)) P B v : ℕ) : ℤ) ≤ ((E * S.d k : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    -- the child at the target
    have hchild : ∀ v : ℕ, (v : ℤ) = t → 0 < v → v < 2 * S.OFF → ∀ acc',
        Good (child K.OFF (S.mkLevel k) (goL K leaf (S.levelsSeg k0 m)) X (E * (S.mkLevel k).dk) z v
          (uSq (S.mkLevel k).D P B v) acc') := by
      intro v hvt hv0 hvT acc'
      rw [child_eq]
      split_ifs with hdiv
      · have hadm : uSq (S.d (k + 1)) P B v ≤ E * S.d k := hR v (by rw [hvt])
        have hst' := hv.child_ok fuel k X E hkn z y ⟨hin, hX, hinv, hz⟩ v (by rw [← hP, ← hB]; exact hadm)
          hv0 hvT (by rw [← hP, ← hB]; exact hdiv)
        refine ih (by omega) _ _ _ _ hst' ?_ hshort ?_ acc'
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; simp only [upd, ite_true]; rw [hvt, ht]; ring
          · simp only [upd, ite_eq_right hjk]
            exact hxy j (mem_Ico.2 ⟨by have := (mem_Ico.1 hj).1; omega, (mem_Ico.1 hj).2⟩)
        · intro hz'
          rw [Bool.and_eq_true, decide_eq_true_iff] at hz'
          obtain ⟨m, hm, hxm, hzero⟩ := hpos hz'.1
          have hxk : x k = 0 := by rw [ht] at hvt; omega
          refine ⟨m, ?_, hxm, fun j h1 h2 => hzero j h1 (by omega)⟩
          by_contra hmk
          have : m = k := by omega
          rw [this, hxk] at hxm; exact lt_irrefl _ hxm
      · exact hGc.1 _ (List.mem_cons_self ..)
    have hfk : ∀ v uu acc', ∀ r ∈ acc', r ∈ child K.OFF (S.mkLevel k) (goL K leaf (S.levelsSeg k0 m)) X
        (E * (S.mkLevel k).dk) z v uu acc' := by
      intro v uu acc' r hr
      rw [child_eq]; split_ifs
      · exact goL_keeps K leaf hkeep _ _ _ _ _ r hr
      · exact List.mem_cons_of_mem _ hr
    -- with `z`, the target is at least `OFF`
    have hzt : z = true → (S.OFF : ℤ) ≤ t := by
      intro hz'
      obtain ⟨m, hm, hxm, hzero⟩ := hpos hz'
      rw [ht]
      rcases Nat.lt_or_ge m k with hmk | hmk
      · rw [hzero k hmk (by omega)]; simp
      · have : m = k := by omega
        subst this; linarith
    by_cases hPB : P ≤ B
    swap
    · rw [ite_eq_right hPB]; exact hGc.1 _ (List.mem_cons_self ..)
    rw [ite_eq_left hPB]
    rw [hD]
    set v0 := (B - P) / S.d (k + 1) with hv0
    have hv0a : S.d (k + 1) * v0 ≤ B - P := Nat.mul_div_le _ _
    have hv0b : B - P < S.d (k + 1) * (v0 + 1) := Nat.lt_mul_div_succ _ hDpos
    have ha0 : (S.d (k + 1) : ℤ) * ((v0 : ℤ) - S.OFF) + s ≤ 0 := by
      have h := hc v0
      have : ((S.d (k + 1) * v0 + P : ℕ) : ℤ) ≤ B := by exact_mod_cast (by omega : S.d (k + 1) * v0 + P ≤ B)
      linarith
    have ha1 : 0 < (S.d (k + 1) : ℤ) * (((v0 + 1 : ℕ) : ℤ) - S.OFF) + s := by
      have h := hc (v0 + 1)
      have : (B : ℤ) < ((S.d (k + 1) * (v0 + 1) + P : ℕ) : ℤ) := by
        exact_mod_cast (by omega : B < S.d (k + 1) * (v0 + 1) + P)
      linarith
    have hDz : (0 : ℤ) < S.d (k + 1) := by exact_mod_cast hDpos
    have hlo0 : (if z = true then K.OFF else 0) = (if z = true then S.OFF else 0) := by rw [hKO]
    by_cases hcase : t ≤ v0
    · -- the target is at most the centre: scan down from `v0` to `max t 0`
      have hlo' : (if z = true then S.OFF else 0) ≤ t.toNat := by
        cases z
        · simp
        · simp only [↓reduceIte]; have := hzt rfl; omega
      have ht'v0 : t.toNat ≤ v0 := Int.toNat_le.2 hcase
      rw [ite_eq_left (by rw [hlo0]; omega)]
      refine scanDown_good _ _ _ _ _ _ _ Good hGc hfk t.toNat (by rw [hlo0]; exact hlo')
        (fun h0 hT acc' => hchild _ (by omega) h0 (by rw [hKT] at hT; exact hT) acc')
        K.fuel v0 _ ht'v0 (fun v h1 h2 => ?_) (fun h => by rw [hKT] at h; rw [hKf]; omega) (by rw [hKf]; omega)
      rw [hdk]
      apply hR v
      have e1 : (S.d (k + 1) : ℤ) * (t - S.OFF) + s ≤ S.d (k + 1) * ((v : ℤ) - S.OFF) + s := by
        have : t ≤ v := by omega
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right this (S.OFF : ℤ)) hDz.le
        linarith
      have e2 : (S.d (k + 1) : ℤ) * ((v : ℤ) - S.OFF) + s ≤ 0 := by
        have : (v : ℤ) ≤ v0 := by exact_mod_cast h2
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right this (S.OFF : ℤ)) hDz.le
        linarith
      have := sq_le_sq' (a := (S.d (k + 1) : ℤ) * ((v : ℤ) - S.OFF) + s)
        (b := -((S.d (k + 1) : ℤ) * (t - S.OFF) + s)) (by linarith) (by linarith)
      rwa [neg_sq] at this
    · -- the target is above the centre: scan up from `v0 + 1` (or from `lo`)
      push Not at hcase
      have htpos : 0 < t := by have := Nat.cast_nonneg (α := ℤ) v0; linarith
      have htt : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg htpos.le
      have hadm : ∀ v : ℕ, v0 + 1 ≤ v → v ≤ t.toNat → uSq (S.d (k + 1)) P B v ≤ E * (S.mkLevel k).dk := by
        intro v h1 h2
        rw [hdk]
        apply hR v
        have e1 : (S.d (k + 1) : ℤ) * ((v : ℤ) - S.OFF) + s ≤ S.d (k + 1) * (t - S.OFF) + s := by
          have : (v : ℤ) ≤ t := by omega
          have := mul_le_mul_of_nonneg_left (sub_le_sub_right this (S.OFF : ℤ)) hDz.le
          linarith
        have e2 : 0 < (S.d (k + 1) : ℤ) * ((v : ℤ) - S.OFF) + s := by
          have : ((v0 + 1 : ℕ) : ℤ) ≤ v := by exact_mod_cast h1
          have := mul_le_mul_of_nonneg_left (sub_le_sub_right this (S.OFF : ℤ)) hDz.le
          linarith
        exact sq_le_sq' (by linarith) e1
      have hht : 0 < t.toNat → t.toNat < K.TOP → ∀ acc',
          Good (child K.OFF (S.mkLevel k) (goL K leaf (S.levelsSeg k0 m)) X (E * (S.mkLevel k).dk) z t.toNat
            (uSq (S.d (k + 1)) P B t.toNat) acc') :=
        fun h0 hT acc' => hchild _ htt h0 (by rw [hKT] at hT; exact hT) acc'
      by_cases hlv : (if z = true then K.OFF else 0) ≤ v0
      · rw [ite_eq_left hlv]
        have hup := scanUp_good _ _ _ _ _ _ Good hGc hfk t.toNat hht K.fuel (v0 + 1) acc
          (by omega) (fun v h1 h2 => hadm v h1 h2) (by rw [hKf, hKT]; omega)
        exact hGc.2 _ _ hup (scanDown_keeps _ _ _ _ _ _ _ hfk _ _ _)
      · rw [ite_eq_right hlv]
        have hlot : (if z = true then K.OFF else 0) ≤ t.toNat := by
          rw [hlo0]
          cases z
          · simp
          · simp only [↓reduceIte]; have := hzt rfl; omega
        exact scanUp_good _ _ _ _ _ _ Good hGc hfk t.toNat hht K.fuel _ acc hlot
          (fun v h1 h2 => hadm v (by omega) h2) (by rw [hKf, hKT]; omega)

/-- The full enumeration below level `k`: the output contains `bad` or the record of every short `x` which agrees with
the state on the fixed coordinates. -/
theorem Valid.go_complete (hv : S.Valid) (fuel : ℕ) (hfuel : 2 * S.OFF < fuel) :
    ∀ k, k ≤ S.n → ∀ X E z y, S.StateOK k X E z y → ∀ x : ℕ → ℤ, (∀ j ∈ Ico k S.n, x j = y j) →
      S.T 0 x ≤ S.c * S.Λ → (z = true → Pos k x) → ∀ acc,
        GoodFor S x (go (S.consts fuel) (S.levelsBelow k) X E z acc) := by
  intro k hk X E z y hst x hxy hshort hpos acc
  rw [levelsBelow_eq]
  refine hv.goL_complete fuel hfuel 0 (recLeaf _) x (GoodFor S x) (goodFor_closed x) (recLeaf_keeps _)
    (fun X E z y hst hxy hpos acc => ?_) k (by omega) X E z y (by rwa [Nat.zero_add])
    (by rwa [Nat.zero_add]) hshort (by rwa [Nat.zero_add]) acc
  unfold recLeaf
  cases z
  · show GoodFor S x ((X, S.c - E) :: acc)
    have hgen := hv.leaf_genuine X E y hst
    obtain ⟨hin, hX, hinv, _⟩ := hst
    right
    refine ⟨fun j hj => by rw [hxy j hj]; exact hin j hj, S.c - E, ?_, ?_⟩
    · rw [hv.sc_zero] at hinv
      rw [hv.T_congr 0 x y hxy, Nat.cast_sub hgen.2]; linarith
    · rw [packFrom_congr 0 x y hxy, ← hX]; exact List.mem_cons_self ..
  · obtain ⟨m, hm, _⟩ := hpos rfl; omega

end Setup

end KovalSRG69.Catalogue
