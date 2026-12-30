import SRG88O5O11.SearchSound

/-!
# Completeness of the first rows

Among the graphs in standard form with the block sizes of `sp`, one with the least first row
(`rowKey`, the blocks `D 0 1, …, D 0 7` read as a number in base 2048) has

* every block `D 0 t` least among its translates (rotate the orbit `t`; `rot_min_of`),
* the blocks of interchangeable orbits in order (swap the two orbits; `twin_sorted_of`).

`ElevenAssembly` (`exists_normal`) uses both.
-/

namespace SRG88O5O11

open SRG88Check Finset

/-! ### Rotation of masks -/

theorem rot_lt (m c : ℕ) : rot m c < 2048 := Nat.mod_lt _ (by norm_num)

theorem testBit_of_ge {m d : ℕ} (hm : m < 2048) (hd : 11 ≤ d) : m.testBit d = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd))

theorem testBit_rot {m c d : ℕ} (hm : m < 2048) (hc : c < 11) (hd : d < 11) :
    (rot m c).testBit d = m.testBit ((d + 11 - c) % 11) := by
  unfold rot
  rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hcd : c ≤ d
  · have h1 : (d + 11 - c) % 11 = d - c := by omega
    have h2 : m.testBit (11 - c + d) = false := testBit_of_ge hm (by omega)
    simp [hd, hcd, h1, h2]
  · have h1 : (d + 11 - c) % 11 = 11 - c + d := by omega
    simp [hd, hcd, h1]

/-- The mask of a translate. -/
theorem maskOf_eq_rot {D D' : Finset (ZMod 11)} {c : ℕ} (hc : c < 11)
    (h : ∀ d, d ∈ D' ↔ d - (c : ZMod 11) ∈ D) : maskOf D' = rot (maskOf D) c := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < 11
  · have h11 : ((11 : ℕ) : ZMod 11) = 0 := ZMod.natCast_self 11
    have hcast : (((d + 11 - c) % 11 : ℕ) : ZMod 11) = (d : ZMod 11) - (c : ZMod 11) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, h11, add_zero]
    have hlt : (d + 11 - c) % 11 < 11 := Nat.mod_lt _ (by norm_num)
    rw [testBit_rot (maskOf_lt D) hc hd, testBit_maskOf, testBit_maskOf, hcast]
    simp [hd, hlt, h]
  · rw [testBit_of_ge (maskOf_lt D') (by omega), testBit_of_ge (rot_lt _ _) (by omega)]

/-! ### Graphs with the block sizes of a specification, and their relabellings -/

section Std

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] {sp : Spec}

/-- `H` is in standard form and has the block sizes of `sp`. -/
structure StdFits (sp : Spec) (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] :
    Prop where
  shift : ShiftInvariant H
  srg : H.IsSRGWith 88 27 6 9
  size : ∀ x y, x < 8 → y < 8 → (blk H (fin8 x) (fin8 y)).card = sp.q x y

instance relabelDec (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj]
    (π : Equiv.Perm (Fin 8)) (c : Fin 8 → ZMod 11) : DecidableRel (relabelGraph H π c).Adj :=
  fun a b => inferInstanceAs (Decidable (H.Adj (relabel π c a) (relabel π c b)))

theorem card_blk_relabel (hH : ShiftInvariant H) (π : Equiv.Perm (Fin 8)) (c : Fin 8 → ZMod 11)
    (i j : Fin 8) : (blk (relabelGraph H π c) i j).card = (blk H (π i) (π j)).card := by
  refine Finset.card_nbij' (fun d => d + c j - c i) (fun d => d - c j + c i) ?_ ?_ ?_ ?_
  · intro d hd
    exact (mem_blk_relabel hH π c i j d).1 hd
  · intro d hd
    refine (mem_blk_relabel hH π c i j _).2 ?_
    have h : d - c j + c i + c j - c i = d := by ring
    rw [h]
    exact hd
  · intro d _
    show d + c j - c i - c j + c i = d
    ring
  · intro d _
    show d - c j + c i + c j - c i = d
    ring

/-- Rotating the orbits keeps the block sizes. -/
theorem StdFits.rotate (h : StdFits sp H) (c : Fin 8 → ZMod 11) :
    StdFits sp (relabelGraph H 1 c) :=
  ⟨shiftInvariant_relabel h.shift 1 c, isSRGWith_relabel h.srg 1 c, fun x y hx hy => by
    rw [card_blk_relabel h.shift]
    exact h.size x y hx hy⟩

/-- The transposition of `t − 1` and `t`. -/
def sw (t x : ℕ) : ℕ := if x = t then t - 1 else if x = t - 1 then t else x

theorem swap_fin8 {t x : ℕ} (ht2 : 2 ≤ t) (ht : t < 8) (hx : x < 8) :
    Equiv.swap (fin8 (t - 1)) (fin8 t) (fin8 x) = fin8 (sw t x) := by
  unfold sw
  by_cases h1 : x = t
  · subst h1
    rw [ite_eq_left rfl, Equiv.swap_apply_right]
  · by_cases h2 : x = t - 1
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl, Equiv.swap_apply_left]
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact Equiv.swap_apply_of_ne_of_ne (fin8_ne hx (by omega) h2) (fin8_ne hx ht h1)

theorem sw_lt {t x : ℕ} (ht2 : 2 ≤ t) (ht : t < 8) (hx : x < 8) : sw t x < 8 := by
  unfold sw
  split_ifs <;> omega

/-- The orbits `t − 1` and `t` of `sp` may be interchanged, for every `t` marked in `sp.twin`. -/
def twinOK (sp : Spec) : Bool :=
  (List.range 8).all fun t =>
    !sp.twin[t]! || (decide (2 ≤ t) && (List.range 8).all fun x => (List.range 8).all fun y =>
      sp.q (sw t x) (sw t y) == sp.q x y)

theorem twinOK_apply (h : twinOK sp = true) {t : ℕ} (ht : t < 8) (htw : sp.twin[t]! = true) :
    2 ≤ t ∧ ∀ x y, x < 8 → y < 8 → sp.q (sw t x) (sw t y) = sp.q x y := by
  unfold twinOK at h
  rw [List.all_eq_true] at h
  have h1 := h t (List.mem_range.2 ht)
  rw [htw] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h1
  exact ⟨h1.1, fun x y hx hy => h1.2 x hx y hy⟩

/-- Interchanging two twin orbits keeps the block sizes. -/
theorem StdFits.swap (h : StdFits sp H) (htw : twinOK sp = true) {t : ℕ} (ht : t < 8)
    (htwin : sp.twin[t]! = true) :
    StdFits sp (relabelGraph H (Equiv.swap (fin8 (t - 1)) (fin8 t)) 0) := by
  obtain ⟨ht2, hq⟩ := twinOK_apply htw ht htwin
  refine ⟨shiftInvariant_relabel h.shift _ _, isSRGWith_relabel h.srg _ _, fun x y hx hy => ?_⟩
  rw [card_blk_relabel h.shift, swap_fin8 ht2 ht hx, swap_fin8 ht2 ht hy,
    h.size _ _ (sw_lt ht2 ht hx) (sw_lt ht2 ht hy), hq x y hx hy]

/-! ### The least first row -/

/-- Seven digits in base 2048 as a number. -/
def key7 (f : ℕ → ℕ) : ℕ :=
  (((((f 1 * 2048 + f 2) * 2048 + f 3) * 2048 + f 4) * 2048 + f 5) * 2048 + f 6) * 2048 + f 7

theorem key7_digit {f g : ℕ → ℕ} {t : ℕ} (h1 : 1 ≤ t) (h7 : t ≤ 7)
    (hfg : ∀ j, 1 ≤ j → j ≤ 7 → j ≠ t → g j = f j) (hle : key7 f ≤ key7 g) : f t ≤ g t := by
  have e1 := hfg 1 (by norm_num) (by norm_num)
  have e2 := hfg 2 (by norm_num) (by norm_num)
  have e3 := hfg 3 (by norm_num) (by norm_num)
  have e4 := hfg 4 (by norm_num) (by norm_num)
  have e5 := hfg 5 (by norm_num) (by norm_num)
  have e6 := hfg 6 (by norm_num) (by norm_num)
  have e7 := hfg 7 (by norm_num) (by norm_num)
  unfold key7 at hle
  interval_cases t <;> simp at e1 e2 e3 e4 e5 e6 e7 <;> omega

theorem key7_swap {f g : ℕ → ℕ} {t : ℕ} (h2 : 2 ≤ t) (h7 : t ≤ 7) (hg1 : g t = f (t - 1))
    (hg2 : g (t - 1) = f t) (hfg : ∀ j, 1 ≤ j → j ≤ 7 → j ≠ t → j ≠ t - 1 → g j = f j)
    (hle : key7 f ≤ key7 g) : f (t - 1) ≤ f t := by
  have e1 := hfg 1 (by norm_num) (by norm_num)
  have e2 := hfg 2 (by norm_num) (by norm_num)
  have e3 := hfg 3 (by norm_num) (by norm_num)
  have e4 := hfg 4 (by norm_num) (by norm_num)
  have e5 := hfg 5 (by norm_num) (by norm_num)
  have e6 := hfg 6 (by norm_num) (by norm_num)
  have e7 := hfg 7 (by norm_num) (by norm_num)
  unfold key7 at hle
  interval_cases t <;> simp at e1 e2 e3 e4 e5 e6 e7 hg1 hg2 ⊢ <;> omega

/-- The first row as a number. -/
def rowKey (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] : ℕ :=
  key7 fun j => bm H (fin8 0) (fin8 j)

/-- The rotation of the orbit `t` by `−c`. -/
def rotFn (t c : ℕ) : Fin 8 → ZMod 11 := fun i => if i = fin8 t then -(c : ZMod 11) else 0

/-- Rotating an orbit other than 0 does not change the block `D 0 0`. -/
theorem bm_rotate_zero (hf : StdFits sp H) {t : ℕ} (h1 : 1 ≤ t) (h7 : t ≤ 7) (c : ℕ) :
    bm (relabelGraph H 1 (rotFn t c)) (fin8 0) (fin8 0) = bm H (fin8 0) (fin8 0) := by
  have hz : rotFn t c (fin8 0) = 0 := by
    unfold rotFn
    rw [ite_eq_right (fin8_ne (by norm_num) (by omega) (by omega))]
  unfold bm
  congr 1
  ext d
  rw [mem_blk_relabel hf.shift, hz]
  simp

/-- If the rotation of the orbit `t` by `−c` does not give a smaller first row, the block `D 0 t`
is at most its translate by `c`. -/
theorem rot_min_of (hf : StdFits sp H) {t : ℕ} (h1 : 1 ≤ t) (h7 : t ≤ 7) {c : ℕ} (hc : c < 11)
    (hle : rowKey H ≤ rowKey (relabelGraph H 1 (rotFn t c))) :
    bm H (fin8 0) (fin8 t) ≤ rot (bm H (fin8 0) (fin8 t)) c := by
  let cf : Fin 8 → ZMod 11 := rotFn t c
  have hle : rowKey H ≤ rowKey (relabelGraph H 1 cf) := hle
  have hz : cf (fin8 0) = 0 := by
    simp only [cf, rotFn]
    rw [ite_eq_right (fin8_ne (by norm_num) (by omega) (by omega))]
  have hgt : bm (relabelGraph H 1 cf) (fin8 0) (fin8 t) = rot (bm H (fin8 0) (fin8 t)) c := by
    refine maskOf_eq_rot hc fun d => ?_
    rw [mem_blk_relabel hf.shift, hz]
    simp only [cf, rotFn, ite_true, Equiv.Perm.one_apply]
    rw [sub_zero, sub_eq_add_neg]
  have hgj : ∀ j, 1 ≤ j → j ≤ 7 → j ≠ t →
      bm (relabelGraph H 1 cf) (fin8 0) (fin8 j) = bm H (fin8 0) (fin8 j) := by
    intro j hj1 hj7 hjt
    have hcj : cf (fin8 j) = 0 := by
      simp only [cf, rotFn]
      rw [ite_eq_right (fin8_ne (by omega) (by omega) hjt)]
    unfold bm
    congr 1
    ext d
    rw [mem_blk_relabel hf.shift, hz, hcj]
    simp
  have := key7_digit (f := fun j => bm H (fin8 0) (fin8 j))
    (g := fun j => bm (relabelGraph H 1 cf) (fin8 0) (fin8 j)) h1 h7 hgj hle
  rw [← hgt]
  exact this

/-- The first row after interchanging the orbits `t − 1` and `t`. -/
theorem bm_swap_row (hf : StdFits sp H) {t : ℕ} (ht2 : 2 ≤ t) (ht : t < 8) {j : ℕ} (hj : j < 8) :
    bm (relabelGraph H (Equiv.swap (fin8 (t - 1)) (fin8 t)) 0) (fin8 0) (fin8 j) =
      bm H (fin8 0) (fin8 (sw t j)) := by
  unfold bm
  congr 1
  ext d
  rw [mem_blk_relabel hf.shift, swap_fin8 ht2 ht hj, swap_fin8 ht2 ht (by norm_num : 0 < 8)]
  have h0 : sw t 0 = 0 := by
    unfold sw
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h0]
  simp

/-- If interchanging the orbits `t − 1` and `t` does not give a smaller first row, their blocks
are in order. -/
theorem twin_sorted_of (hf : StdFits sp H) (htw : twinOK sp = true) {t : ℕ} (ht : t < 8)
    (htwin : sp.twin[t]! = true)
    (hle : rowKey H ≤ rowKey (relabelGraph H (Equiv.swap (fin8 (t - 1)) (fin8 t)) 0)) :
    bm H (fin8 0) (fin8 (t - 1)) ≤ bm H (fin8 0) (fin8 t) := by
  obtain ⟨ht2, -⟩ := twinOK_apply htw ht htwin
  have hg : ∀ j, j < 8 → bm (relabelGraph H (Equiv.swap (fin8 (t - 1)) (fin8 t)) 0) (fin8 0)
      (fin8 j) = bm H (fin8 0) (fin8 (sw t j)) := by
    intro j hj
    unfold bm
    congr 1
    ext d
    rw [mem_blk_relabel hf.shift, swap_fin8 ht2 ht hj, swap_fin8 ht2 ht (by norm_num : 0 < 8)]
    have h0 : sw t 0 = 0 := by
      unfold sw
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h0]
    simp
  refine key7_swap (f := fun j => bm H (fin8 0) (fin8 j))
    (g := fun j => bm (relabelGraph H (Equiv.swap (fin8 (t - 1)) (fin8 t)) 0) (fin8 0) (fin8 j))
    ht2 (by omega) ?_ ?_ ?_ hle
  · show bm _ (fin8 0) (fin8 t) = _
    rw [hg t ht]
    unfold sw
    rw [ite_eq_left rfl]
  · show bm _ (fin8 0) (fin8 (t - 1)) = _
    rw [hg (t - 1) (by omega)]
    unfold sw
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  · intro j hj1 hj7 hjt hjt'
    show bm _ (fin8 0) (fin8 j) = _
    rw [hg j (by omega)]
    unfold sw
    rw [ite_eq_right hjt, ite_eq_right hjt']

end Std

end SRG88O5O11
