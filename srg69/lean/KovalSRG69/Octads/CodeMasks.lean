import KovalSRG69.Octads.Masks

/-!
# The concrete code in masks

The generator rows as masks (`rowMask`, checked bit by bit against `row` by the kernel), membership by twelve parity
checks (`inCodeB_iff`), the codewords as the xor-combinations of the rows (`ofMask_xorSpan`), and the list `octMasks`
of the 759 octads: `m ∈ octMasks ↔ m < 2^24 ∧ IsOctad (ofMask m)`, without repetitions.
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory





theorem testBit_rowMask : ∀ i : Fin 12, ∀ j : Fin 24, (rowMask i).testBit j = decide (row i j = 1) := by
  decide

theorem ofMask_rowMask (i : Fin 12) : ofMask (rowMask i) = support (row i) := by
  ext j
  rw [mem_ofMask, testBit_rowMask, decide_eq_true_iff]
  simp [support]

theorem rowMask_lt (i : ℕ) : rowMask i < 2 ^ 24 := by
  unfold rowMask
  rcases Nat.lt_or_ge i 12 with h | h
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ _ (by simp [rowMasks]; omega)]
    norm_num



theorem inCodeB_iff (m : ℕ) : inCodeB m = true ↔ wordOf (ofMask m) ∈ extendedBinaryGolayConcrete := by
  rw [mem_concrete_iff]
  have key : ∀ i : Fin 12, dot (wordOf (ofMask m)) (row i) = ((pop24 (m &&& rowMask i) : ℕ) : ZMod 2) := fun i => by
    rw [← wordOf_support (row i), dot_wordOf, ← ofMask_rowMask, ← ofMask_land, card_ofMask]
  simp only [inCodeB, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h i
    rw [key, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
    exact h i i.2
  · intro h i hi
    have := h ⟨i, hi⟩
    rw [key, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at this
    exact this

/-! ### The codewords -/





theorem xorSpanAux_lt (msg : ℕ) : ∀ k, xorSpanAux msg k < 2 ^ 24
  | 0 => by simp [xorSpanAux]
  | k + 1 => by
    unfold xorSpanAux
    refine Nat.xor_lt_two_pow (xorSpanAux_lt msg k) ?_
    split_ifs
    · exact rowMask_lt k
    · norm_num

theorem xorSpan_lt (msg : ℕ) : xorSpan msg < 2 ^ 24 := xorSpanAux_lt msg 12

/-- The message as a vector. -/
def msgVec (msg : ℕ) : Msg := fun i => if msg.testBit i then 1 else 0

theorem support_add (x y : BinWord 24) : support (x + y) = symmDiff (support x) (support y) := by
  ext i
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, Pi.add_apply]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x i) with h | h <;>
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (y i) with h' | h' <;> simp [h, h']

theorem ofMask_xorSpanAux (msg : ℕ) : ∀ k, k ≤ 12 →
    ofMask (xorSpanAux msg k) =
      support (∑ i ∈ (univ : Finset (Fin 12)).filter (fun i : Fin 12 => (i : ℕ) < k), msgVec msg i • row i)
  | 0, _ => by
    ext j
    simp [xorSpanAux, mem_ofMask, support]
  | k + 1, hk => by
    have hk' : k < 12 := by omega
    have hsplit : (univ : Finset (Fin 12)).filter (fun i : Fin 12 => (i : ℕ) < k + 1) =
        insert ⟨k, hk'⟩ ((univ : Finset (Fin 12)).filter (fun i : Fin 12 => (i : ℕ) < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp), support_add, ← ofMask_xorSpanAux msg k (by omega)]
    show ofMask (xorSpanAux msg k ^^^ (if msg.testBit k then rowMask k else 0)) = _
    rw [ofMask_xor, symmDiff_comm]
    congr 1
    simp only [msgVec]
    split_ifs with h
    · rw [one_smul]
      exact ofMask_rowMask ⟨k, hk'⟩
    · rw [zero_smul]
      ext j
      simp [mem_ofMask, support]

theorem ofMask_xorSpan (msg : ℕ) : ofMask (xorSpan msg) = support (encode (msgVec msg)) := by
  rw [xorSpan, ofMask_xorSpanAux msg 12 le_rfl, encode_eq_sum]
  congr 1

theorem isOctad_xorSpan {msg : ℕ} (h : pop24 (xorSpan msg) = 8) : IsOctad (ofMask (xorSpan msg)) := by
  refine ⟨?_, by rw [card_ofMask, h]⟩
  rw [ofMask_xorSpan, wordOf_support]
  exact ⟨_, rfl⟩

/-- The first twelve coordinates of an encoded word are its message. -/
theorem encode_left' (v : Msg) (i : Fin 12) : encode v ⟨i, by omega⟩ = v i := by
  simp [encode]

/-- **A codeword is the xor-span of its first twelve bits** (the code is systematic). -/
theorem xorSpan_toMask_mod {T : Finset (Fin 24)} (hT : wordOf T ∈ extendedBinaryGolayConcrete) :
    xorSpan (toMask T % 4096) = toMask T := by
  obtain ⟨v, hv⟩ := hT
  have hmsg : msgVec (toMask T % 4096) = v := by
    funext i
    have hb : (toMask T % 4096).testBit i = (toMask T).testBit i := by
      rw [show (4096 : ℕ) = 2 ^ 12 from rfl, Nat.testBit_mod_two_pow]
      simp [i.2]
    have hiT : (toMask T).testBit i = true ↔ v i = 1 := by
      rw [testBit_toMask]
      constructor
      · rintro ⟨j, hj, hji⟩
        have hj' : j = ⟨i, by omega⟩ := Fin.ext hji
        rw [hj'] at hj
        have := congrFun hv ⟨i, by omega⟩
        rw [encode_left'] at this
        rw [this]
        simp [wordOf, hj]
      · intro h
        refine ⟨⟨i, by omega⟩, ?_, rfl⟩
        have := congrFun hv ⟨i, by omega⟩
        rw [encode_left', h] at this
        by_contra hn
        simp [wordOf, hn] at this
    simp only [msgVec, hb]
    by_cases h : v i = 1
    · simp [hiT.2 h, h]
    · have h0 : v i = 0 := by
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (v i) with h' | h'
        · exact h'
        · exact absurd h' h
      have : (toMask T).testBit i = false := by
        cases hc : (toMask T).testBit i
        · rfl
        · exact absurd (hiT.1 hc) h
      simp [this, h0]
  rw [← toMask_ofMask (xorSpan_lt _), ofMask_xorSpan, hmsg, hv, support_wordOf]

/-- The message (first twelve bits) of an octad: its variable in the formulas is this number plus one. -/
def octMsg (T : Finset (Fin 24)) : ℕ := toMask T % 4096

theorem octMsg_lt (T : Finset (Fin 24)) : octMsg T < 4096 := Nat.mod_lt _ (by norm_num)

theorem octMsg_injective {T T' : Finset (Fin 24)} (hT : wordOf T ∈ extendedBinaryGolayConcrete)
    (hT' : wordOf T' ∈ extendedBinaryGolayConcrete) (h : octMsg T = octMsg T') : T = T' := by
  apply toMask_injective
  rw [← xorSpan_toMask_mod hT, ← xorSpan_toMask_mod hT']
  exact congrArg xorSpan h

theorem ofMask_xorSpan_octMsg {T : Finset (Fin 24)} (hT : wordOf T ∈ extendedBinaryGolayConcrete) :
    ofMask (xorSpan (octMsg T)) = T := by
  rw [octMsg, xorSpan_toMask_mod hT, ofMask_toMask]

end KovalSRG69.Octads
