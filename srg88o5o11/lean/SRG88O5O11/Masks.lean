import SRG88O5O11.Blocks
import SRG88Check

/-!
# Subsets of `ZMod 11` as bit masks

The search program (`SRG88Check`) represents a subset of `ZMod 11` by a natural number below
`2048` and an element of `F_67` by a natural number below `67`.  This file links the two sides:

* `maskOf s`: the mask of a finset `s`, with `testBit_maskOf` and `maskOf_lt`;
* `popcount_maskOf`: the program's `popcount` is the cardinality;
* `cast_tr`: the program's table `tr`, cast to a field of characteristic 67, is the character sum
  `Σ_{d ∈ s} chi K k d`.
-/

namespace SRG88O5O11

open SRG88Check Finset

/-! ### Numbers from binary digits -/

/-- The number with the binary digits `f 0, …, f (n − 1)`. -/
def ofBitsN (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.bit (f 0) (ofBitsN (fun i => f (i + 1)) n)

theorem testBit_ofBitsN (n : ℕ) :
    ∀ (f : ℕ → Bool) (i : ℕ), (ofBitsN f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero =>
    intro f i
    simp [ofBitsN]
  | succ n ih =>
    intro f i
    cases i with
    | zero => simp [ofBitsN]
    | succ i => simp [ofBitsN, Nat.testBit_bit_succ, ih]

theorem ofBitsN_lt (n : ℕ) : ∀ f : ℕ → Bool, ofBitsN f n < 2 ^ n := by
  induction n with
  | zero =>
    intro f
    simp [ofBitsN]
  | succ n ih =>
    intro f
    have h := ih fun i => f (i + 1)
    simp only [ofBitsN, Nat.bit_val]
    rw [pow_succ]
    cases f 0 <;> simp <;> omega

/-! ### The mask of a finset -/

/-- The mask of a subset of `ZMod 11`: bit `d` is set iff `d` is in the set. -/
def maskOf (s : Finset (ZMod 11)) : ℕ := ofBitsN (fun d => decide ((d : ZMod 11) ∈ s)) 11

theorem testBit_maskOf (s : Finset (ZMod 11)) (d : ℕ) :
    (maskOf s).testBit d = (decide (d < 11) && decide ((d : ZMod 11) ∈ s)) :=
  testBit_ofBitsN 11 _ d

theorem maskOf_lt (s : Finset (ZMod 11)) : maskOf s < 2048 := ofBitsN_lt 11 _

theorem testBit_maskOf_val (s : Finset (ZMod 11)) (d : ZMod 11) :
    (maskOf s).testBit d.val = decide (d ∈ s) := by
  rw [testBit_maskOf, ZMod.natCast_zmod_val]
  simp [ZMod.val_lt d]

/-- A sum over `0, …, 10` as a sum over `ZMod 11`. -/
theorem list_sum_range11 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range 11).map f).sum = ∑ d : ZMod 11, f d.val := by
  rw [sum_zmod11]
  show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map f).sum = _
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem length_filter_eq_sum (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length = (l.map fun d => if p d then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter, h, ih]
      omega
    · simp [List.filter, h, ih]

theorem popcount_maskOf (s : Finset (ZMod 11)) : popcount (maskOf s) = s.card := by
  unfold popcount
  rw [length_filter_eq_sum, list_sum_range11, card_eq_sum_ite]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [testBit_maskOf_val]
  simp

/-! ### The table of character sums -/

theorem getElem!_range_map (n : ℕ) (f : ℕ → ℕ) {i : ℕ} (h : i < n) :
    ((List.range n).toArray.map f)[i]! = f i := by
  simp [h]

theorem tr_eq_trSlow {m k : ℕ} (hm : m < 2048) (hk : k < 11) : tr m k = trSlow m k := by
  unfold tr trTab
  rw [getElem!_range_map _ _ (by omega)]
  have h1 : (m * 11 + k) / 11 = m := by omega
  have h2 : (m * 11 + k) % 11 = k := by omega
  rw [h1, h2]

section Field

variable (K : Type*) [Field K] [CharP K 67]

theorem cast_mod67 (a : ℕ) : ((a % 67 : ℕ) : K) = (a : K) :=
  cast_eq_of_mod K (Nat.mod_mod a 67)

/-- **The table `tr` is the character sum.** -/
theorem cast_tr (s : Finset (ZMod 11)) {k : ℕ} (hk : k < 11) :
    ((tr (maskOf s) k : ℕ) : K) = ∑ d ∈ s, chi K (k : ZMod 11) d := by
  rw [tr_eq_trSlow (maskOf_lt s) hk]
  unfold trSlow
  have hR : ∑ d ∈ s, chi K (k : ZMod 11) d =
      ∑ d : ZMod 11, if d ∈ s then chi K (k : ZMod 11) d else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR, cast_mod67, list_sum_range11, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [testBit_maskOf_val]
  by_cases hd : d ∈ s
  · simp only [hd, decide_true, ite_true]
    rw [cast_mod67, Nat.cast_pow, Nat.cast_ofNat, ← pow_eq_pow_mod _ (root_pow K)]
    simp only [chi, ZMod.val_natCast_of_lt hk]
  · simp [hd]

end Field

end SRG88O5O11
