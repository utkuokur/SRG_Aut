/-!
# Reading text: pieces, tokens, numbers

The readers of the formula files (`SAT/DimacsParse.lean`, `PB/OpbParse.lean`) take a file as a list of
characters.  `split sep` cuts it at every occurrence of `sep` (into lines at `'\n'`, into tokens at `' '`), and
`readNat`, `readInt` read a number in decimal digits.  The lemmas say that these undo the printing: `split`
undoes joining with the separator, `readNat` undoes `toString` on natural numbers, `readInt` on integers.

This file imports nothing.
-/

namespace GraphCert
namespace Text

/-- The pieces of `l` between the occurrences of `sep`: `k` occurrences give `k + 1` pieces. -/
def split (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: split sep cs
    else
      match split sep cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- The tokens of a line: the pieces between spaces which are not empty. -/
def tokens (l : List Char) : List (List Char) := (split ' ' l).filter (· ≠ [])

/-- A natural number in decimal digits; `none` unless `l` is a nonempty list of digits. -/
def readNat (l : List Char) : Option Nat :=
  if l ≠ [] ∧ l.all Char.isDigit then some (Nat.ofDigitChars 10 l 0) else none

/-- An integer in decimal digits, with the sign `-` in front if it is negative. -/
def readInt : List Char → Option Int
  | '-' :: l => (readNat l).map fun n => -(n : Int)
  | l => (readNat l).map fun n => (n : Int)

/-! ### Pieces and tokens -/

theorem split_ne_nil (sep : Char) (l : List Char) : split sep l ≠ [] := by
  cases l with
  | nil => simp [split]
  | cons c cs =>
    unfold split
    split
    · simp
    · split <;> simp

theorem split_of_not_mem (sep : Char) (l : List Char) (h : sep ∉ l) : split sep l = [l] := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have hcs : sep ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp [split, hc, ih hcs]

/-- Joining two pieces with the separator: the pieces of the whole are those of the two parts. -/
theorem split_append_sep (sep : Char) (a b : List Char) :
    split sep (a ++ sep :: b) = split sep a ++ split sep b := by
  induction a with
  | nil => simp [split]
  | cons c a ih =>
    by_cases hc : c = sep
    · simp [split, hc, ih]
    · obtain ⟨w, ws, hw⟩ : ∃ w ws, split sep a = w :: ws := by
        cases h : split sep a with
        | nil => exact absurd h (split_ne_nil sep a)
        | cons w ws => exact ⟨w, ws, rfl⟩
      simp [split, hc, ih, hw]

/-- Lines, each followed by the separator: the pieces are the lines and one empty piece after the last
separator. -/
theorem split_flatMap {α : Type} (sep : Char) (xs : List α) (f : α → List Char) (h : ∀ x ∈ xs, sep ∉ f x) :
    split sep (xs.flatMap fun x => f x ++ [sep]) = xs.map f ++ [[]] := by
  induction xs with
  | nil => simp [split]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append, split_append_sep,
      split_of_not_mem _ _ (h x List.mem_cons_self), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- A character which is neither the separator nor in any word is not in the words joined by the separator. -/
theorem not_mem_intercalate {x c : Char} {ws : List (List Char)} (hc : c ≠ x) (h : ∀ w ∈ ws, x ∉ w) :
    x ∉ [c].intercalate ws := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    cases ws with
    | nil => simpa using h w List.mem_cons_self
    | cons v vs =>
      rw [List.intercalate_cons_cons]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨h w List.mem_cons_self, fun e => hc e.symm⟩, ih fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem tokens_nil : tokens [] = [] := by simp [tokens, split]

theorem tokens_of_word (l : List Char) (h0 : l ≠ []) (h : ' ' ∉ l) : tokens l = [l] := by
  simp [tokens, split_of_not_mem _ _ h, h0]

theorem tokens_append_space (a b : List Char) : tokens (a ++ ' ' :: b) = tokens a ++ tokens b := by
  simp [tokens, split_append_sep, List.filter_append]

/-- The tokens of words joined by single spaces are the words. -/
theorem tokens_intercalate (ws : List (List Char)) (h : ∀ w ∈ ws, w ≠ [] ∧ ' ' ∉ w) :
    tokens ([' '].intercalate ws) = ws := by
  induction ws with
  | nil => simp [tokens_nil]
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have hws : ∀ v ∈ ws, v ≠ [] ∧ ' ' ∉ v := fun v hv => h v (List.mem_cons_of_mem _ hv)
    cases ws with
    | nil => simp [tokens_of_word w hw.1 hw.2]
    | cons v vs =>
      rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append, tokens_append_space,
        tokens_of_word w hw.1 hw.2, ih hws]
      rfl

/-! ### Numbers -/

theorem isDigit_of_mem_toDigits {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) : c.isDigit :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem readNat_toDigits (n : Nat) : readNat (Nat.toDigits 10 n) = some n := by
  have hd : (Nat.toDigits 10 n).all Char.isDigit = true :=
    List.all_eq_true.mpr fun c hc => isDigit_of_mem_toDigits hc
  simp [readNat, Nat.toDigits_ne_nil, hd, Nat.ofDigitChars_toDigits (by decide : 1 < 10) (by decide : 10 ≤ 10)]

theorem not_mem_toDigits_of_not_digit {n : Nat} {c : Char} (h : c.isDigit = false) : c ∉ Nat.toDigits 10 n :=
  fun hc => by simp [isDigit_of_mem_toDigits hc] at h

theorem readInt_ofNat_toDigits (n : Nat) : readInt (Nat.toDigits 10 n) = some (n : Int) := by
  obtain ⟨c, cs, hcs⟩ : ∃ c cs, Nat.toDigits 10 n = c :: cs := by
    cases h : Nat.toDigits 10 n with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hc : c ≠ '-' := by
    intro e
    have := isDigit_of_mem_toDigits (n := n) (c := c) (by rw [hcs]; exact List.mem_cons_self)
    rw [e] at this
    exact absurd this (by decide)
  have hr := readNat_toDigits n
  rw [hcs] at hr ⊢
  simp [readInt, hc, hr]

theorem readInt_neg_toDigits (n : Nat) : readInt ('-' :: Nat.toDigits 10 n) = some (-(n : Int)) := by
  simp [readInt, readNat_toDigits]

/-- The characters of an integer: its digits, with `-` in front if it is negative. -/
theorem toList_toString_int (i : Int) :
    (toString i).toList = (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs := by
  cases i with
  | ofNat n =>
    show (Nat.repr n).toList = _
    rw [Nat.toList_repr]
    simp
  | negSucc n =>
    show ("-" ++ Nat.repr (n + 1)).toList = _
    rw [String.toList_append, Nat.toList_repr]
    simp [Int.negSucc_lt_zero]

/-- The same for `Int.repr`, the form in which string interpolation leaves an integer. -/
theorem toList_repr_int (i : Int) : i.repr.toList = (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs :=
  toList_toString_int i

/-- The tokens of pieces joined by single spaces are the tokens of the pieces. -/
theorem tokens_intercalate_flatMap (ws : List (List Char)) : tokens ([' '].intercalate ws) = ws.flatMap tokens := by
  induction ws with
  | nil => simp [tokens_nil]
  | cons w ws ih =>
    cases ws with
    | nil => simp
    | cons v vs =>
      rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append, tokens_append_space, ih]
      simp [List.flatMap_cons]

/-- `readInt` undoes `toString` on integers. -/
theorem readInt_toString (i : Int) : readInt (toString i).toList = some i := by
  cases i with
  | ofNat n =>
    show readInt (Nat.repr n).toList = some _
    rw [Nat.toList_repr, readInt_ofNat_toDigits]
    rfl
  | negSucc n =>
    show readInt ("-" ++ Nat.repr (n + 1)).toList = some _
    rw [String.toList_append, Nat.toList_repr]
    show readInt ('-' :: Nat.toDigits 10 (n + 1)) = some _
    rw [readInt_neg_toDigits]
    simp [Int.negSucc_eq]

theorem readInt_repr (i : Int) : readInt i.repr.toList = some i := readInt_toString i

/-! ### Lists -/

theorem flatMap_toList_map {α : Type} (l : List α) (g : α → String) :
    (l.map g).flatMap String.toList = l.flatMap fun x => (g x).toList := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

theorem mapM_eq_some_self {α : Type} (f : α → Option α) (hf : ∀ x, f x = some x) (l : List α) :
    l.mapM f = some l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, hf, ih]

/-- Reading back what was printed, element by element. -/
theorem mapM_map_eq_some {α β : Type} (g : α → β) (f : β → Option α) (hf : ∀ x, f (g x) = some x)
    (l : List α) :
    (l.map g).mapM f = some l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, hf, ih]

end Text
end GraphCert
