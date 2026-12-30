import GraphCert.SAT.Dimacs
import GraphCert.Text

/-!
# Reading DIMACS text, and the round trip

`parseDimacs` reads the text of a `.cnf` file as the format prescribes.  Lines which are empty or start with `c`
(comments) are skipped.  The first other line is the header `p cnf V C`.  Every further line is one clause
`l₁ … lₖ 0`: nonzero integers, ended by `0`, where `v > 0` is the variable `v - 1` and `-v` its negation
(`litOfInt`).  The result is the two numbers of the header and the formula, its clauses in the order of the lines.

`parseDimacs_serializeDimacs`: reading the text which `serializeDimacs` prints gives back the two numbers and the
formula.  The file which the referee commands hand to cake_lpr is that text (the programs `Emit*.lean`), so it is
the formula of the theorem, read the way `parseDimacs` reads; what remains to compare, by reading, is that
cake_lpr reads DIMACS the same way.
-/

namespace GraphCert
namespace Dimacs

open GraphCert.Sat GraphCert.Text

/-- A literal token: a nonzero integer (`litOfInt`). -/
def readLit (t : List Char) : Option (Literal Nat) :=
  match readInt t with
  | some i => if i = 0 then none else some (litOfInt i)
  | none => none

/-- The tokens of a clause line: literals, ended by the token `0`. -/
def readClause : List (List Char) → Option (CNF.Clause Nat)
  | [] => none
  | [t] => if t = ['0'] then some [] else none
  | t :: u :: ts => do
    let l ← readLit t
    let c ← readClause (u :: ts)
    pure (l :: c)

/-- A line which the reader skips: an empty line or a comment line (first character `c`). -/
def skipped (l : List Char) : Bool := l.isEmpty || l.head? == some 'c'

/-- **DIMACS text** as the format prescribes: the two numbers of the header `p cnf V C` and the formula. -/
def parseDimacs (s : String) : Option (Nat × Nat × CNF Nat) :=
  match (split '\n' s.toList).filter (fun l => !skipped l) with
  | [] => none
  | h :: ls =>
    match tokens h with
    | [p, f, v, c] =>
      if p = ['p'] ∧ f = ['c', 'n', 'f'] then do
        let v ← readNat v
        let c ← readNat c
        let cls ← ls.mapM fun l => readClause (tokens l)
        pure (v, c, ⟨cls.toArray⟩)
      else none
    | _ => none

/-! ### The round trip -/

theorem toList_litToString (l : Literal Nat) :
    (litToString l).toList = (if l.2 then [] else ['-']) ++ Nat.toDigits 10 (l.1 + 1) := by
  unfold litToString
  split <;> simp [String.toList_append, *]

theorem litOfInt_pos (v : Nat) : litOfInt ((v + 1 : Nat) : Int) = (v, true) := by
  unfold litOfInt
  rw [ite_eq_right (by omega)]
  simp only [Prod.mk.injEq, and_true]
  omega

theorem litOfInt_neg (v : Nat) : litOfInt (-((v + 1 : Nat) : Int)) = (v, false) := by
  unfold litOfInt
  rw [ite_eq_left (by omega)]
  simp only [Prod.mk.injEq, and_true]
  omega

theorem readLit_litToString (l : Literal Nat) : readLit (litToString l).toList = some l := by
  obtain ⟨v, b⟩ := l
  rw [toList_litToString]
  cases b with
  | true =>
    simp only [ite_true, List.nil_append, readLit, readInt_ofNat_toDigits]
    rw [ite_eq_right (by omega), litOfInt_pos]
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.singleton_append, readLit, readInt_neg_toDigits]
    rw [ite_eq_right (by omega), litOfInt_neg]

/-- The characters of a literal token: digits and perhaps a `-` in front. -/
theorem not_mem_litToString {x : Char} (hd : x.isDigit = false) (hm : x ≠ '-') (l : Literal Nat) :
    x ∉ (litToString l).toList := by
  rw [toList_litToString]
  have := not_mem_toDigits_of_not_digit (n := l.1 + 1) hd
  split <;> simp [this, hm]

theorem litToString_ne_nil (l : Literal Nat) : (litToString l).toList ≠ [] := by
  rw [toList_litToString]
  simp [Nat.toDigits_ne_nil]

theorem readClause_tokens (c : CNF.Clause Nat) :
    readClause (c.map (fun l => (litToString l).toList) ++ [['0']]) = some c := by
  induction c with
  | nil => simp [readClause]
  | cons l c ih =>
    cases c with
    | nil => simp [readClause, readLit_litToString]
    | cons l' c' =>
      simp only [List.map_cons, List.cons_append] at ih ⊢
      simp [readClause, readLit_litToString, ih]

/-- The words of a clause line: its literal tokens and `0`. -/
def clauseWords (c : CNF.Clause Nat) : List (List Char) := c.map (fun l => (litToString l).toList) ++ [['0']]

theorem toList_clauseToLine (c : CNF.Clause Nat) : (clauseToLine c).toList = [' '].intercalate (clauseWords c) := by
  simp [clauseToLine, clauseWords, String.toList_intercalate, List.map_append, Function.comp_def]

theorem tokens_clauseToLine (c : CNF.Clause Nat) : tokens (clauseToLine c).toList = clauseWords c := by
  rw [toList_clauseToLine, tokens_intercalate]
  intro w hw
  simp only [clauseWords, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨l, -, rfl⟩ | rfl
  · exact ⟨litToString_ne_nil l, not_mem_litToString (by decide) (by decide) l⟩
  · simp

theorem readClause_clauseToLine (c : CNF.Clause Nat) : readClause (tokens (clauseToLine c).toList) = some c := by
  rw [tokens_clauseToLine, clauseWords, readClause_tokens]

/-- A clause line holds only digits, `-` and spaces. -/
theorem not_mem_clauseToLine {x : Char} (hd : x.isDigit = false) (hm : x ≠ '-') (hs : x ≠ ' ')
    (c : CNF.Clause Nat) : x ∉ (clauseToLine c).toList := by
  rw [toList_clauseToLine]
  refine not_mem_intercalate (fun e => hs e.symm) fun w hw => ?_
  simp only [clauseWords, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨l, -, rfl⟩ | rfl
  · exact not_mem_litToString hd hm l
  · intro e
    simp only [List.mem_singleton] at e
    subst e
    simp at hd

theorem clauseToLine_ne_nil (c : CNF.Clause Nat) : (clauseToLine c).toList ≠ [] := by
  intro h
  have := tokens_clauseToLine c
  rw [h, tokens_nil] at this
  simp [clauseWords] at this

theorem skipped_clauseToLine (c : CNF.Clause Nat) : skipped (clauseToLine c).toList = false := by
  have hne := clauseToLine_ne_nil c
  have hc : 'c' ∉ (clauseToLine c).toList := not_mem_clauseToLine (by decide) (by decide) (by decide) c
  cases h : (clauseToLine c).toList with
  | nil => exact absurd h hne
  | cons a as =>
    have : a ≠ 'c' := fun e => hc (by rw [h, e]; exact List.mem_cons_self)
    simp [skipped, this]

/-- The characters of the header line `p cnf V C`. -/
def headerChars (nvars nclauses : Nat) : List Char :=
  ['p'] ++ ' ' :: (['c', 'n', 'f'] ++ ' ' :: (Nat.toDigits 10 nvars ++ ' ' :: Nat.toDigits 10 nclauses))

theorem toList_serializeDimacs (nvars nclauses : Nat) (F : CNF Nat) :
    (serializeDimacs nvars nclauses F).toList =
      headerChars nvars nclauses ++ '\n' :: F.clauses.toList.flatMap fun c => (clauseToLine c).toList ++ ['\n'] := by
  have h1 : (toString "p cnf ").toList = ['p', ' ', 'c', 'n', 'f', ' '] := by decide
  have h2 : (toString " ").toList = [' '] := by decide
  have h3 : (toString "\n").toList = ['\n'] := by decide
  have h4 : "\n".toList = ['\n'] := by decide
  simp [serializeDimacs, headerChars, String.toList_append, String.toList_join, flatMap_toList_map, h1, h2, h3, h4]

theorem tokens_headerChars (nvars nclauses : Nat) :
    tokens (headerChars nvars nclauses) =
      [['p'], ['c', 'n', 'f'], Nat.toDigits 10 nvars, Nat.toDigits 10 nclauses] := by
  have hd (n : Nat) : Nat.toDigits 10 n ≠ [] ∧ ' ' ∉ Nat.toDigits 10 n :=
    ⟨Nat.toDigits_ne_nil, not_mem_toDigits_of_not_digit (by decide)⟩
  simp only [headerChars, tokens_append_space, tokens_of_word _ (hd nvars).1 (hd nvars).2,
    tokens_of_word _ (hd nclauses).1 (hd nclauses).2, tokens_of_word ['p'] (by simp) (by simp),
    tokens_of_word ['c', 'n', 'f'] (by simp) (by simp)]
  rfl

theorem newline_not_mem_headerChars (nvars nclauses : Nat) : '\n' ∉ headerChars nvars nclauses := by
  have h (n : Nat) := not_mem_toDigits_of_not_digit (n := n) (c := '\n') (by decide)
  simp [headerChars, h]

/-- **The round trip.**  Reading the DIMACS text of a formula gives back the formula and the header numbers. -/
theorem parseDimacs_serializeDimacs (nvars nclauses : Nat) (F : CNF Nat) :
    parseDimacs (serializeDimacs nvars nclauses F) = some (nvars, nclauses, F) := by
  have hlines : (split '\n' (serializeDimacs nvars nclauses F).toList).filter (fun l => !skipped l) =
      headerChars nvars nclauses :: F.clauses.toList.map fun c => (clauseToLine c).toList := by
    rw [toList_serializeDimacs, split_append_sep, split_of_not_mem _ _ (newline_not_mem_headerChars _ _),
      split_flatMap _ _ _ fun c _ => not_mem_clauseToLine (by decide) (by decide) (by decide) c]
    have hH : skipped (headerChars nvars nclauses) = false := by simp [headerChars, skipped]
    have hC : F.clauses.toList.filter ((fun l => !skipped l) ∘ fun c => (clauseToLine c).toList) = F.clauses.toList :=
      List.filter_eq_self.mpr fun c _ => by simp [skipped_clauseToLine]
    have hE : skipped [] = true := rfl
    rw [List.singleton_append, List.filter_cons, List.filter_append, List.filter_map, hC]
    simp [hH, hE]
  have hm := mapM_eq_some_self ((fun l => readClause (tokens l)) ∘ fun c => (clauseToLine c).toList)
    (fun c => readClause_clauseToLine c) F.clauses.toList
  unfold parseDimacs
  rw [hlines]
  simp only [tokens_headerChars]
  cases F
  simp [readNat_toDigits, hm]

end Dimacs
end GraphCert
