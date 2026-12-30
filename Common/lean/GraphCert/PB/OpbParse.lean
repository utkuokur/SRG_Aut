import GraphCert.PB.Syntax
import GraphCert.Text

/-!
# Reading OPB text, and the round trip

`parseOpb` reads the text of an `.opb` file as the format prescribes.  Lines which are empty or start with `*`
(comments; the header line `* #variable= …` is one) are skipped.  Every other line is one constraint
`w₁ l₁ … wₖ lₖ >= b ;` or `w₁ l₁ … wₖ lₖ = b ;`: a weight is an integer with its sign (`+3`, `-2`), a literal is
`xN` (the variable `N`) or `~xN` (its negation), and the bound `b` is an integer.  The result is the list of the
constraints in the order of the lines.

`parseOpb_serializeWith`, `parseOpb_serialize`: reading the text which `serializeWith` (`serialize`) prints gives
back the formula.  The files which the referee commands hand to CakePB are that text (the programs `Emit*.lean`
of srg88 and `OctadsOPB.lean` of srg69), so they are the formulas of the theorems,
read the way `parseOpb` reads; what remains to compare, by reading, is that CakePB reads OPB the same way.
-/

namespace GraphCert
namespace PB

open GraphCert.Text

/-- A weight token: an integer with its sign, `+w` or `-w`. -/
def readWeight : List Char → Option Int
  | '+' :: l => (readNat l).map fun n => (n : Int)
  | '-' :: l => (readNat l).map fun n => -(n : Int)
  | _ => none

/-- A literal token: `xN` is the literal `N`, and `~xN` the literal `-N`, the negation of `xN`. -/
def readLiteral : List Char → Option Int
  | '~' :: 'x' :: l => (readNat l).map fun n => -(n : Int)
  | 'x' :: l => (readNat l).map fun n => (n : Int)
  | _ => none

/-- The tokens of a constraint line: pairs of a weight and a literal, then `>=` or `=`, the bound and `;`. -/
def readConstraint : List (List Char) → Option PBConstraint
  | [] => none
  | t :: rest =>
    if t = ['>', '='] ∨ t = ['='] then
      match rest with
      | [b, semi] => if semi = [';'] then (readInt b).map fun b => ⟨[], decide (t = ['=']), b⟩ else none
      | _ => none
    else
      match rest with
      | [] => none
      | x :: rest' => do
        let w ← readWeight t
        let x ← readLiteral x
        let c ← readConstraint rest'
        pure { c with terms := ⟨x, w⟩ :: c.terms }

/-- A line which the reader skips: an empty line or a comment line (first character `*`). -/
def skipped (l : List Char) : Bool := l.isEmpty || l.head? == some '*'

/-- **OPB text** as the format prescribes: the constraints, one per line which is not skipped. -/
def parseOpb (s : String) : Option (List PBConstraint) :=
  ((split '\n' s.toList).filter fun l => !skipped l).mapM fun l => readConstraint (tokens l)

/-! ### The round trip -/

/-- The characters of a weight token. -/
def weightChars (w : Int) : List Char := (if w < 0 then '-' else '+') :: Nat.toDigits 10 w.natAbs

/-- The characters of a literal token. -/
def literalChars (x : Int) : List Char := (if x < 0 then ['~', 'x'] else ['x']) ++ Nat.toDigits 10 x.natAbs

theorem toList_termText (t : SignedTerm) :
    (termText t).toList = weightChars t.weight ++ ' ' :: literalChars t.literal := by
  have hs : (toString " ").toList = [' '] := by decide
  have hp : (toString "+").toList = ['+'] := by decide
  have ht : (toString "~x").toList = ['~', 'x'] := by decide
  have hx : (toString "x").toList = ['x'] := by decide
  unfold termText weightChars literalChars
  by_cases hw : t.weight < 0 <;> by_cases hl : t.literal < 0 <;>
    simp [hw, hl, String.toList_append, toList_repr_int, hs, hp, ht, hx]

theorem readWeight_weightChars (w : Int) : readWeight (weightChars w) = some w := by
  unfold weightChars
  by_cases hw : w < 0
  · simp [hw, readWeight, readNat_toDigits]
    omega
  · simp [hw, readWeight, readNat_toDigits]
    omega

theorem readLiteral_literalChars (x : Int) : readLiteral (literalChars x) = some x := by
  unfold literalChars
  by_cases hx : x < 0
  · simp [hx, readLiteral, readNat_toDigits]
    omega
  · simp [hx, readLiteral, readNat_toDigits]
    omega

theorem digits_word (n : Nat) {x : Char} (hx : x.isDigit = false) : x ∉ Nat.toDigits 10 n :=
  not_mem_toDigits_of_not_digit hx

theorem weightChars_word (w : Int) : weightChars w ≠ [] ∧ ' ' ∉ weightChars w := by
  unfold weightChars
  refine ⟨by simp, ?_⟩
  have := digits_word w.natAbs (x := ' ') (by decide)
  split <;> simp [this]

theorem literalChars_word (x : Int) : literalChars x ≠ [] ∧ ' ' ∉ literalChars x := by
  unfold literalChars
  refine ⟨by split <;> simp, ?_⟩
  have := digits_word x.natAbs (x := ' ') (by decide)
  split <;> simp [this]

theorem tokens_termText (t : SignedTerm) :
    tokens (termText t).toList = [weightChars t.weight, literalChars t.literal] := by
  rw [toList_termText, tokens_append_space, tokens_of_word _ (weightChars_word _).1 (weightChars_word _).2,
    tokens_of_word _ (literalChars_word _).1 (literalChars_word _).2]
  rfl

/-- The characters of the relation of a constraint: `=` for an equation, `>=` otherwise. -/
def relChars (equal : Bool) : List Char := if equal then ['='] else ['>', '=']

/-- The tokens of a constraint line. -/
def constraintTokens (c : PBConstraint) : List (List Char) :=
  c.terms.flatMap (fun t => [weightChars t.weight, literalChars t.literal]) ++
    [relChars c.equal, c.bound.repr.toList, [';']]

theorem toList_constraintText (c : PBConstraint) :
    (constraintText c).toList =
      [' '].intercalate (c.terms.map fun t => (termText t).toList) ++
        ' ' :: (relChars c.equal ++ ' ' :: (c.bound.repr.toList ++ ' ' :: [';'])) := by
  have h1 : (toString " = ").toList = [' ', '=', ' '] := by decide
  have h2 : (toString " >= ").toList = [' ', '>', '=', ' '] := by decide
  have h3 : (toString " ;").toList = [' ', ';'] := by decide
  unfold constraintText relChars
  split <;> simp [String.toList_append, String.toList_intercalate, Function.comp_def, h1, h2, h3]

theorem tokens_constraintText (c : PBConstraint) : tokens (constraintText c).toList = constraintTokens c := by
  have hb : c.bound.repr.toList ≠ [] ∧ ' ' ∉ c.bound.repr.toList := by
    rw [toList_repr_int]
    have := digits_word c.bound.natAbs (x := ' ') (by decide)
    refine ⟨by simp [Nat.toDigits_ne_nil], ?_⟩
    split <;> simp [this]
  have hr : relChars c.equal ≠ [] ∧ ' ' ∉ relChars c.equal := by unfold relChars; split <;> simp
  rw [toList_constraintText, tokens_append_space, tokens_append_space, tokens_append_space,
    tokens_of_word _ hr.1 hr.2, tokens_of_word _ hb.1 hb.2, tokens_of_word [';'] (by simp) (by simp),
    tokens_intercalate_flatMap, List.flatMap_map]
  simp only [constraintTokens, tokens_termText]
  rfl

theorem weightChars_not_rel (w : Int) : ¬(weightChars w = ['>', '='] ∨ weightChars w = ['=']) := by
  unfold weightChars
  split <;> simp

/-- One step of `readConstraint` on a token which is not a relation: a weight, then a literal. -/
theorem readConstraint_cons (w x : List Char) (rest : List (List Char)) (hw : ¬(w = ['>', '='] ∨ w = ['='])) :
    readConstraint (w :: x :: rest) = (do
      let w ← readWeight w
      let x ← readLiteral x
      let c ← readConstraint rest
      pure { c with terms := ⟨x, w⟩ :: c.terms }) := by
  rw [readConstraint.eq_def]
  simp only [hw, ite_false]

/-- The end of a constraint line: the relation, the bound and `;`. -/
theorem readConstraint_end (equal : Bool) (bound : Int) :
    readConstraint [relChars equal, bound.repr.toList, [';']] = some ⟨[], equal, bound⟩ := by
  cases equal <;> simp [readConstraint, relChars, readInt_repr]

/-- The terms in front of the end of a line. -/
theorem readConstraint_terms (ts : List SignedTerm) (tail : List (List Char)) (c : PBConstraint)
    (h : readConstraint tail = some c) :
    readConstraint (ts.flatMap (fun t => [weightChars t.weight, literalChars t.literal]) ++ tail) =
      some { c with terms := ts ++ c.terms } := by
  induction ts with
  | nil => simpa using h
  | cons t ts ih =>
    rw [List.flatMap_cons, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      readConstraint_cons _ _ _ (weightChars_not_rel _)]
    simp [readWeight_weightChars, readLiteral_literalChars, ih]

theorem readConstraint_constraintTokens (c : PBConstraint) : readConstraint (constraintTokens c) = some c := by
  have := readConstraint_terms c.terms _ _ (readConstraint_end c.equal c.bound)
  rw [constraintTokens, this]
  simp

theorem readConstraint_constraintText (c : PBConstraint) :
    readConstraint (tokens (constraintText c).toList) = some c := by
  rw [tokens_constraintText, readConstraint_constraintTokens]

/-- A constraint line holds no newline and no `*`. -/
theorem not_mem_constraintText {x : Char} (hd : x.isDigit = false) (h1 : x ≠ ' ') (h2 : x ≠ '-') (h3 : x ≠ '+')
    (h4 : x ≠ '~') (h5 : x ≠ 'x') (h6 : x ≠ '>') (h7 : x ≠ '=') (h8 : x ≠ ';') (c : PBConstraint) :
    x ∉ (constraintText c).toList := by
  rw [toList_constraintText]
  have hdig (n : Nat) : x ∉ Nat.toDigits 10 n := digits_word n hd
  have hw (w : Int) : x ∉ weightChars w := by unfold weightChars; split <;> simp [*]
  have hl (l : Int) : x ∉ literalChars l := by unfold literalChars; split <;> simp [*]
  have hr : x ∉ relChars c.equal := by unfold relChars; split <;> simp [*]
  have hb : x ∉ c.bound.repr.toList := by rw [toList_repr_int]; split <;> simp [*]
  simp only [List.mem_append, List.mem_cons, not_or]
  refine ⟨not_mem_intercalate (fun e => h1 e.symm) fun w hw' => ?_, h1, hr, h1, hb, h1, by simpa using h8⟩
  simp only [List.mem_map] at hw'
  obtain ⟨t, -, rfl⟩ := hw'
  rw [toList_termText]
  simp [hw, hl, h1]

theorem constraintText_ne_nil (c : PBConstraint) : (constraintText c).toList ≠ [] := by
  rw [toList_constraintText]
  simp

theorem skipped_constraintText (c : PBConstraint) : skipped (constraintText c).toList = false := by
  have hs : '*' ∉ (constraintText c).toList :=
    not_mem_constraintText (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c
  cases h : (constraintText c).toList with
  | nil => exact absurd h (constraintText_ne_nil c)
  | cons a as =>
    have : a ≠ '*' := fun e => hs (by rw [h, e]; exact List.mem_cons_self)
    simp [skipped, this]

theorem toList_headerOf (n : Nat) (L : List PBConstraint) :
    (headerOf n L).toList =
      ['*', ' ', '#', 'v', 'a', 'r', 'i', 'a', 'b', 'l', 'e', '=', ' '] ++ Nat.toDigits 10 n ++
        [' ', '#', 'c', 'o', 'n', 's', 't', 'r', 'a', 'i', 'n', 't', '=', ' '] ++ Nat.toDigits 10 L.length ++
        [' ', '#', 'e', 'q', 'u', 'a', 'l', '=', ' '] ++ Nat.toDigits 10 (countEqual L) ++
        [' ', 'i', 'n', 't', 's', 'i', 'z', 'e', '=', ' ', '6', '4'] := by
  have h1 : (toString "* #variable= ").toList = ['*', ' ', '#', 'v', 'a', 'r', 'i', 'a', 'b', 'l', 'e', '=', ' '] := by
    decide
  have h2 : (toString " #constraint= ").toList =
      [' ', '#', 'c', 'o', 'n', 's', 't', 'r', 'a', 'i', 'n', 't', '=', ' '] := by
    decide
  have h3 : (toString " #equal= ").toList = [' ', '#', 'e', 'q', 'u', 'a', 'l', '=', ' '] := by decide
  have h4 : (toString " intsize= 64").toList = [' ', 'i', 'n', 't', 's', 'i', 'z', 'e', '=', ' ', '6', '4'] := by decide
  simp [headerOf, String.toList_append, h1, h2, h3, h4]

theorem newline_not_mem_headerOf (n : Nat) (L : List PBConstraint) : '\n' ∉ (headerOf n L).toList := by
  have h (m : Nat) : '\n' ∉ Nat.toDigits 10 m := digits_word m (by decide)
  rw [toList_headerOf]
  simp [h]

theorem skipped_headerOf (n : Nat) (L : List PBConstraint) : skipped (headerOf n L).toList = true := by
  rw [toList_headerOf]
  simp [skipped]

theorem toList_serializeWith (n : Nat) (L : List PBConstraint) :
    (serializeWith n L).toList =
      (headerOf n L).toList ++ '\n' :: L.flatMap fun c => (constraintText c).toList ++ ['\n'] := by
  have h : "\n".toList = ['\n'] := by decide
  simp [serializeWith, String.toList_append, String.toList_join, flatMap_toList_map, h]

/-- **The round trip.**  Reading the OPB text of a formula gives back the formula. -/
theorem parseOpb_serializeWith (n : Nat) (L : List PBConstraint) :
    parseOpb (serializeWith n L) = some L := by
  have hlines : (split '\n' (serializeWith n L).toList).filter (fun l => !skipped l) =
      L.map fun c => (constraintText c).toList := by
    rw [toList_serializeWith, split_append_sep, split_of_not_mem _ _ (newline_not_mem_headerOf _ _),
      split_flatMap _ _ _ fun c _ => not_mem_constraintText (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) c]
    have hC : L.filter ((fun l => !skipped l) ∘ fun c => (constraintText c).toList) = L :=
      List.filter_eq_self.mpr fun c _ => by simp [skipped_constraintText]
    have hE : skipped [] = true := rfl
    rw [List.singleton_append, List.filter_cons, List.filter_append, List.filter_map, hC]
    simp [skipped_headerOf, hE]
  unfold parseOpb
  rw [hlines]
  exact mapM_map_eq_some (fun c => (constraintText c).toList) (fun l => readConstraint (tokens l))
    (fun c => readConstraint_constraintText c) L

/-- **The round trip** for `serialize`, the text with the largest variable in the header. -/
theorem parseOpb_serialize (L : List PBConstraint) :
    parseOpb (serialize L) = some L :=
  parseOpb_serializeWith _ L

end PB
end GraphCert
