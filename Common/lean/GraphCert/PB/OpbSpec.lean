import GraphCert.PB.OpbParse
import GraphCert.PB.Semantics
import PBCatcher.OPBSpecCore

/-!
# Our `PBUnsat` and an independent definition of the OPB format

The file `PBCatcher/OPBSpecCore.lean` is not ours: it is the specification of the project PB-Catcher (S. Szeider),
copied without a change.  Its predicate `OPBUnsat s` says of a text `s`: it is written in the OPB format, and its
constraints have no solution.  Here it is applied to the text which our printer writes and CakePB reads:

* `pbUnsat_of_opbUnsat`: if the printed text of `L` is unsatisfiable in that sense, then `PBUnsat L` holds, which is
  the hypothesis of the main theorems;
* `opbUnsat_of_pbUnsat`: the converse, if no literal of `L` is `0`.  (The variables of the format are `x1, x2, …`, so
  a text with `x0` is not in the format.)

Both follow from `readFile_serializeWith`, which says what the reader of PB-Catcher makes of the printed text.  No
other file uses this; it is for the reader who wants to compare our definition with one that is not ours.
-/

namespace GraphCert
namespace PB

open GraphCert.Text PBCatcher

/-! ### The same formula in the terms of PB-Catcher -/

/-- The name of the variable `n` in the printed text: `x` and the decimal digits of `n`. -/
def varName (n : Nat) : String := String.ofList ('x' :: Nat.toDigits 10 n)

/-- A term in the form of PB-Catcher. -/
def SignedTerm.toSpec (t : SignedTerm) : OPBSpec.RawTerm :=
  ⟨t.weight, decide (t.literal < 0), varName t.literal.natAbs⟩

/-- A constraint in the form of PB-Catcher. -/
def PBConstraint.toSpec (c : PBConstraint) : OPBSpec.Constraint :=
  ⟨c.terms.map SignedTerm.toSpec, if c.equal then .eq else .ge, c.bound⟩

/-- No literal of the formula is `0`, i.e. the variable `x0` does not occur. -/
def NoZeroLiteral (L : List PBConstraint) : Prop := ∀ c ∈ L, ∀ t ∈ c.terms, t.literal ≠ 0

/-! ### Numbers and names -/

theorem natOf?_toDigits (n : Nat) : OPBSpec.natOf? (Nat.toDigits 10 n) = some n := by
  have hd : (Nat.toDigits 10 n).all Char.isDigit = true :=
    List.all_eq_true.mpr fun c hc => isDigit_of_mem_toDigits hc
  have hf : (Nat.toDigits 10 n).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0 = n :=
    Nat.ofDigitChars_ten_toDigits
  have hn : (!(Nat.toDigits 10 n).isEmpty && (Nat.toDigits 10 n).all Char.isDigit) = true := by
    simp [hd, Nat.toDigits_ne_nil]
  rw [OPBSpec.natOf?, ite_eq_left hn, hf]

theorem intOf?_weightChars (w : Int) : OPBSpec.intOf? (weightChars w) = some w := by
  unfold weightChars
  by_cases hw : w < 0
  · simp [hw, OPBSpec.intOf?, natOf?_toDigits]
    omega
  · simp [hw, OPBSpec.intOf?, natOf?_toDigits]
    omega

/-- The digits of a number start with a digit, which is `0` only for the number `0`. -/
theorem toDigits_eq_cons (n : Nat) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c.isDigit = true ∧ (n ≠ 0 → c ≠ '0') := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · refine ⟨n.digitChar, [], Nat.toDigits_of_lt_base h, ?_, ?_⟩
      · exact isDigit_of_mem_toDigits (n := n) (by simp [Nat.toDigits_of_lt_base h])
      · intro h0
        have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨c, cs, hc, hd, h0⟩ := ih (n / 10) (by omega)
      refine ⟨c, cs ++ [(n % 10).digitChar], ?_, hd, fun _ => h0 (by omega)⟩
      rw [Nat.toDigits_of_base_le (by decide) (by omega), hc]
      rfl

theorem intOf?_repr (b : Int) : OPBSpec.intOf? b.repr.toList = some b := by
  rw [toList_repr_int]
  by_cases hb : b < 0
  · simp [hb, OPBSpec.intOf?, natOf?_toDigits]
    omega
  · obtain ⟨c, cs, hc, hd, -⟩ := toDigits_eq_cons b.natAbs
    have h1 : c ≠ '-' := by rintro rfl; exact absurd hd (by decide)
    have h2 : c ≠ '+' := by rintro rfl; exact absurd hd (by decide)
    have h := natOf?_toDigits b.natAbs
    rw [hc] at h
    simp [hb, hc, OPBSpec.intOf?, h1, h2, h]
    omega

theorem isVar_name (n : Nat) : OPBSpec.isVar ('x' :: Nat.toDigits 10 n) = decide (n ≠ 0) := by
  obtain ⟨c, cs, hc, hd, h0⟩ := toDigits_eq_cons n
  have hall : (c :: cs).all OPBSpec.isVarChar = true := by
    rw [← hc]
    exact List.all_eq_true.mpr fun d hd => by simp [OPBSpec.isVarChar, isDigit_of_mem_toDigits hd]
  by_cases hn : n = 0
  · subst hn
    decide
  · have hz : OPBSpec.isZeroXName ('x' :: c :: cs) = false := by simp [OPBSpec.isZeroXName, h0 hn]
    have hs : OPBSpec.isVarStart 'x' = true := by decide
    rw [hc]
    simp [OPBSpec.isVar, hs, hall, hz, hn]

theorem litOf?_literalChars (x : Int) :
    OPBSpec.litOf? (literalChars x) = if x = 0 then none else some (decide (x < 0), varName x.natAbs) := by
  unfold literalChars
  by_cases hx : x < 0
  · have h0 : x ≠ 0 := by omega
    simp [hx, h0, OPBSpec.litOf?, isVar_name, varName]
  · simp [hx, OPBSpec.litOf?, isVar_name, varName]

/-! ### Lines and tokens -/

theorem splitLines_eq (l : List Char) : OPBSpec.splitLines l = split '\n' l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c = '\n'
    · simp [OPBSpec.splitLines, split, hc, ih]
    · simp only [OPBSpec.splitLines, split, ih, hc, beq_iff_eq, ite_false]
      cases split '\n' cs <;> rfl

/-- One step of the tokenizer. -/
theorem tokens_eq (l : List Char) : OPBSpec.tokens l =
    match l.dropWhile OPBSpec.isBlank with
    | [] => []
    | c :: r =>
      if c == ';' then .semi :: OPBSpec.tokens r
      else OPBSpec.classify (OPBSpec.dropEndCR (c :: r.takeWhile (!OPBSpec.isSep ·))) ++
        OPBSpec.tokens (r.dropWhile (!OPBSpec.isSep ·)) := by
  rw [OPBSpec.tokens.eq_def]
  split <;> simp_all

/-- A word: not empty, and without a blank, `;` or newline. -/
def Word (w : List Char) : Prop := w ≠ [] ∧ ∀ c ∈ w, OPBSpec.isBlank c = false ∧ OPBSpec.isSep c = false

theorem tokens_blank (l : List Char) : OPBSpec.tokens (' ' :: l) = OPBSpec.tokens l := by
  have h : (' ' :: l).dropWhile OPBSpec.isBlank = l.dropWhile OPBSpec.isBlank := by
    rw [List.dropWhile_cons, ite_eq_left (by decide)]
  rw [tokens_eq, h, ← tokens_eq]

theorem tokens_word (w l : List Char) (hw : Word w) :
    OPBSpec.tokens (w ++ ' ' :: l) = OPBSpec.classify w ++ OPBSpec.tokens l := by
  obtain ⟨h0, h⟩ := hw
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h0
  have hc := h c List.mem_cons_self
  have hs : c ≠ ';' := by rintro rfl; exact absurd hc.2 (by decide)
  have hcs : ∀ d ∈ cs, (!OPBSpec.isSep d) = true := fun d hd => by simp [(h d (List.mem_cons_of_mem _ hd)).2]
  have hsp : OPBSpec.isSep ' ' = true := by decide
  have hcr : OPBSpec.dropEndCR (c :: cs) = c :: cs := by
    unfold OPBSpec.dropEndCR
    have hr : ∀ d ∈ (c :: cs).reverse, (d == '\r') = false := fun d hd => by
      have := (h d (List.mem_reverse.mp hd)).1
      cases e : d == '\r' with
      | false => rfl
      | true => rw [beq_iff_eq] at e; subst e; exact absurd this (by decide)
    cases e : (c :: cs).reverse with
    | nil => simp at e
    | cons d ds =>
      have hd := hr d (by rw [e]; exact List.mem_cons_self)
      rw [List.dropWhile_cons, ite_eq_right (by simp [hd]), ← e, List.reverse_reverse]
  have hd : (c :: cs ++ ' ' :: l).dropWhile OPBSpec.isBlank = c :: (cs ++ ' ' :: l) := by
    simp [hc.1]
  rw [tokens_eq, hd]
  simp only [beq_iff_eq, hs, ite_false]
  rw [List.takeWhile_append_of_pos hcs, List.dropWhile_append_of_pos hcs, List.takeWhile_cons, List.dropWhile_cons]
  simp only [hsp, Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil, hcr]
  rw [tokens_blank]

theorem tokens_semi : OPBSpec.tokens [';'] = [.semi] := by
  rw [tokens_eq]
  decide +kernel

theorem isBlank_isSep_of_isDigit {c : Char} (h : c.isDigit = true) :
    OPBSpec.isBlank c = false ∧ OPBSpec.isSep c = false := by
  have hne (d : Char) (hd : d.isDigit = false) : c ≠ d := fun e => by rw [e, hd] at h; exact absurd h (by decide)
  simp [OPBSpec.isBlank, OPBSpec.isSep, hne ' ' (by decide), hne '\t' (by decide), hne '\r' (by decide),
    hne ';' (by decide), hne '\n' (by decide)]

theorem word_digits (l : List Char) (n : Nat)
    (hl : ∀ c ∈ l, OPBSpec.isBlank c = false ∧ OPBSpec.isSep c = false) :
    Word (l ++ Nat.toDigits 10 n) := by
  refine ⟨by simp [Nat.toDigits_ne_nil], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h | h
  · exact hl c h
  · exact isBlank_isSep_of_isDigit (isDigit_of_mem_toDigits h)

theorem word_weightChars (w : Int) : Word (weightChars w) := by
  unfold weightChars
  split
  · exact word_digits ['-'] _ (by simp [OPBSpec.isBlank, OPBSpec.isSep])
  · exact word_digits ['+'] _ (by simp [OPBSpec.isBlank, OPBSpec.isSep])

theorem word_literalChars (x : Int) : Word (literalChars x) := by
  unfold literalChars
  split
  · exact word_digits ['~', 'x'] _ (by simp [OPBSpec.isBlank, OPBSpec.isSep])
  · exact word_digits ['x'] _ (by simp [OPBSpec.isBlank, OPBSpec.isSep])

theorem word_repr (b : Int) : Word b.repr.toList := by
  rw [toList_repr_int]
  split
  · exact word_digits ['-'] _ (by simp [OPBSpec.isBlank, OPBSpec.isSep])
  · exact word_digits [] _ (by simp)

theorem word_relChars (equal : Bool) : Word (relChars equal) := by
  cases equal
  · exact ⟨by decide, by simp [relChars, OPBSpec.isBlank, OPBSpec.isSep]⟩
  · exact ⟨by decide, by simp [relChars, OPBSpec.isBlank, OPBSpec.isSep]⟩

theorem classify_weightChars (w : Int) : OPBSpec.classify (weightChars w) = [.word (weightChars w)] := by
  unfold weightChars
  split <;> rfl

theorem classify_literalChars (x : Int) : OPBSpec.classify (literalChars x) = [.word (literalChars x)] := by
  unfold literalChars
  split <;> rfl

theorem classify_repr (b : Int) : OPBSpec.classify b.repr.toList = [.word b.repr.toList] := by
  rw [toList_repr_int]
  split
  · rfl
  · obtain ⟨c, cs, hc, hd, -⟩ := toDigits_eq_cons b.natAbs
    have hne (d : Char) (h : d.isDigit = false) : c ≠ d := fun e => by rw [e, h] at hd; exact absurd hd (by decide)
    simp [hc, OPBSpec.classify, hne '>' (by decide), hne '<' (by decide), hne '=' (by decide)]

theorem classify_relChars (equal : Bool) :
    OPBSpec.classify (relChars equal) = [.rel (if equal then .eq else .ge)] := by
  cases equal <;> rfl

/-- The tokens of the terms of a constraint. -/
def termTokens (ts : List SignedTerm) : List OPBSpec.Token :=
  ts.flatMap fun t => [.word (weightChars t.weight), .word (literalChars t.literal)]

theorem tokens_terms (ts : List SignedTerm) (l : List Char) :
    OPBSpec.tokens ([' '].intercalate (ts.map fun t => (termText t).toList) ++ ' ' :: l) =
      termTokens ts ++ OPBSpec.tokens l := by
  have hstep (t : SignedTerm) (m : List Char) : OPBSpec.tokens ((termText t).toList ++ ' ' :: m) =
      [.word (weightChars t.weight), .word (literalChars t.literal)] ++ OPBSpec.tokens m := by
    rw [toList_termText, List.append_assoc, List.cons_append, tokens_word _ _ (word_weightChars _),
      tokens_word _ _ (word_literalChars _), classify_weightChars, classify_literalChars]
    rfl
  induction ts with
  | nil => simp [termTokens, tokens_blank]
  | cons t ts ih =>
    cases ts with
    | nil => simpa [termTokens] using hstep t l
    | cons u us =>
      simp only [List.map_cons] at ih ⊢
      rw [List.intercalate_cons_cons, List.append_assoc, List.append_assoc, List.singleton_append, hstep, ih]
      rfl

theorem spec_tokens_constraintText (c : PBConstraint) : OPBSpec.tokens (constraintText c).toList =
    termTokens c.terms ++ [.rel (if c.equal then .eq else .ge), .word c.bound.repr.toList, .semi] := by
  rw [toList_constraintText, tokens_terms, tokens_word _ _ (word_relChars _), tokens_word _ _ (word_repr _),
    tokens_semi, classify_relChars, classify_repr]
  rfl

/-! ### Constraints -/

theorem constrBody_terms (ts : List SignedTerm) (r : OPBSpec.Rel) (b : Int) :
    OPBSpec.constrBody (termTokens ts ++ [.rel r, .word b.repr.toList, .semi]) =
      if ∀ t ∈ ts, t.literal ≠ 0 then some (ts.map SignedTerm.toSpec, r, b) else none := by
  induction ts with
  | nil => simp [termTokens, OPBSpec.constrBody, intOf?_repr]
  | cons t ts ih =>
    have h : termTokens (t :: ts) = .word (weightChars t.weight) :: .word (literalChars t.literal) :: termTokens ts :=
      rfl
    rw [h, List.cons_append, List.cons_append, OPBSpec.constrBody, ih, intOf?_weightChars, litOf?_literalChars]
    by_cases h0 : t.literal = 0
    · simp [h0]
    · by_cases h1 : ∀ t ∈ ts, t.literal ≠ 0
      · have h2 : ∀ u ∈ t :: ts, u.literal ≠ 0 := List.forall_mem_cons.mpr ⟨h0, h1⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h0]
        rfl
      · have h2 : ¬∀ u ∈ t :: ts, u.literal ≠ 0 := fun h => h1 (List.forall_mem_cons.mp h).2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h0]

theorem readStmt_constraint (c : PBConstraint) :
    OPBSpec.readStmt (OPBSpec.tokens (constraintText c).toList) =
      if ∀ t ∈ c.terms, t.literal ≠ 0 then some (.constraint c.toSpec) else none := by
  have hb := constrBody_terms c.terms (if c.equal then .eq else .ge) c.bound
  have h : OPBSpec.readStmt (OPBSpec.tokens (constraintText c).toList) =
      (OPBSpec.constrBody (OPBSpec.tokens (constraintText c).toList)).map
        fun (t, r, d) => .constraint ⟨t, r, d⟩ := by
    rw [spec_tokens_constraintText]
    cases c.terms with
    | nil => rfl
    | cons t ts =>
      have hw : ∃ d ds, weightChars t.weight = d :: ds ∧ (d = '-' ∨ d = '+') := by
        unfold weightChars
        split
        · exact ⟨_, _, rfl, .inl rfl⟩
        · exact ⟨_, _, rfl, .inr rfl⟩
      obtain ⟨d, ds, hd, hd'⟩ := hw
      have ht : termTokens (t :: ts) = .word (d :: ds) :: .word (literalChars t.literal) :: termTokens ts := by
        rw [← hd]
        rfl
      rw [ht, List.cons_append]
      rcases hd' with rfl | rfl <;> simp [OPBSpec.readStmt]
  rw [h, spec_tokens_constraintText, hb]
  split <;> rfl

theorem readLine_constraint (c : PBConstraint) :
    OPBSpec.readLine (constraintText c).toList =
      if ∀ t ∈ c.terms, t.literal ≠ 0 then some (some (.constraint c.toSpec)) else none := by
  have hstar : '*' ∉ (constraintText c).toList :=
    not_mem_constraintText (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) c
  have hsemi : ';' ∈ (constraintText c).toList := by rw [toList_constraintText]; simp
  unfold OPBSpec.readLine
  split
  · next h =>
    rw [← List.takeWhile_append_dropWhile (p := OPBSpec.isBlank) (l := (constraintText c).toList), h,
      List.append_nil] at hsemi
    exact absurd (List.all_eq_true.mp List.all_takeWhile ';' hsemi) (by decide)
  · next d ds h =>
    have hd : d ∈ (constraintText c).toList :=
      (List.dropWhile_suffix (p := OPBSpec.isBlank)).subset (by rw [h]; exact List.mem_cons_self)
    have hne : d ≠ '*' := fun e => hstar (e ▸ hd)
    simp only [beq_iff_eq, hne, ite_false, readStmt_constraint]
    split <;> rfl

/-! ### The whole text -/

instance (L : List PBConstraint) : Decidable (NoZeroLiteral L) := by
  unfold NoZeroLiteral
  infer_instance

theorem readLines_constraints (L : List PBConstraint) :
    OPBSpec.readLines ((L.map fun c => (constraintText c).toList) ++ [[]]) =
      if NoZeroLiteral L then some (L.map fun c => .constraint c.toSpec) else none := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.map_cons, List.cons_append, OPBSpec.readLines, ih, readLine_constraint]
    by_cases h0 : ∀ t ∈ c.terms, t.literal ≠ 0
    · by_cases h1 : NoZeroLiteral L
      · have h : NoZeroLiteral (c :: L) := List.forall_mem_cons.mpr ⟨h0, h1⟩
        simp only [h1, h, ite_true, ite_eq_left h0]
        rfl
      · have h : ¬NoZeroLiteral (c :: L) := fun h => h1 (List.forall_mem_cons.mp h).2
        simp only [h1, h, ite_false, ite_eq_left h0]
    · have h : ¬NoZeroLiteral (c :: L) := fun h => h0 (List.forall_mem_cons.mp h).1
      simp only [h, ite_false, ite_eq_right h0]

theorem constraintsOf_map (L : List PBConstraint) :
    OPBSpec.constraintsOf (L.map fun c => .constraint c.toSpec) = some (L.map PBConstraint.toSpec) := by
  induction L with
  | nil => rfl
  | cons c L ih => simp [OPBSpec.constraintsOf, ih]

/-- **What the reader of PB-Catcher makes of the printed text**: the same constraints, provided that the variable
`x0` does not occur; otherwise it rejects the text. -/
theorem readFile_serializeWith (n : Nat) (L : List PBConstraint) :
    OPBSpec.readFile (serializeWith n L) =
      if NoZeroLiteral L then some ⟨none, L.map PBConstraint.toSpec⟩ else none := by
  have hlines : OPBSpec.splitLines (serializeWith n L).toList =
      (headerOf n L).toList :: ((L.map fun c => (constraintText c).toList) ++ [[]]) := by
    rw [splitLines_eq, toList_serializeWith, split_append_sep, split_of_not_mem _ _ (newline_not_mem_headerOf _ _),
      split_flatMap _ _ _ fun c _ => not_mem_constraintText (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) c]
    rfl
  have hheader : OPBSpec.readLine (headerOf n L).toList = some none := by
    rw [toList_headerOf]
    rfl
  have hfile : OPBSpec.fileOf (L.map fun c => .constraint c.toSpec) = some ⟨none, L.map PBConstraint.toSpec⟩ := by
    have h := constraintsOf_map L
    cases L with
    | nil => rfl
    | cons c L =>
      rw [List.map_cons] at h ⊢
      rw [OPBSpec.fileOf, h]
      · rfl
      · simp
  rw [OPBSpec.readFile, hlines, OPBSpec.readLines, hheader, readLines_constraints]
  by_cases h : NoZeroLiteral L
  · simp [h, hfile]
  · simp [h]

/-! ### The meaning -/

theorem rawSum_toSpec (ρ : String → Bool) (ts : List SignedTerm) :
    OPBSpec.rawSum ρ (ts.map SignedTerm.toSpec) = literalSum (fun n => ρ (varName n)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, OPBSpec.rawSum, ih, literalSum]
    congr 1
    by_cases h : t.literal < 0 <;> cases hρ : ρ (varName t.literal.natAbs) <;>
      simp [SignedTerm.toSpec, OPBSpec.RawTerm.litVal, litSat, h, hρ]

theorem holds_toSpec (ρ : String → Bool) (c : PBConstraint) :
    c.toSpec.holds ρ ↔ pbSat (fun n => ρ (varName n)) c := by
  cases h : c.equal <;> simp [PBConstraint.toSpec, OPBSpec.Constraint.holds, pbSat, h, rawSum_toSpec]

/-- Every assignment of the numbered variables comes from an assignment of the names. -/
theorem exists_names (a : Nat → Bool) : ∃ ρ : String → Bool, (fun n => ρ (varName n)) = a :=
  ⟨fun s => a (Nat.ofDigitChars 10 s.toList.tail 0),
    funext fun n => by simp [varName, Nat.ofDigitChars_ten_toDigits]⟩

/-- **The two definitions compared**: the printed text of `L` is unsatisfiable in the sense of PB-Catcher if and
only if `L` is unsatisfiable in our sense and the variable `x0` does not occur. -/
theorem opbUnsat_serializeWith_iff (n : Nat) (L : List PBConstraint) :
    OPBSpec.OPBUnsat (serializeWith n L) ↔ NoZeroLiteral L ∧ PBUnsat L := by
  have hsol (ρ : String → Bool) : (⟨none, L.map PBConstraint.toSpec⟩ : OPBSpec.File).Solution ρ ↔
      PBSat (fun n => ρ (varName n)) L := by
    simp [OPBSpec.File.Solution, PBSat, holds_toSpec]
  rw [OPBSpec.OPBUnsat, readFile_serializeWith]
  constructor
  · rintro ⟨F, hF, h⟩
    by_cases h0 : NoZeroLiteral L
    · rw [ite_eq_left h0, Option.some.injEq] at hF
      subst hF
      refine ⟨h0, fun a ha => ?_⟩
      obtain ⟨ρ, rfl⟩ := exists_names a
      exact h ρ ((hsol ρ).mpr ha)
    · rw [ite_eq_right h0] at hF
      exact absurd hF (by simp)
  · rintro ⟨h0, h⟩
    exact ⟨_, ite_eq_left h0, fun ρ hρ => h _ ((hsol ρ).mp hρ)⟩

/-- **The direction which the main theorems need**: if the text which Lean prints and CakePB reads is unsatisfiable by
the definition of PB-Catcher, then the formula is unsatisfiable by ours. -/
theorem pbUnsat_of_opbUnsat (L : List PBConstraint) :
    OPBSpec.OPBUnsat (serialize L) → PBUnsat L :=
  fun h => ((opbUnsat_serializeWith_iff _ L).mp h).2

/-- **The converse**, for a formula without the variable `x0`. -/
theorem opbUnsat_of_pbUnsat (L : List PBConstraint)
    (h0 : ∀ c ∈ L, ∀ t ∈ c.terms, t.literal ≠ 0) :
    PBUnsat L → OPBSpec.OPBUnsat (serialize L) :=
  fun h => (opbUnsat_serializeWith_iff _ L).mpr ⟨h0, h⟩

end PB
end GraphCert
