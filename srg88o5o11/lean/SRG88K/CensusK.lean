import SRG88Check.Census

/-!
# The census of orbit matrices for the kernel

`SRG88Check.censusOK` enumerates the candidate rows with `vecs`, which tries all `12^n` tails.
Here `vecsK` returns the same lists (`SRG88O5O11.vecsK_eq`) but stops early: a list of `n` numbers
at most 11 with sum `s` and sum of squares `s2` exists only if

  `s² ≤ n s2`,  `s2 ≤ s²`,  `s + s2` is even,  `s2 ≤ 11 s`,

and the first entry `x` satisfies `x ≤ s` and `x² ≤ s2`.  `censusAuxK` is `censusAux` with
`vecsK`; `census_step` splits its check into one statement per row.
-/

namespace SRG88K

open SRG88Check

/-- The lists `x :: tail` for `x = x0, x0 + 1, …` while `x ≤ s` and `x² ≤ s2` (at most `fuel`
values), `tail` from `rec (s − x) (s2 − x²)`. -/
def vecsGo (rec : Nat → Nat → List (List Nat)) (s s2 : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | fuel + 1, x =>
    bif Nat.ble x s && Nat.ble (Nat.mul x x) s2 then
      (rec (Nat.sub s x) (Nat.sub s2 (Nat.mul x x))).map (x :: ·) ++ vecsGo rec s s2 fuel (Nat.add x 1)
    else []

/-- All lists of length `n` with entries at most 11, sum `s` and sum of squares `s2`. -/
def vecsK : Nat → Nat → Nat → List (List Nat)
  | 0, s, s2 => if s == 0 && s2 == 0 then [[]] else []
  | n + 1, s, s2 =>
    bif Nat.ble (Nat.mul s s) (Nat.mul (Nat.add n 1) s2) && (Nat.ble s2 (Nat.mul s s) &&
        (Nat.beq (Nat.mod (Nat.add s s2) 2) 0 && Nat.ble s2 (Nat.mul 11 s))) then
      vecsGo (vecsK n) s s2 12 0
    else []

/-- The possible rows number `rows.length`, given the rows before (`rowCands` with `vecsK`). -/
def rowCandsK (rows : List (List Nat)) : List (List Nat) :=
  let i := rows.length
  let pre := rows.map fun r => r.getD i 0
  let s := sumL pre
  let s2 := dot pre pre
  [0, 2, 4, 6, 8, 10].flatMap fun d =>
    if s + d ≤ 27 && s2 + d * d + 3 * d ≤ 117 && orderOK rows i d then
      ((vecsK (7 - i) (27 - s - d) (117 - s2 - d * d - 3 * d)).map fun tail =>
        pre ++ d :: tail).filter fun r => prevOK r rows 0 && (i != 0 || sortedL r.tail)
    else []

def censusAuxK : Nat → List (List Nat) → Bool
  | 0, rows => leafOK rows
  | n + 1, rows => (rowCandsK rows).all fun r => censusAuxK n (rows ++ [r])

/-- One level of the census, from the list of rows and the checks below them. -/
theorem census_step {n : Nat} {rows L : List (List Nat)} (h : rowCandsK rows = L)
    (hall : ∀ r ∈ L, censusAuxK n (rows ++ [r]) = true) : censusAuxK (n + 1) rows = true := by
  rw [censusAuxK, h, List.all_eq_true]
  exact hall

/-- A statement about every element of `l1 ++ l2`, from the two parts. -/
theorem allP_append {α : Type} {p : α → Prop} {l1 l2 : List α} (h1 : ∀ x ∈ l1, p x)
    (h2 : ∀ x ∈ l2, p x) : ∀ x ∈ l1 ++ l2, p x := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact h1 x h
  · exact h2 x h

end SRG88K
