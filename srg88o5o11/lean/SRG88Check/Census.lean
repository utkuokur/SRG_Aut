import SRG88Check.Search

/-!
# The census of orbit matrices

An orbit matrix is a symmetric `8 × 8` matrix `Q` of natural numbers (the sizes of the blocks) with

* even diagonal entries, all entries at most 11,
* row sums 27,
* `Σ_t Q_it Q_jt + 3 Q_ij = 99 + 18 [i = j]`,
* trace 30 (every non-zero difference lies in exactly three diagonal blocks).

`censusOK` checks that every such matrix is one of the two matrices of `spec1`, `spec3` after a
simultaneous permutation of rows and columns.  The matrices are enumerated row by row; two
ordering rules, which a relabelling of the orbits achieves, keep the enumeration small: the
first diagonal entry is the largest, and the keys `16 Q_0t + Q_tt` of the orbits `t = 1, …, 7` do
not decrease (so the first row is sorted).
-/

namespace SRG88Check

/-- All lists of length `n` with entries at most 11, sum `s` and sum of squares `s2`. -/
def vecs : Nat → Nat → Nat → List (List Nat)
  | 0, s, s2 => if s == 0 && s2 == 0 then [[]] else []
  | n + 1, s, s2 =>
    (List.range 12).flatMap fun x =>
      if x ≤ s && x * x ≤ s2 then (vecs n (s - x) (s2 - x * x)).map (x :: ·) else []

def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def sumL : List Nat → Nat
  | [] => 0
  | a :: as => a + sumL as

/-- The inner products of the new row `r` with the rows before it. -/
def prevOK (r : List Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | rj :: rest, j => (dot r rj + 3 * r.getD j 0 == 99) && prevOK r rest (j + 1)

def entry (Q : List (List Nat)) (a b : Nat) : Nat := (Q.getD a []).getD b 0

def sortedL : List Nat → Bool
  | a :: b :: rest => a ≤ b && sortedL (b :: rest)
  | _ => true

/-- The ordering rules for the diagonal entry `d` of row `i`: no diagonal entry exceeds the first
one, and the keys `16 Q_0t + Q_tt` of the orbits `t = 1, …, 7` do not decrease. -/
def orderOK (rows : List (List Nat)) (i d : Nat) : Bool :=
  i == 0 || (d ≤ entry rows 0 0 &&
    (i == 1 || 16 * entry rows 0 (i - 1) + entry rows (i - 1) (i - 1) ≤ 16 * entry rows 0 i + d))

/-- The possible rows number `rows.length`, given the rows before. -/
def rowCands (rows : List (List Nat)) : List (List Nat) :=
  let i := rows.length
  let pre := rows.map fun r => r.getD i 0
  let s := sumL pre
  let s2 := dot pre pre
  [0, 2, 4, 6, 8, 10].flatMap fun d =>
    if s + d ≤ 27 && s2 + d * d + 3 * d ≤ 117 && orderOK rows i d then
      ((vecs (7 - i) (27 - s - d) (117 - s2 - d * d - 3 * d)).map fun tail =>
        pre ++ d :: tail).filter fun r => prevOK r rows 0 && (i != 0 || sortedL r.tail)
    else []

def trace8 (Q : List (List Nat)) : Nat := sumL ((List.range 8).map fun a => entry Q a a)

/-- The permutations `π` (as lists) with `Q[π a][π b] = T[a][b]`, built position by position. -/
def permsTo (Q T : List (List Nat)) : Nat → List Nat → List (List Nat)
  | 0, acc => [acc]
  | n + 1, acc =>
    let a := acc.length
    (List.range 8).flatMap fun x =>
      if !acc.contains x && entry Q x x == entry T a a &&
          (List.range a).all (fun b => entry Q x (acc.getD b 0) == entry T a b) then
        permsTo Q T n (acc ++ [x])
      else []

def nodupB : List Nat → Bool
  | [] => true
  | a :: as => !as.contains a && nodupB as

/-- `π` is a permutation of `0..7` carrying `T` to `Q`. -/
def verifyPerm (Q T : List (List Nat)) (π : List Nat) : Bool :=
  π.length == 8 && π.all (· < 8) && nodupB π &&
    (List.range 8).all fun a => (List.range 8).all fun b =>
      entry Q (π.getD a 0) (π.getD b 0) == entry T a b

def isPermOf (Q T : List (List Nat)) : Bool := (permsTo Q T 8 []).any (verifyPerm Q T)

def Q1 : List (List Nat) := spec1.Q.toList.map Array.toList
def Q3 : List (List Nat) := spec3.Q.toList.map Array.toList

def leafOK (Q : List (List Nat)) : Bool := trace8 Q != 30 || isPermOf Q Q1 || isPermOf Q Q3

def censusAux : Nat → List (List Nat) → Bool
  | 0, rows => leafOK rows
  | n + 1, rows => (rowCands rows).all fun r => censusAux n (rows ++ [r])

/-- Every orbit matrix is a relabelling of the matrix of `spec1` or of `spec3`. -/
def censusOK : Bool := censusAux 8 []

end SRG88Check
