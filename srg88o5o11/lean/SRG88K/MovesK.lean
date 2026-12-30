import SRG88K.Enum16K

/-!
# Explicit symmetries of the product lattice on lists, for the kernel

A move is a list of 16 integers: the empty list stands for `−1` on the first factor, a root `r`
(one half zero, the other a root of `E₈`, orthogonal to the standard roots) for the reflection in
`r`.  `applyMoves` applies a list of moves to a vector.  `leafOK` checks that a list of moves
followed by a reordering maps a triple of fixed-vertex vectors to a representative and fixes `m`;
`tableOK` checks a whole table (triples with a tied pair need no entry).
Soundness: `SRG88O5O11.Census.exists_sym_moves`, `SRG88O5O11.Census.rep_of_table`.
-/

namespace SRG88K

/-- `a − d·b`, entry by entry. -/
def subMulL (d : Int) : List Int → List Int → List Int
  | x :: a, y :: b => Int.sub x (Int.mul d y) :: subMulL d a b
  | _, _ => []

/-- The reflection of `L` in the root `r` (doubled coordinates: `⟨L, r⟩ = dotI L r / 4`). -/
def reflL (r L : List Int) : List Int := subMulL (Int.ediv (dotI L r) 4) L r

/-- `−1` on the first factor. -/
def negFirstL (L : List Int) : List Int := (L.take 8).map Int.neg ++ L.drop 8

/-- One move: `[]` is `−1` on the first factor, a root is the reflection in it. -/
def applyMove (mv L : List Int) : List Int :=
  match mv with
  | [] => negFirstL L
  | _ :: _ => reflL mv L

/-- A list of moves, applied from left to right. -/
def applyMoves (mvs : List (List Int)) (L : List Int) : List Int :=
  mvs.foldl (fun acc mv => applyMove mv acc) L

/-- All entries are 0. -/
def isZeroL (l : List Int) : Bool := l.all fun x => decide (x = 0)

/-- A root of one of the two factors, orthogonal to the standard roots. -/
def rootOK16 (second : Bool) (r : List Int) : Bool :=
  ((isRootL (r.take 8) && (isZeroL (r.drop 8) && Nat.beq (r.drop 8).length 8)) ||
      (isZeroL (r.take 8) && (Nat.beq (r.take 8).length 8 && isRootL (r.drop 8)))) &&
    (prL second).all fun s => decide (dotI r s = 0)

/-- A move is `[]` or a root. -/
def moveOK (second : Bool) (mv : List Int) : Bool :=
  match mv with
  | [] => true
  | _ :: _ => rootOK16 second mv

/-- `(a − b)/2` is a lattice vector. -/
def tiedL (a b : List Int) : Bool :=
  let c := subL a b
  (c.all fun x => decide (Int.emod x 2 = 0)) &&
    (isLatL ((c.take 8).map fun x => Int.ediv x 2) && isLatL ((c.drop 8).map fun x => Int.ediv x 2))

/-- A triple with a tied pair. -/
def tiedTriple (t : List (List Int)) : Bool :=
  tiedL (t.getD 0 []) (t.getD 1 []) || (tiedL (t.getD 0 []) (t.getD 2 []) ||
    tiedL (t.getD 1 []) (t.getD 2 []))

/-- The six orders of three things. -/
def perms3 : List (List Nat) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- The entry `e = (moves, order, number of the representative)` maps the triple `t` to the
representative and fixes `m`. -/
def leafOK (second : Bool) (m : List Int) (reps : List (List (List Int))) (t : List (List Int))
    (e : List (List Int) × List Nat × Nat) : Bool :=
  e.1.all (moveOK second) && (decide (applyMoves e.1 m = m) && (perms3.contains e.2.1 &&
    decide ([applyMoves e.1 (t.getD (e.2.1.getD 0 0) []), applyMoves e.1 (t.getD (e.2.1.getD 1 0) []),
      applyMoves e.1 (t.getD (e.2.1.getD 2 0) [])] = reps.getD e.2.2 [[], [], []])))

/-- Every triple of the list has a tied pair or is mapped to a representative by its entry. -/
def tableOK (second : Bool) (m : List Int) (reps : List (List (List Int))) :
    List (List (List Int)) → List (List (List Int) × List Nat × Nat) → Bool
  | [], [] => true
  | t :: ts, e :: es => (tiedTriple t || leafOK second m reps t e) && tableOK second m reps ts es
  | _, _ => false

end SRG88K
