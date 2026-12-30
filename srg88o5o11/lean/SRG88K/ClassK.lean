import SRG88K.SolK
import SRG88K.MovesK

/-!
# The orbit matrix of a listed solution, for the kernel

An orbit matrix `Q` (a list of 20 rows of 20 numbers: three fixed vertices, then 17 orbits of
length 5; `Q i j` is the number of neighbours in the orbit `j` of a vertex of the orbit `i`)
determines the inner products of the configuration: `⟨u_s, u_t⟩ = 15 [s = t] + 25 − 5 Q (3+s) (3+t)`
and `⟨a_i, u_t⟩ = 5 − Q i (3+t)`.

Per piece `pc` (a list of candidates) two tables are checked once:

* `gramTableOK pc pc T 0`: `T` has one number per candidate `i`, whose digit `j` (three bits) is the
  entry `q` with `⟨c_i, c_j⟩ = 15 [i = j] + 25 − 5 q`, or 7 if there is no such `q ≤ 6`;
* `fixedTableOK pc as A`: `A` has one number per fixed-vertex vector, with digit `j` the entry `q` with
  `⟨a_i, c_j⟩ = 5 − q`.

`classOK T A om s d`: the data `d = (c, s', p)` show that the listed solution `s` (17 positions in
the piece) has the orbit matrix `om.getD c`: `s'` lists the positions of `s` in the order of the
orbits of that matrix, `p` is the order of the fixed vertices, and the digits of the tables at
these positions are the entries of the matrix.  This needs no arithmetic on vectors (the kernel
computes with natural numbers natively).  Soundness: `SRG88O5O11.Census.class_sound`.
-/

namespace SRG88K

/-- The digit number `j` (three bits) of `row`. -/
def digit (row j : Nat) : Nat := Nat.land (Nat.shiftRight row (Nat.mul 3 j)) 7

/-- `⟨v, c_j⟩ · 4 = base j − mult · (digit j of row)` for the candidates `c_j`, `j` counted from
the last argument; the digit 7 makes no statement. -/
def rowOK (base : Nat → Int) (mult : Int) (v : List Int) (row : Nat) :
    List (Nat × List Int) → Nat → Bool
  | [], _ => true
  | c :: cs, j =>
    (Nat.beq (digit row j) 7 ||
        decide (dotI v c.2 = Int.sub (base j) (Int.mul mult (Int.ofNat (digit row j))))) &&
      rowOK base mult v row cs (Nat.succ j)

/-- The table `T` of the inner products of the candidates of `pc` (rows counted from `i`). -/
def gramTableOK (pc : List (Nat × List Int)) : List (Nat × List Int) → List Nat → Nat → Bool
  | [], [], _ => true
  | c :: cs, r :: rs, i =>
    Nat.beq c.2.length 16 &&
      (rowOK (fun j => bif Nat.beq i j then 160 else 100) 20 c.2 r pc 0 &&
        gramTableOK pc cs rs (Nat.succ i))
  | _, _, _ => false

/-- The table `A` of the inner products of the fixed-vertex vectors with the candidates. -/
def fixedTableOK (pc : List (Nat × List Int)) : List (List Int) → List Nat → Bool
  | [], [] => true
  | a :: as, r :: rs => Nat.beq a.length 16 && (rowOK (fun _ => 20) 4 a r pc 0 && fixedTableOK pc as rs)
  | _, _ => false

/-- The digits of `row` at the positions `qs` are the numbers `es`. -/
def digitsOK (row : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | q :: qs, e :: es => Nat.beq (digit row q) e && digitsOK row qs es
  | _, _ => false

/-- The upper triangle: for the positions `ps` (counted from `i`) the digits of the table are the
entries of the rows `rows` from the diagonal on. -/
def upperOK (T : List Nat) : List Nat → List (List Nat) → Nat → Bool
  | [], [], _ => true
  | p :: ps, r :: rs, i => digitsOK (T.getD p 0) (p :: ps) (r.drop i) && upperOK T ps rs (Nat.succ i)
  | _, _, _ => false

/-- The block of the fixed vertices: for the fixed vertices `is` the digits of `A` at the positions
`ps` are the rows `rows`. -/
def crossOK (A : List Nat) (ps : List Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | i :: is, r :: rs => digitsOK (A.getD i 0) ps r && crossOK A ps is rs
  | _, _ => false

/-- The listed solution `s` has the orbit matrix `om.getD d.1`. -/
def classOK (T A : List Nat) (om : List (List (List Nat))) (s : List Nat)
    (d : Nat × List Nat × List Nat) : Bool :=
  Nat.beq d.2.1.length 17 && (s.all (fun j => d.2.1.contains j) &&
    (d.2.1.all (fun p => Nat.blt p T.length) && (perms3.contains d.2.2 &&
      (upperOK T d.2.1 (((om.getD d.1 []).drop 3).map (List.drop 3)) 0 &&
        crossOK A d.2.1 d.2.2 (((om.getD d.1 []).take 3).map (List.drop 3))))))

/-- `f a b` for the entries of two lists of the same length, in order. -/
def zipAllOK {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAllOK f as bs
  | _, _ => false

end SRG88K
