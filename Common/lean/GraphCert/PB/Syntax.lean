/-!
# Pseudo-Boolean constraints and their OPB text

A pseudo-Boolean formula is a list of linear constraints over 0/1 variables.  This file has the data type and the
printer, and nothing else: every pseudo-Boolean formula of the two projects is a `List PBConstraint`, and the
text which the proof checker CakePB reads is `serialize` (or `serializeWith`) of that list.  What "unsatisfiable"
means is in `GraphCert/PB/Semantics.lean` (`PBUnsat`); the reader of the text and the proof that it gives back the
formula are in `GraphCert/PB/OpbParse.lean`.

This file imports nothing (no Mathlib): the compiled programs that print the formulas use it.

The text format (OPB): a header line `* #variable= N #constraint= M #equal= E intsize= 64`, then one line per
constraint, `+w1 x3 -w2 ~x5 ... >= b ;` or `... = b ;`, where `xN` is the variable `N ≥ 1` and `~xN` its negation.
-/

namespace GraphCert
namespace PB

/-- A term `weight · [literal]`.  The literal `v > 0` is the variable `x_v`; the literal `-v` is its negation,
which has the value 1 when `x_v` is false. -/
structure SignedTerm where
  literal : Int
  weight : Int
  deriving DecidableEq

/-- A linear constraint over signed literals: `Σ w·[lit] = bound` when `equal`, otherwise `Σ w·[lit] ≥ bound`. -/
structure PBConstraint where
  terms : List SignedTerm
  equal : Bool
  bound : Int

/-! ### OPB text -/

/-- One term: the weight with its sign, then the literal. -/
def termText (t : SignedTerm) : String :=
  (if t.weight < 0 then s!"{t.weight} " else s!"+{t.weight} ") ++
    (if t.literal < 0 then s!"~x{t.literal.natAbs}" else s!"x{t.literal.natAbs}")

/-- One constraint (one line, without the line end). -/
def constraintText (c : PBConstraint) : String :=
  " ".intercalate (c.terms.map termText) ++ (if c.equal then s!" = {c.bound} ;" else s!" >= {c.bound} ;")

/-- The largest variable which occurs. -/
def maxVar (L : List PBConstraint) : Nat :=
  L.foldl (fun m c => c.terms.foldl (fun m t => max m t.literal.natAbs) m) 0

/-- The number of equations. -/
def countEqual (L : List PBConstraint) : Nat := (L.filter (·.equal)).length

/-- The header line for a formula with the variables `x_1, …, x_n`. -/
def headerOf (n : Nat) (L : List PBConstraint) : String :=
  s!"* #variable= {n} #constraint= {L.length} #equal= {countEqual L} intsize= 64"

/-- The header line, with the largest variable which occurs as the number of variables. -/
def header (L : List PBConstraint) : String := headerOf (maxVar L) L

/-- **The OPB text of a formula** with the variables `x_1, …, x_n`: the header line, then one line per
constraint; every line ends with a newline.  (Variables without an occurrence are allowed, so `n` is an
argument.) -/
def serializeWith (n : Nat) (L : List PBConstraint) : String :=
  headerOf n L ++ "\n" ++ String.join (L.map fun c => constraintText c ++ "\n")

/-- **The OPB text of a formula**, with the largest variable which occurs as the number of variables. -/
def serialize (L : List PBConstraint) : String := serializeWith (maxVar L) L

end PB
end GraphCert
