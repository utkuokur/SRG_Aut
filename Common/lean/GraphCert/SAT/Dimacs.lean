import GraphCert.SAT.CNF

/-!
DIMACS text and `GraphCert.Sat.CNF`: the convention between the text files and the Lean terms.

  DIMACS token        Lean term (`GraphCert.Sat.Literal Nat = Nat × Bool`)
  ------------        ----------------------------------------------
  `704`               `(703, true)`      -- variable 704 asserted true
  `-730`              `(729, false)`     -- variable 730 asserted false

The DIMACS variable `v` (1-based) is the Lean variable `v - 1` (0-based).  A clause line of a `.cnf`
file is `l₁ l₂ … lₖ 0`.

`serializeDimacs` prints a formula as a `.cnf` file in the canonical format (one space between
literals, one clause per `\n`-terminated line).  The header counts are arguments.  A project prints
its formula with it; the file handed to the external checker is that text.

The reader of `.cnf` text and the proof that it gives back the printed formula are in `DimacsParse.lean`.
-/

namespace GraphCert
namespace Dimacs

open GraphCert.Sat

/-- The literal convention: `704 ↦ (703, true)`, `-730 ↦ (729, false)` —
DIMACS 1-based signed integers to 0-based `(variable, polarity)` pairs. -/
def litOfInt (i : Int) : Literal Nat :=
  if i < 0 then (i.natAbs - 1, false) else (i.natAbs - 1, true)

/-- A literal as a DIMACS token (the inverse of `litOfInt`). -/
def litToString (l : Literal Nat) : String :=
  if l.2 then toString (l.1 + 1) else "-" ++ toString (l.1 + 1)

/-- Render one clause as a DIMACS line (no newline). -/
def clauseToLine (c : CNF.Clause Nat) : String :=
  String.intercalate " " (c.map litToString ++ ["0"])

/-- A formula as DIMACS text; the header counts are passed explicitly. -/
def serializeDimacs (nvars nclauses : Nat) (F : CNF Nat) : String :=
  s!"p cnf {nvars} {nclauses}\n" ++ String.join (F.clauses.toList.map (clauseToLine · ++ "\n"))

end Dimacs
end GraphCert
