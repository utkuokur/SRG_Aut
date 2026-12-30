import GraphCert.SAT.CNF
import Std.Sat.CNF.Sat

/-!
# Our `CNF.Unsat` is the one of Lean's standard library

The hypotheses of the main theorems use `CNF.Unsat` of `GraphCert/SAT/CNF.lean`, where a clause is a list of
literals.  In the standard library of Lean 4.36 a clause is a pair of packed arrays instead.  `CNF.toStd` writes a
formula in that form, with the same clauses and the same literals, and `CNF.unsat_iff_std` says that one is
unsatisfiable if and only if the other is.  No other file uses this; it is for the reader who wants to compare the
definition with one that is not ours.
-/

namespace GraphCert
namespace Sat
namespace CNF

universe u
variable {α : Type u}

/-- The formula in the form of Lean's standard library: each clause is built from its list of literals. -/
def toStd (F : CNF α) : Std.Sat.CNF α := ⟨F.clauses.map Std.Sat.CNF.Clause.ofLiterals⟩

/-- An assignment gives a formula the same value in both forms. -/
theorem eval_toStd (a : α → Bool) (F : CNF α) : Std.Sat.CNF.eval a F.toStd = eval a F := by
  simp [Std.Sat.CNF.eval, toStd, eval, Std.Sat.CNF.Clause.eval, Clause.eval]

/-- **The two definitions agree**: a formula is unsatisfiable if and only if it is unsatisfiable in the sense of
Lean's standard library. -/
theorem unsat_iff_std (F : CNF α) :
    CNF.Unsat F ↔ Std.Sat.CNF.Unsat (toStd F) := by
  simp only [Unsat, Std.Sat.CNF.Unsat, eval_toStd]

end CNF
end Sat
end GraphCert
