/-
The definitions of this file are those of `Std.Sat.CNF` in Lean 4.30 (`Std/Sat/CNF/Basic.lean`, `Literal.lean`;
Copyright (c) 2024 Lean FRO, LLC, and Amazon.com, Inc. or its affiliates; Apache 2.0; authors Kim Morrison,
Josh Clune), taken over under the namespace `GraphCert.Sat`.
-/

/-!
# Formulas in conjunctive normal form, and what "unsatisfiable" means

`CNF.Unsat F`: no assignment satisfies every clause of `F`.  This is the one definition behind every cake_lpr
certificate of the repository: a hypothesis of a main theorem is `CNF.Unsat F` for a formula `F` that Lean
defines, and cake_lpr verified "unsatisfiable" for the DIMACS text of `F` that Lean prints
(`GraphCert/SAT/Dimacs.lean`; reading that text back gives `F`: `GraphCert/SAT/DimacsParse.lean`).

The definitions are in this repository and not taken from Lean's standard library, because the standard library
changed its representation of clauses after Lean 4.30 (to packed arrays), and the meaning of the hypotheses of our
theorems should not depend on the version of a library (`StdCNF.lean`: the two agree).  This file imports nothing.
-/

namespace GraphCert
namespace Sat

universe u
variable {α : Type u}

/-- A literal: a variable and its polarity.  `(v, true)` is the variable `v`, `(v, false)` its negation. -/
abbrev Literal (α : Type u) := α × Bool

/-- A clause: a list of literals.  The literal `(i, b)` is satisfied if the assignment to `i` agrees with `b`. -/
abbrev CNF.Clause (α : Type u) : Type u := List (Literal α)

/-- A formula in conjunctive normal form: its clauses. -/
structure CNF (α : Type u) where
  clauses : Array (CNF.Clause α)

namespace CNF

/-- The value of a clause under the assignment `a`. -/
def Clause.eval (a : α → Bool) (c : Clause α) : Bool := c.any fun (i, n) => a i == n

@[simp] theorem Clause.eval_nil (a : α → Bool) : Clause.eval a [] = false := rfl
@[simp] theorem Clause.eval_cons (a : α → Bool) {i : Literal α} {c : Clause α} :
    Clause.eval a (i :: c) = (a i.1 == i.2 || Clause.eval a c) := rfl

/-- The value of a formula under the assignment `a`: every clause is satisfied. -/
def eval (a : α → Bool) (f : CNF α) : Bool := f.clauses.all fun c => c.eval a

/-- The assignment satisfies the formula. -/
def Sat (a : α → Bool) (f : CNF α) : Prop := eval a f = true

/-- **The formula is unsatisfiable**: no assignment satisfies it. -/
def Unsat (f : CNF α) : Prop := ∀ a, eval a f = false

end CNF

end Sat
end GraphCert
