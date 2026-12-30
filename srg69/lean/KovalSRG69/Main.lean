import KovalSRG69.Conditional
import KovalSRG69.Catalogue.Facts.All

/-!
# Main theorem: there is no srg(69, 20, 7, 5)

This is a theorem of A. Kovaľ (*There is no strongly regular graph with parameters (69, 20, 7, 5)*, Theorem 1.1).
`not_isSRGWith_69_20_7_5` has two hypotheses.  Each says that every formula of an explicit list (`Conditional.lean`) is
unsatisfiable:

* `hpb`: the 186 pseudo-Boolean formulas `pbFormulas`.  They show that no 69 octads of the binary Golay code form a
  2-(24, 8, 7) design (Brouwer and Calderbank).  All of them were verified by CakePB.
* `hcnf`: the six formulas in conjunctive normal form `cnfFormulas`.  They exclude the six classes of cases which the
  kernel checks of the catalogue leave over (Kovaľ, Section 8).  All of them were verified by cake_lpr.

Lean prints the formulas.  CakePB and cake_lpr are proof checkers which are themselves verified in HOL4; the proofs and
their receipts are the proof archive of the project (`artifact/srg69`; see `REFEREE.md` at the top of the repository).

The proof is `not_isSRGWith_of_facts` (`Conditional.lean`) with the facts of the 665 lattices of Borcherds' table
(`Catalogue.Facts.catalogueFacts`, in the generated file `Catalogue/Facts/All.lean`, which imports the generated files
of all lattices): to build the present file is the kernel check of the whole catalogue (Kovaľ, Sections 7 and 8).

The theorem holds for graphs on any finite vertex type.  It depends on `propext`, `Classical.choice` and `Quot.sound`
only.
-/

namespace KovalSRG69

open GraphCert.PB GraphCert.Sat

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **There is no strongly regular graph with parameters `(69, 20, 7, 5)`** (Kovaľ, Theorem 1.1).  The hypotheses are
the verdicts of CakePB on the 186 formulas `pbFormulas` and of cake_lpr on the six formulas `cnfFormulas`. -/
theorem not_isSRGWith_69_20_7_5
    (hpb : ∀ L ∈ pbFormulas, PBUnsat L)
    (hcnf : ∀ F ∈ cnfFormulas, CNF.Unsat F) :
    ¬G.IsSRGWith 69 20 7 5 :=
  not_isSRGWith_of_facts hpb (Catalogue.Facts.catalogueFacts hcnf) G

#print axioms not_isSRGWith_69_20_7_5

end KovalSRG69
