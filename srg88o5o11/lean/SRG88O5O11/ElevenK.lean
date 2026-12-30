import SRG88O5O11.ElevenAssembly
import SRG88O5O11.CensusK
import SRG88Kernel

/-!
# The computations for the prime 11, checked by the kernel

With them, `eleven_not_dvd_card_aut` (`Main.lean`) says that 11 does not divide the order of the automorphism group of
a strongly regular graph with parameters `(88, 27, 6, 9)`.

The finite computations (the census of orbit matrices, the positivity tables and the leaves of the
search for the two orbit matrices) are the theorems of `SRG88Kernel`, each proved by
`decide +kernel`: the Lean kernel evaluates the program.  No external solver or checker is involved;
the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace SRG88O5O11

open SRG88Check SRG88K

/-- The census of orbit matrices. -/
theorem censusOK_kernel : censusOK = true :=
  censusOK_of_censusAuxK SRG88Kernel.Census.censusK

theorem repsS0_eq : repsS0 = SRG88Kernel.REPS := by decide +kernel

theorem triplesK_eq : triplesK = SRG88Kernel.TRIPLES := by decide +kernel

/-- The kernel search for the first orbit matrix. -/
theorem kchecks1 : KChecks spec1K := by
  refine ⟨SRG88Kernel.M1.TASKS, SRG88Kernel.M1.TAB, ?_, ?_, ?_⟩
  · decide +kernel
  · have h : symL (spec1K.q spec1K.u spec1K.u) = SRG88Kernel.M1.SYMU := by decide +kernel
    rw [repsS0_eq, h]
    exact SRG88Kernel.M1.tabs
  · rw [triplesK_eq]
    exact SRG88Kernel.M1.leaves

/-- The kernel search for the second orbit matrix. -/
theorem kchecks3 : KChecks spec3 := by
  refine ⟨SRG88Kernel.M3.TASKS, SRG88Kernel.M3.TAB, ?_, ?_, ?_⟩
  · decide +kernel
  · have h : symL (spec3.q spec3.u spec3.u) = SRG88Kernel.M3.SYMU := by decide +kernel
    rw [repsS0_eq, h]
    exact SRG88Kernel.M3.tabs
  · rw [triplesK_eq]
    exact SRG88Kernel.M3.leaves

end SRG88O5O11
