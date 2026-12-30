import SRG88O5O11.CensusA2E7.Class1_0
import SRG88O5O11.CensusA2E7.Class1_1
import SRG88O5O11.CensusA2E7.Class1_2
import SRG88O5O11.CensusA2E7.Class1_3
import SRG88O5O11.CensusA2E7.Class1_4
import SRG88O5O11.CensusA2E7.Class2_0
import SRG88O5O11.CensusA2E7.Class2_1
import SRG88O5O11.CensusA2E7.Class2_2
import SRG88O5O11.CensusA2E7.Class2_3
import SRG88O5O11.CensusA2E7.Class2_4
import SRG88O5O11.CensusA2E7.Class2_5
import SRG88O5O11.CensusA2E7.Class2_6
import SRG88O5O11.CensusA2E7.Class2_7
import SRG88O5O11.CensusA2E7.Class2_8
import SRG88O5O11.CensusA2E7.Class2_9
import SRG88O5O11.CensusA2E7.Table
import SRG88O5O11.CensusNormalA2

/-!
# The census in `A₂ ⊕ E₇`: the 15 representatives together (generated)

Written by `tools/srg88/census_parent/a2e7_census.py glue`.  `CertA2E7` is the statement verified by CakePB:
for each of the 15 representatives and each of its twelve pieces, the instance with the listed solutions
excluded (printed by `EmitCensusA2E7.lean`) is unsatisfiable.
-/

namespace SRG88O5O11.Census

open SRG88K

/-- The listed solutions of all representatives. -/
def solsA : List (List (List (List ℕ))) := [solsRep1_0, solsRep1_1, solsRep1_2, solsRep1_3, solsRep1_4, solsRep2_0, solsRep2_1, solsRep2_2, solsRep2_3, solsRep2_4, solsRep2_5, solsRep2_6, solsRep2_7, solsRep2_8, solsRep2_9]

/-- The empty data (default value). -/
def RepData.nil : RepData := ⟨[], [], [], [], []⟩

/-- **The statement verified by CakePB.** -/
def CertA2E7 : Prop := ∀ j < 15, ∀ k < 12,
  GraphCert.PB.PBUnsat (toPB (fullInst ((repsA.getD j RepData.nil).inst k) ((solsA.getD j []).getD k [])))

theorem repsA_sat : ∀ j < 15, (repsA.getD j RepData.nil).Sat := by
  intro j hj
  interval_cases j
  · exact Rep1_0.sat
  · exact Rep1_1.sat
  · exact Rep1_2.sat
  · exact Rep1_3.sat
  · exact Rep1_4.sat
  · exact Rep2_0.sat
  · exact Rep2_1.sat
  · exact Rep2_2.sat
  · exact Rep2_3.sat
  · exact Rep2_4.sat
  · exact Rep2_5.sat
  · exact Rep2_6.sat
  · exact Rep2_7.sat
  · exact Rep2_8.sat
  · exact Rep2_9.sat

theorem solsA_ok : ∀ j < 15, ∀ k < 12, ((solsA.getD j []).getD k []).all solOK = true := by
  intro j hj k hk
  interval_cases j <;> interval_cases k
  · exact ClassRep1_0.sol_0
  · exact ClassRep1_0.sol_1
  · exact ClassRep1_0.sol_2
  · exact ClassRep1_0.sol_3
  · exact ClassRep1_0.sol_4
  · exact ClassRep1_0.sol_5
  · exact ClassRep1_0.sol_6
  · exact ClassRep1_0.sol_7
  · exact ClassRep1_0.sol_8
  · exact ClassRep1_0.sol_9
  · exact ClassRep1_0.sol_10
  · exact ClassRep1_0.sol_11
  · exact ClassRep1_1.sol_0
  · exact ClassRep1_1.sol_1
  · exact ClassRep1_1.sol_2
  · exact ClassRep1_1.sol_3
  · exact ClassRep1_1.sol_4
  · exact ClassRep1_1.sol_5
  · exact ClassRep1_1.sol_6
  · exact ClassRep1_1.sol_7
  · exact ClassRep1_1.sol_8
  · exact ClassRep1_1.sol_9
  · exact ClassRep1_1.sol_10
  · exact ClassRep1_1.sol_11
  · exact ClassRep1_2.sol_0
  · exact ClassRep1_2.sol_1
  · exact ClassRep1_2.sol_2
  · exact ClassRep1_2.sol_3
  · exact ClassRep1_2.sol_4
  · exact ClassRep1_2.sol_5
  · exact ClassRep1_2.sol_6
  · exact ClassRep1_2.sol_7
  · exact ClassRep1_2.sol_8
  · exact ClassRep1_2.sol_9
  · exact ClassRep1_2.sol_10
  · exact ClassRep1_2.sol_11
  · exact ClassRep1_3.sol_0
  · exact ClassRep1_3.sol_1
  · exact ClassRep1_3.sol_2
  · exact ClassRep1_3.sol_3
  · exact ClassRep1_3.sol_4
  · exact ClassRep1_3.sol_5
  · exact ClassRep1_3.sol_6
  · exact ClassRep1_3.sol_7
  · exact ClassRep1_3.sol_8
  · exact ClassRep1_3.sol_9
  · exact ClassRep1_3.sol_10
  · exact ClassRep1_3.sol_11
  · exact ClassRep1_4.sol_0
  · exact ClassRep1_4.sol_1
  · exact ClassRep1_4.sol_2
  · exact ClassRep1_4.sol_3
  · exact ClassRep1_4.sol_4
  · exact ClassRep1_4.sol_5
  · exact ClassRep1_4.sol_6
  · exact ClassRep1_4.sol_7
  · exact ClassRep1_4.sol_8
  · exact ClassRep1_4.sol_9
  · exact ClassRep1_4.sol_10
  · exact ClassRep1_4.sol_11
  · exact ClassRep2_0.sol_0
  · exact ClassRep2_0.sol_1
  · exact ClassRep2_0.sol_2
  · exact ClassRep2_0.sol_3
  · exact ClassRep2_0.sol_4
  · exact ClassRep2_0.sol_5
  · exact ClassRep2_0.sol_6
  · exact ClassRep2_0.sol_7
  · exact ClassRep2_0.sol_8
  · exact ClassRep2_0.sol_9
  · exact ClassRep2_0.sol_10
  · exact ClassRep2_0.sol_11
  · exact ClassRep2_1.sol_0
  · exact ClassRep2_1.sol_1
  · exact ClassRep2_1.sol_2
  · exact ClassRep2_1.sol_3
  · exact ClassRep2_1.sol_4
  · exact ClassRep2_1.sol_5
  · exact ClassRep2_1.sol_6
  · exact ClassRep2_1.sol_7
  · exact ClassRep2_1.sol_8
  · exact ClassRep2_1.sol_9
  · exact ClassRep2_1.sol_10
  · exact ClassRep2_1.sol_11
  · exact ClassRep2_2.sol_0
  · exact ClassRep2_2.sol_1
  · exact ClassRep2_2.sol_2
  · exact ClassRep2_2.sol_3
  · exact ClassRep2_2.sol_4
  · exact ClassRep2_2.sol_5
  · exact ClassRep2_2.sol_6
  · exact ClassRep2_2.sol_7
  · exact ClassRep2_2.sol_8
  · exact ClassRep2_2.sol_9
  · exact ClassRep2_2.sol_10
  · exact ClassRep2_2.sol_11
  · exact ClassRep2_3.sol_0
  · exact ClassRep2_3.sol_1
  · exact ClassRep2_3.sol_2
  · exact ClassRep2_3.sol_3
  · exact ClassRep2_3.sol_4
  · exact ClassRep2_3.sol_5
  · exact ClassRep2_3.sol_6
  · exact ClassRep2_3.sol_7
  · exact ClassRep2_3.sol_8
  · exact ClassRep2_3.sol_9
  · exact ClassRep2_3.sol_10
  · exact ClassRep2_3.sol_11
  · exact ClassRep2_4.sol_0
  · exact ClassRep2_4.sol_1
  · exact ClassRep2_4.sol_2
  · exact ClassRep2_4.sol_3
  · exact ClassRep2_4.sol_4
  · exact ClassRep2_4.sol_5
  · exact ClassRep2_4.sol_6
  · exact ClassRep2_4.sol_7
  · exact ClassRep2_4.sol_8
  · exact ClassRep2_4.sol_9
  · exact ClassRep2_4.sol_10
  · exact ClassRep2_4.sol_11
  · exact ClassRep2_5.sol_0
  · exact ClassRep2_5.sol_1
  · exact ClassRep2_5.sol_2
  · exact ClassRep2_5.sol_3
  · exact ClassRep2_5.sol_4
  · exact ClassRep2_5.sol_5
  · exact ClassRep2_5.sol_6
  · exact ClassRep2_5.sol_7
  · exact ClassRep2_5.sol_8
  · exact ClassRep2_5.sol_9
  · exact ClassRep2_5.sol_10
  · exact ClassRep2_5.sol_11
  · exact ClassRep2_6.sol_0
  · exact ClassRep2_6.sol_1
  · exact ClassRep2_6.sol_2
  · exact ClassRep2_6.sol_3
  · exact ClassRep2_6.sol_4
  · exact ClassRep2_6.sol_5
  · exact ClassRep2_6.sol_6
  · exact ClassRep2_6.sol_7
  · exact ClassRep2_6.sol_8
  · exact ClassRep2_6.sol_9
  · exact ClassRep2_6.sol_10
  · exact ClassRep2_6.sol_11
  · exact ClassRep2_7.sol_0
  · exact ClassRep2_7.sol_1
  · exact ClassRep2_7.sol_2
  · exact ClassRep2_7.sol_3
  · exact ClassRep2_7.sol_4
  · exact ClassRep2_7.sol_5
  · exact ClassRep2_7.sol_6
  · exact ClassRep2_7.sol_7
  · exact ClassRep2_7.sol_8
  · exact ClassRep2_7.sol_9
  · exact ClassRep2_7.sol_10
  · exact ClassRep2_7.sol_11
  · exact ClassRep2_8.sol_0
  · exact ClassRep2_8.sol_1
  · exact ClassRep2_8.sol_2
  · exact ClassRep2_8.sol_3
  · exact ClassRep2_8.sol_4
  · exact ClassRep2_8.sol_5
  · exact ClassRep2_8.sol_6
  · exact ClassRep2_8.sol_7
  · exact ClassRep2_8.sol_8
  · exact ClassRep2_8.sol_9
  · exact ClassRep2_8.sol_10
  · exact ClassRep2_8.sol_11
  · exact ClassRep2_9.sol_0
  · exact ClassRep2_9.sol_1
  · exact ClassRep2_9.sol_2
  · exact ClassRep2_9.sol_3
  · exact ClassRep2_9.sol_4
  · exact ClassRep2_9.sol_5
  · exact ClassRep2_9.sol_6
  · exact ClassRep2_9.sol_7
  · exact ClassRep2_9.sol_8
  · exact ClassRep2_9.sol_9
  · exact ClassRep2_9.sol_10
  · exact ClassRep2_9.sol_11

theorem classA_all : ∀ j < 15, ∀ k < 12, ∀ s ∈ (solsA.getD j []).getD k [],
    HasClass ((repsA.getD j RepData.nil).piece k) (repsA.getD j RepData.nil).aL omP5 s := by
  intro j hj k hk
  interval_cases j <;> interval_cases k
  · exact ClassRep1_0.piece_0
  · exact ClassRep1_0.piece_1
  · exact ClassRep1_0.piece_2
  · exact ClassRep1_0.piece_3
  · exact ClassRep1_0.piece_4
  · exact ClassRep1_0.piece_5
  · exact ClassRep1_0.piece_6
  · exact ClassRep1_0.piece_7
  · exact ClassRep1_0.piece_8
  · exact ClassRep1_0.piece_9
  · exact ClassRep1_0.piece_10
  · exact ClassRep1_0.piece_11
  · exact ClassRep1_1.piece_0
  · exact ClassRep1_1.piece_1
  · exact ClassRep1_1.piece_2
  · exact ClassRep1_1.piece_3
  · exact ClassRep1_1.piece_4
  · exact ClassRep1_1.piece_5
  · exact ClassRep1_1.piece_6
  · exact ClassRep1_1.piece_7
  · exact ClassRep1_1.piece_8
  · exact ClassRep1_1.piece_9
  · exact ClassRep1_1.piece_10
  · exact ClassRep1_1.piece_11
  · exact ClassRep1_2.piece_0
  · exact ClassRep1_2.piece_1
  · exact ClassRep1_2.piece_2
  · exact ClassRep1_2.piece_3
  · exact ClassRep1_2.piece_4
  · exact ClassRep1_2.piece_5
  · exact ClassRep1_2.piece_6
  · exact ClassRep1_2.piece_7
  · exact ClassRep1_2.piece_8
  · exact ClassRep1_2.piece_9
  · exact ClassRep1_2.piece_10
  · exact ClassRep1_2.piece_11
  · exact ClassRep1_3.piece_0
  · exact ClassRep1_3.piece_1
  · exact ClassRep1_3.piece_2
  · exact ClassRep1_3.piece_3
  · exact ClassRep1_3.piece_4
  · exact ClassRep1_3.piece_5
  · exact ClassRep1_3.piece_6
  · exact ClassRep1_3.piece_7
  · exact ClassRep1_3.piece_8
  · exact ClassRep1_3.piece_9
  · exact ClassRep1_3.piece_10
  · exact ClassRep1_3.piece_11
  · exact ClassRep1_4.piece_0
  · exact ClassRep1_4.piece_1
  · exact ClassRep1_4.piece_2
  · exact ClassRep1_4.piece_3
  · exact ClassRep1_4.piece_4
  · exact ClassRep1_4.piece_5
  · exact ClassRep1_4.piece_6
  · exact ClassRep1_4.piece_7
  · exact ClassRep1_4.piece_8
  · exact ClassRep1_4.piece_9
  · exact ClassRep1_4.piece_10
  · exact ClassRep1_4.piece_11
  · exact ClassRep2_0.piece_0
  · exact ClassRep2_0.piece_1
  · exact ClassRep2_0.piece_2
  · exact ClassRep2_0.piece_3
  · exact ClassRep2_0.piece_4
  · exact ClassRep2_0.piece_5
  · exact ClassRep2_0.piece_6
  · exact ClassRep2_0.piece_7
  · exact ClassRep2_0.piece_8
  · exact ClassRep2_0.piece_9
  · exact ClassRep2_0.piece_10
  · exact ClassRep2_0.piece_11
  · exact ClassRep2_1.piece_0
  · exact ClassRep2_1.piece_1
  · exact ClassRep2_1.piece_2
  · exact ClassRep2_1.piece_3
  · exact ClassRep2_1.piece_4
  · exact ClassRep2_1.piece_5
  · exact ClassRep2_1.piece_6
  · exact ClassRep2_1.piece_7
  · exact ClassRep2_1.piece_8
  · exact ClassRep2_1.piece_9
  · exact ClassRep2_1.piece_10
  · exact ClassRep2_1.piece_11
  · exact ClassRep2_2.piece_0
  · exact ClassRep2_2.piece_1
  · exact ClassRep2_2.piece_2
  · exact ClassRep2_2.piece_3
  · exact ClassRep2_2.piece_4
  · exact ClassRep2_2.piece_5
  · exact ClassRep2_2.piece_6
  · exact ClassRep2_2.piece_7
  · exact ClassRep2_2.piece_8
  · exact ClassRep2_2.piece_9
  · exact ClassRep2_2.piece_10
  · exact ClassRep2_2.piece_11
  · exact ClassRep2_3.piece_0
  · exact ClassRep2_3.piece_1
  · exact ClassRep2_3.piece_2
  · exact ClassRep2_3.piece_3
  · exact ClassRep2_3.piece_4
  · exact ClassRep2_3.piece_5
  · exact ClassRep2_3.piece_6
  · exact ClassRep2_3.piece_7
  · exact ClassRep2_3.piece_8
  · exact ClassRep2_3.piece_9
  · exact ClassRep2_3.piece_10
  · exact ClassRep2_3.piece_11
  · exact ClassRep2_4.piece_0
  · exact ClassRep2_4.piece_1
  · exact ClassRep2_4.piece_2
  · exact ClassRep2_4.piece_3
  · exact ClassRep2_4.piece_4
  · exact ClassRep2_4.piece_5
  · exact ClassRep2_4.piece_6
  · exact ClassRep2_4.piece_7
  · exact ClassRep2_4.piece_8
  · exact ClassRep2_4.piece_9
  · exact ClassRep2_4.piece_10
  · exact ClassRep2_4.piece_11
  · exact ClassRep2_5.piece_0
  · exact ClassRep2_5.piece_1
  · exact ClassRep2_5.piece_2
  · exact ClassRep2_5.piece_3
  · exact ClassRep2_5.piece_4
  · exact ClassRep2_5.piece_5
  · exact ClassRep2_5.piece_6
  · exact ClassRep2_5.piece_7
  · exact ClassRep2_5.piece_8
  · exact ClassRep2_5.piece_9
  · exact ClassRep2_5.piece_10
  · exact ClassRep2_5.piece_11
  · exact ClassRep2_6.piece_0
  · exact ClassRep2_6.piece_1
  · exact ClassRep2_6.piece_2
  · exact ClassRep2_6.piece_3
  · exact ClassRep2_6.piece_4
  · exact ClassRep2_6.piece_5
  · exact ClassRep2_6.piece_6
  · exact ClassRep2_6.piece_7
  · exact ClassRep2_6.piece_8
  · exact ClassRep2_6.piece_9
  · exact ClassRep2_6.piece_10
  · exact ClassRep2_6.piece_11
  · exact ClassRep2_7.piece_0
  · exact ClassRep2_7.piece_1
  · exact ClassRep2_7.piece_2
  · exact ClassRep2_7.piece_3
  · exact ClassRep2_7.piece_4
  · exact ClassRep2_7.piece_5
  · exact ClassRep2_7.piece_6
  · exact ClassRep2_7.piece_7
  · exact ClassRep2_7.piece_8
  · exact ClassRep2_7.piece_9
  · exact ClassRep2_7.piece_10
  · exact ClassRep2_7.piece_11
  · exact ClassRep2_8.piece_0
  · exact ClassRep2_8.piece_1
  · exact ClassRep2_8.piece_2
  · exact ClassRep2_8.piece_3
  · exact ClassRep2_8.piece_4
  · exact ClassRep2_8.piece_5
  · exact ClassRep2_8.piece_6
  · exact ClassRep2_8.piece_7
  · exact ClassRep2_8.piece_8
  · exact ClassRep2_8.piece_9
  · exact ClassRep2_8.piece_10
  · exact ClassRep2_8.piece_11
  · exact ClassRep2_9.piece_0
  · exact ClassRep2_9.piece_1
  · exact ClassRep2_9.piece_2
  · exact ClassRep2_9.piece_3
  · exact ClassRep2_9.piece_4
  · exact ClassRep2_9.piece_5
  · exact ClassRep2_9.piece_6
  · exact ClassRep2_9.piece_7
  · exact ClassRep2_9.piece_8
  · exact ClassRep2_9.piece_9
  · exact ClassRep2_9.piece_10
  · exact ClassRep2_9.piece_11

/-- The representatives of the triples for the first `m` are in the list `repsA`. -/
theorem reps1_index : ∀ t ∈ reps1, ∃ j < 15, (repsA.getD j RepData.nil).mL = m1L ∧
    (repsA.getD j RepData.nil).aL = t := by decide +kernel

/-- The representatives of the triples for the second `m` are in the list `repsA`. -/
theorem reps2_index : ∀ t ∈ reps2, ∃ j < 15, (repsA.getD j RepData.nil).mL = m2L ∧
    (repsA.getD j RepData.nil).aL = t := by decide +kernel

end SRG88O5O11.Census
