import SRG88O5O11.CensusE8
import SRG88O5O11.CensusA2E7.Census
import SRG88O5O11.ConfSearchAll

/-!
# The formulas which CakePB verified to be unsatisfiable

The theorem for the prime 5 (`five_not_dvd_card_aut`, `Main.lean`) has one hypothesis on formulas: every formula of the list
`pbFormulas` is unsatisfiable (`GraphCert.PB.PBUnsat`).  The list has two parts, `censusFormulas` and `searchFormulas`.
Lean prints these formulas (`EmitCensusE8.lean`, `EmitCensusA2E7.lean`, `EmitConfSearch.lean`), and CakePB verified each
of them.  The proof uses them in the form of the statements `CertE8`, `CertA2E7` and `CertAll`.
-/

namespace SRG88O5O11

open SRG88K Census ConfSearch GraphCert.PB

/-- The census of the orbit matrices, 192 formulas: 12 for the lattice `⟨6⟩ ⊕ E₈` and 180 for `A₂ ⊕ E₇`, one for each
piece of the search, with the listed solutions excluded. -/
def censusFormulas : List (List PBConstraint) :=
  ((List.range 12).map fun k ↦ toPB (fullInst (instIII k) (solsE8.getD k []))) ++
    (List.range 15).flatMap fun j ↦ (List.range 12).map fun k ↦
      toPB (fullInst ((repsA.getD j RepData.nil).inst k) ((solsA.getD j []).getD k []))

/-- The search for configurations of 17 vectors, 75,331 formulas: one for each of the seven classes `C`, each of the 138
census matrices `Qof M` and each choice `m`, `m1` of the first two vectors.  The formulas which Lean refutes by their
bounds (`boundsBad`) are left out. -/
def searchFormulas : List (List PBConstraint) :=
  classes.flatMap fun C ↦ (List.range 138).flatMap fun M ↦ (R0 C (Qof M) (pre C)).flatMap fun m ↦
    ((R1 C (Qof M) (pre C) m).filter fun m1 ↦ (inst C (Qof M) (pre C) m m1).any boundsBad = false).map fun m1 ↦
      toPB (inst C (Qof M) (pre C) m m1)

/-- The 75,523 pseudo-Boolean formulas of the prime 5; the checker is CakePB. -/
def pbFormulas : List (List PBConstraint) := censusFormulas ++ searchFormulas

theorem certE8_of_census (h : ∀ L ∈ censusFormulas, PBUnsat L) : CertE8 := fun k hk ↦
  (List.forall_mem_append.mp h).1 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

theorem certA2E7_of_census (h : ∀ L ∈ censusFormulas, PBUnsat L) : CertA2E7 := fun j hj k hk ↦
  (List.forall_mem_append.mp h).2 _
    (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩)

theorem certAll_of_search (h : ∀ L ∈ searchFormulas, PBUnsat L) : CertAll := fun C hC M hM m hm m1 hm1 hb ↦
  h _ <| List.mem_flatMap.mpr ⟨C, hC, List.mem_flatMap.mpr ⟨M, List.mem_range.mpr hM, List.mem_flatMap.mpr ⟨m, hm,
    List.mem_map.mpr ⟨m1, List.mem_filter.mpr ⟨hm1, decide_eq_true hb⟩, rfl⟩⟩⟩⟩

end SRG88O5O11
