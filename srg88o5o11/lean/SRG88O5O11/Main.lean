import SRG88O5O11.Order5
import SRG88O5O11.ElevenK
import SRG88O5O11.Certificates
import GraphCert.StronglyRegular

/-!
# Main theorems: neither 11 nor 5 divides the order of the automorphism group of an srg(88, 27, 6, 9)

* The prime 11 (`eleven_not_dvd_card_aut`): proved in Lean alone, without any hypothesis on formulas.  Every
  computation is evaluated by the kernel (`ElevenK.lean`).
* The prime 5 (`five_not_dvd_card_aut`): proved in Lean (`Order5.lean`) from one hypothesis, which says that
  every formula of the explicit list `pbFormulas` (`Certificates.lean`) is unsatisfiable.  These are 75,523
  pseudo-Boolean formulas, printed by Lean: 192 for the census of the orbit matrices and 75,331 for the search in the
  seven class lattices.  All of them were verified by CakePB, the proof checker for pseudo-Boolean
  formulas verified in HOL4; the proofs and their receipts are the two proof archives of the project
  (`artifact/srg88o5_census`, `artifact/srg88o5_search`; see `REFEREE.md` at the top of the repository).

The theorems hold for graphs on any finite vertex type; the proofs pass to `Fin 88` with
`GraphCert.not_dvd_card_aut_of_fin`.  They depend on `propext`, `Classical.choice` and `Quot.sound` only.  This file is
not imported by the root `SRG88O5O11.lean` (it pulls in the generated data of both primes); build it by name:
`lake build SRG88O5O11.Main`.
-/

namespace SRG88O5O11

open GraphCert.PB Order5

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The prime 11.**  The order of the automorphism group of a strongly regular graph with parameters
`(88, 27, 6, 9)` is not divisible by 11. -/
theorem eleven_not_dvd_card_aut
    (hG : G.IsSRGWith 88 27 6 9) :
    ¬11 ∣ Nat.card (G ≃g G) :=
  GraphCert.not_dvd_card_aut_of_fin
    (fun _ _ hH ↦ eleven_not_dvd_card_aut_of_kchecks censusOK_kernel kchecks1 kchecks3 hH) hG

/-- **The prime 5.**  Given the verdicts of CakePB, the order of the automorphism group of a strongly regular graph with
parameters `(88, 27, 6, 9)` is not divisible by 5 (Cauchy's theorem and `no_order_five`). -/
theorem five_not_dvd_card_aut
    (hpb : ∀ L ∈ pbFormulas, PBUnsat L)
    (hG : G.IsSRGWith 88 27 6 9) :
    ¬5 ∣ Nat.card (G ≃g G) := by
  refine GraphCert.not_dvd_card_aut_of_fin (fun H _ hH hdvd ↦ ?_) hG
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨σ, hord⟩ := GraphCert.exists_graphAut_orderOf_eq_prime H 5 hdvd
  obtain ⟨hcensus, hsearch⟩ := List.forall_mem_append.mp hpb
  exact no_order_five hH σ hord (certE8_of_census hcensus) (certA2E7_of_census hcensus) (certAll_of_search hsearch)

#print axioms eleven_not_dvd_card_aut
#print axioms five_not_dvd_card_aut

end SRG88O5O11
