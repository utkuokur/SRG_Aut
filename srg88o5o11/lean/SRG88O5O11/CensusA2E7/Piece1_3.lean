import SRG88K.Data.PieceA2E7
import SRG88O5O11.CensusA2E7.Rep1_3
import SRG88O5O11.CensusRep

/-!
# The twelve pieces of the representative 3 for the vector `m` number 1 (generated)

Written by `tools/srg88/census_parent/a2e7_pieces.py`.
-/

namespace SRG88O5O11.Census.Rep1_3

open SRG88K SRG88O5O11.Census

/-- The hyperbolic pairs `[e1, e2, f1, f2]`. -/
def hyp : List (List ℤ) := hypA1.getD 3 []

/-- The test vectors. -/
def tests : List (List ℤ) := testsA2E7 ++ [a0, a1, a2]

theorem hyp_ok : hypOK true m1L a0 a1 a2 (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 []) (hyp.getD 3 []) = true := by
  decide +kernel

theorem tests_ok : tests.all (testOK true) = true := by decide +kernel

open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.AmbientShortVectors in
/-- **Every configuration with these fixed-vertex vectors satisfies the instance of one of the twelve
pieces.** -/
theorem piece {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 m1L)) a u) (ha : ∀ i, a i = vec16 (fn16 (![a0, a1, a2] i))) :
    ∃ ln ∈ lines, ∃ idx : Fin 17 → ℕ,
      (∀ t, idx t < (pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 [])
        (hyp.getD 3 []) ln).length) ∧
      (∀ cn ∈ mkInst m1L [a0, a1, a2] tests (pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 [])
          (hyp.getD 2 []) (hyp.getD 3 []) ln),
        cn.holds (assign (pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 [])
          (hyp.getD 3 []) ln).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 [])
        (hyp.getD 3 []) ln).getD (idx t) (0, [])).2) :=
  piece_sat2 m1L ![a0, a1, a2] rfl (fun i => by fin_cases i <;> rfl) c40 c30 h ha (fun t => cand h ha t)
    _ _ _ _ hyp_ok tests tests_ok

/-- The data of this representative. -/
def data : RepData := ⟨m1L, [a0, a1, a2], candsOf c40 c30, hyp, tests⟩

theorem sat : data.Sat := fun a u h ha =>
  RepData.sat_of_lines data u (piece h fun i => by rw [ha i]; fin_cases i <;> rfl)

end SRG88O5O11.Census.Rep1_3
