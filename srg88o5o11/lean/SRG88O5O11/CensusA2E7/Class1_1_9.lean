import SRG88K.Data.A2E7.SolsRep1_1
import SRG88K.Data.A2E7.ClassesRep1_1
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_1

/-!
# The orbit matrices of the listed solutions `solsRep1_1`, piece 9: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_1

open SRG88K SRG88O5O11.Census

theorem pc_9 : (Rep1_1.data.piece 9 == clsRep1_1pc_9) = true := by decide +kernel
theorem tab_9 : gramTableOK clsRep1_1pc_9 clsRep1_1pc_9 clsRep1_1T_9 0 = true := by decide +kernel
theorem fix_9 : fixedTableOK clsRep1_1pc_9 Rep1_1.data.aL clsRep1_1A_9 = true := by decide +kernel
theorem sol_9 : solsRep1_1_9.all solOK = true := by decide +kernel
theorem cls_9_0 : zipAllOK (classOK clsRep1_1T_9 clsRep1_1A_9 omP5)
    ((solsRep1_1_9.drop (0 * 300)).take 300) ((clsRep1_1_9.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_9_1 : zipAllOK (classOK clsRep1_1T_9 clsRep1_1A_9 omP5)
    ((solsRep1_1_9.drop (1 * 300)).take 300) ((clsRep1_1_9.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_9_2 : zipAllOK (classOK clsRep1_1T_9 clsRep1_1A_9 omP5)
    ((solsRep1_1_9.drop (2 * 300)).take 300) ((clsRep1_1_9.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_9 : ∀ s ∈ solsRep1_1_9, HasClass (Rep1_1.data.piece 9) Rep1_1.data.aL omP5 s :=
  class_of_piece' _ _ pc_9 Rep1_1.data.aL rfl _ _ tab_9 fix_9 omP5 omP5_small _ sol_9
    (exists_of_bins _ _ clsRep1_1_9 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_9_0
      · exact cls_9_1
      · exact cls_9_2
      ))

end SRG88O5O11.Census.ClassRep1_1
