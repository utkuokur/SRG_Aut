import SRG88K.Data.A2E7.SolsRep1_3
import SRG88K.Data.A2E7.ClassesRep1_3
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_3

/-!
# The orbit matrices of the listed solutions `solsRep1_3`, piece 1: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_3

open SRG88K SRG88O5O11.Census

theorem pc_1 : (Rep1_3.data.piece 1 == clsRep1_3pc_1) = true := by decide +kernel
theorem tab_1 : gramTableOK clsRep1_3pc_1 clsRep1_3pc_1 clsRep1_3T_1 0 = true := by decide +kernel
theorem fix_1 : fixedTableOK clsRep1_3pc_1 Rep1_3.data.aL clsRep1_3A_1 = true := by decide +kernel
theorem sol_1 : solsRep1_3_1.all solOK = true := by decide +kernel
theorem cls_1_0 : zipAllOK (classOK clsRep1_3T_1 clsRep1_3A_1 omP5)
    ((solsRep1_3_1.drop (0 * 300)).take 300) ((clsRep1_3_1.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_1_1 : zipAllOK (classOK clsRep1_3T_1 clsRep1_3A_1 omP5)
    ((solsRep1_3_1.drop (1 * 300)).take 300) ((clsRep1_3_1.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_1_2 : zipAllOK (classOK clsRep1_3T_1 clsRep1_3A_1 omP5)
    ((solsRep1_3_1.drop (2 * 300)).take 300) ((clsRep1_3_1.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_1 : ∀ s ∈ solsRep1_3_1, HasClass (Rep1_3.data.piece 1) Rep1_3.data.aL omP5 s :=
  class_of_piece' _ _ pc_1 Rep1_3.data.aL rfl _ _ tab_1 fix_1 omP5 omP5_small _ sol_1
    (exists_of_bins _ _ clsRep1_3_1 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_1_0
      · exact cls_1_1
      · exact cls_1_2
      ))

end SRG88O5O11.Census.ClassRep1_3
