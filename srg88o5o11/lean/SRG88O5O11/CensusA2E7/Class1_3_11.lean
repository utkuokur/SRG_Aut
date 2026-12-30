import SRG88K.Data.A2E7.SolsRep1_3
import SRG88K.Data.A2E7.ClassesRep1_3
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_3

/-!
# The orbit matrices of the listed solutions `solsRep1_3`, piece 11: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_3

open SRG88K SRG88O5O11.Census

theorem pc_11 : (Rep1_3.data.piece 11 == clsRep1_3pc_11) = true := by decide +kernel
theorem tab_11 : gramTableOK clsRep1_3pc_11 clsRep1_3pc_11 clsRep1_3T_11 0 = true := by decide +kernel
theorem fix_11 : fixedTableOK clsRep1_3pc_11 Rep1_3.data.aL clsRep1_3A_11 = true := by decide +kernel
theorem sol_11 : solsRep1_3_11.all solOK = true := by decide +kernel
theorem cls_11_0 : zipAllOK (classOK clsRep1_3T_11 clsRep1_3A_11 omP5)
    ((solsRep1_3_11.drop (0 * 300)).take 300) ((clsRep1_3_11.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_11_1 : zipAllOK (classOK clsRep1_3T_11 clsRep1_3A_11 omP5)
    ((solsRep1_3_11.drop (1 * 300)).take 300) ((clsRep1_3_11.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_11_2 : zipAllOK (classOK clsRep1_3T_11 clsRep1_3A_11 omP5)
    ((solsRep1_3_11.drop (2 * 300)).take 300) ((clsRep1_3_11.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_11 : ∀ s ∈ solsRep1_3_11, HasClass (Rep1_3.data.piece 11) Rep1_3.data.aL omP5 s :=
  class_of_piece' _ _ pc_11 Rep1_3.data.aL rfl _ _ tab_11 fix_11 omP5 omP5_small _ sol_11
    (exists_of_bins _ _ clsRep1_3_11 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_11_0
      · exact cls_11_1
      · exact cls_11_2
      ))

end SRG88O5O11.Census.ClassRep1_3
