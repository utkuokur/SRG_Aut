import SRG88K.Data.A2E7.SolsRep1_4
import SRG88K.Data.A2E7.ClassesRep1_4
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_4

/-!
# The orbit matrices of the listed solutions `solsRep1_4`, piece 7: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_4

open SRG88K SRG88O5O11.Census

theorem pc_7 : (Rep1_4.data.piece 7 == clsRep1_4pc_7) = true := by decide +kernel
theorem tab_7 : gramTableOK clsRep1_4pc_7 clsRep1_4pc_7 clsRep1_4T_7 0 = true := by decide +kernel
theorem fix_7 : fixedTableOK clsRep1_4pc_7 Rep1_4.data.aL clsRep1_4A_7 = true := by decide +kernel
theorem sol_7 : solsRep1_4_7.all solOK = true := by decide +kernel
theorem cls_7_0 : zipAllOK (classOK clsRep1_4T_7 clsRep1_4A_7 omP5)
    ((solsRep1_4_7.drop (0 * 300)).take 300) ((clsRep1_4_7.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_7_1 : zipAllOK (classOK clsRep1_4T_7 clsRep1_4A_7 omP5)
    ((solsRep1_4_7.drop (1 * 300)).take 300) ((clsRep1_4_7.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_7_2 : zipAllOK (classOK clsRep1_4T_7 clsRep1_4A_7 omP5)
    ((solsRep1_4_7.drop (2 * 300)).take 300) ((clsRep1_4_7.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_7 : ∀ s ∈ solsRep1_4_7, HasClass (Rep1_4.data.piece 7) Rep1_4.data.aL omP5 s :=
  class_of_piece' _ _ pc_7 Rep1_4.data.aL rfl _ _ tab_7 fix_7 omP5 omP5_small _ sol_7
    (exists_of_bins _ _ clsRep1_4_7 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_7_0
      · exact cls_7_1
      · exact cls_7_2
      ))

end SRG88O5O11.Census.ClassRep1_4
