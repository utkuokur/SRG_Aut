import SRG88K.Data.A2E7.SolsRep1_4
import SRG88K.Data.A2E7.ClassesRep1_4
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_4

/-!
# The orbit matrices of the listed solutions `solsRep1_4`, piece 2: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_4

open SRG88K SRG88O5O11.Census

theorem pc_2 : (Rep1_4.data.piece 2 == clsRep1_4pc_2) = true := by decide +kernel
theorem tab_2 : gramTableOK clsRep1_4pc_2 clsRep1_4pc_2 clsRep1_4T_2 0 = true := by decide +kernel
theorem fix_2 : fixedTableOK clsRep1_4pc_2 Rep1_4.data.aL clsRep1_4A_2 = true := by decide +kernel
theorem sol_2 : solsRep1_4_2.all solOK = true := by decide +kernel
theorem cls_2_0 : zipAllOK (classOK clsRep1_4T_2 clsRep1_4A_2 omP5)
    ((solsRep1_4_2.drop (0 * 300)).take 300) ((clsRep1_4_2.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_2_1 : zipAllOK (classOK clsRep1_4T_2 clsRep1_4A_2 omP5)
    ((solsRep1_4_2.drop (1 * 300)).take 300) ((clsRep1_4_2.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_2_2 : zipAllOK (classOK clsRep1_4T_2 clsRep1_4A_2 omP5)
    ((solsRep1_4_2.drop (2 * 300)).take 300) ((clsRep1_4_2.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_2 : ∀ s ∈ solsRep1_4_2, HasClass (Rep1_4.data.piece 2) Rep1_4.data.aL omP5 s :=
  class_of_piece' _ _ pc_2 Rep1_4.data.aL rfl _ _ tab_2 fix_2 omP5 omP5_small _ sol_2
    (exists_of_bins _ _ clsRep1_4_2 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_2_0
      · exact cls_2_1
      · exact cls_2_2
      ))

end SRG88O5O11.Census.ClassRep1_4
