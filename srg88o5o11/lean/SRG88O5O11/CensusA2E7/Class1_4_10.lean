import SRG88K.Data.A2E7.SolsRep1_4
import SRG88K.Data.A2E7.ClassesRep1_4
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_4

/-!
# The orbit matrices of the listed solutions `solsRep1_4`, piece 10: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_4

open SRG88K SRG88O5O11.Census

theorem pc_10 : (Rep1_4.data.piece 10 == clsRep1_4pc_10) = true := by decide +kernel
theorem tab_10 : gramTableOK clsRep1_4pc_10 clsRep1_4pc_10 clsRep1_4T_10 0 = true := by decide +kernel
theorem fix_10 : fixedTableOK clsRep1_4pc_10 Rep1_4.data.aL clsRep1_4A_10 = true := by decide +kernel
theorem sol_10 : solsRep1_4_10.all solOK = true := by decide +kernel
theorem cls_10_0 : zipAllOK (classOK clsRep1_4T_10 clsRep1_4A_10 omP5)
    ((solsRep1_4_10.drop (0 * 300)).take 300) ((clsRep1_4_10.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_10_1 : zipAllOK (classOK clsRep1_4T_10 clsRep1_4A_10 omP5)
    ((solsRep1_4_10.drop (1 * 300)).take 300) ((clsRep1_4_10.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_10_2 : zipAllOK (classOK clsRep1_4T_10 clsRep1_4A_10 omP5)
    ((solsRep1_4_10.drop (2 * 300)).take 300) ((clsRep1_4_10.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_10 : ∀ s ∈ solsRep1_4_10, HasClass (Rep1_4.data.piece 10) Rep1_4.data.aL omP5 s :=
  class_of_piece' _ _ pc_10 Rep1_4.data.aL rfl _ _ tab_10 fix_10 omP5 omP5_small _ sol_10
    (exists_of_bins _ _ clsRep1_4_10 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_10_0
      · exact cls_10_1
      · exact cls_10_2
      ))

end SRG88O5O11.Census.ClassRep1_4
