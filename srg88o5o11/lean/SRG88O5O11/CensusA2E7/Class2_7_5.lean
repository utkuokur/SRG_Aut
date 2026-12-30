import SRG88K.Data.A2E7.SolsRep2_7
import SRG88K.Data.A2E7.ClassesRep2_7
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_7

/-!
# The orbit matrices of the listed solutions `solsRep2_7`, piece 5: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_7

open SRG88K SRG88O5O11.Census

theorem pc_5 : (Rep2_7.data.piece 5 == clsRep2_7pc_5) = true := by decide +kernel
theorem tab_5 : gramTableOK clsRep2_7pc_5 clsRep2_7pc_5 clsRep2_7T_5 0 = true := by decide +kernel
theorem fix_5 : fixedTableOK clsRep2_7pc_5 Rep2_7.data.aL clsRep2_7A_5 = true := by decide +kernel
theorem sol_5 : solsRep2_7_5.all solOK = true := by decide +kernel
theorem cls_5_0 : zipAllOK (classOK clsRep2_7T_5 clsRep2_7A_5 omP5)
    ((solsRep2_7_5.drop (0 * 300)).take 300) ((clsRep2_7_5.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_5_1 : zipAllOK (classOK clsRep2_7T_5 clsRep2_7A_5 omP5)
    ((solsRep2_7_5.drop (1 * 300)).take 300) ((clsRep2_7_5.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_5_2 : zipAllOK (classOK clsRep2_7T_5 clsRep2_7A_5 omP5)
    ((solsRep2_7_5.drop (2 * 300)).take 300) ((clsRep2_7_5.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_5 : ∀ s ∈ solsRep2_7_5, HasClass (Rep2_7.data.piece 5) Rep2_7.data.aL omP5 s :=
  class_of_piece' _ _ pc_5 Rep2_7.data.aL rfl _ _ tab_5 fix_5 omP5 omP5_small _ sol_5
    (exists_of_bins _ _ clsRep2_7_5 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_5_0
      · exact cls_5_1
      · exact cls_5_2
      ))

end SRG88O5O11.Census.ClassRep2_7
