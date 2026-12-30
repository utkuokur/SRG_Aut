import SRG88K.Data.A2E7.SolsRep2_7
import SRG88K.Data.A2E7.ClassesRep2_7
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_7

/-!
# The orbit matrices of the listed solutions `solsRep2_7`, piece 1: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_7

open SRG88K SRG88O5O11.Census

theorem pc_1 : (Rep2_7.data.piece 1 == clsRep2_7pc_1) = true := by decide +kernel
theorem tab_1 : gramTableOK clsRep2_7pc_1 clsRep2_7pc_1 clsRep2_7T_1 0 = true := by decide +kernel
theorem fix_1 : fixedTableOK clsRep2_7pc_1 Rep2_7.data.aL clsRep2_7A_1 = true := by decide +kernel
theorem sol_1 : solsRep2_7_1.all solOK = true := by decide +kernel
theorem cls_1_0 : zipAllOK (classOK clsRep2_7T_1 clsRep2_7A_1 omP5)
    ((solsRep2_7_1.drop (0 * 300)).take 300) ((clsRep2_7_1.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_1_1 : zipAllOK (classOK clsRep2_7T_1 clsRep2_7A_1 omP5)
    ((solsRep2_7_1.drop (1 * 300)).take 300) ((clsRep2_7_1.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_1 : ∀ s ∈ solsRep2_7_1, HasClass (Rep2_7.data.piece 1) Rep2_7.data.aL omP5 s :=
  class_of_piece' _ _ pc_1 Rep2_7.data.aL rfl _ _ tab_1 fix_1 omP5 omP5_small _ sol_1
    (exists_of_bins _ _ clsRep2_7_1 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_1_0
      · exact cls_1_1
      ))

end SRG88O5O11.Census.ClassRep2_7
