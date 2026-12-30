import SRG88K.Data.A2E7.SolsRep2_7
import SRG88K.Data.A2E7.ClassesRep2_7
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_7

/-!
# The orbit matrices of the listed solutions `solsRep2_7`, piece 9: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_7

open SRG88K SRG88O5O11.Census

theorem pc_9 : (Rep2_7.data.piece 9 == clsRep2_7pc_9) = true := by decide +kernel
theorem tab_9 : gramTableOK clsRep2_7pc_9 clsRep2_7pc_9 clsRep2_7T_9 0 = true := by decide +kernel
theorem fix_9 : fixedTableOK clsRep2_7pc_9 Rep2_7.data.aL clsRep2_7A_9 = true := by decide +kernel
theorem sol_9 : solsRep2_7_9.all solOK = true := by decide +kernel
theorem cls_9_0 : zipAllOK (classOK clsRep2_7T_9 clsRep2_7A_9 omP5)
    ((solsRep2_7_9.drop (0 * 300)).take 300) ((clsRep2_7_9.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_9_1 : zipAllOK (classOK clsRep2_7T_9 clsRep2_7A_9 omP5)
    ((solsRep2_7_9.drop (1 * 300)).take 300) ((clsRep2_7_9.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_9 : ∀ s ∈ solsRep2_7_9, HasClass (Rep2_7.data.piece 9) Rep2_7.data.aL omP5 s :=
  class_of_piece' _ _ pc_9 Rep2_7.data.aL rfl _ _ tab_9 fix_9 omP5 omP5_small _ sol_9
    (exists_of_bins _ _ clsRep2_7_9 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_9_0
      · exact cls_9_1
      ))

end SRG88O5O11.Census.ClassRep2_7
