import SRG88K.Data.A2E7.SolsRep2_2
import SRG88K.Data.A2E7.ClassesRep2_2
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_2

/-!
# The orbit matrices of the listed solutions `solsRep2_2`, piece 8: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_2

open SRG88K SRG88O5O11.Census

theorem pc_8 : (Rep2_2.data.piece 8 == clsRep2_2pc_8) = true := by decide +kernel
theorem tab_8 : gramTableOK clsRep2_2pc_8 clsRep2_2pc_8 clsRep2_2T_8 0 = true := by decide +kernel
theorem fix_8 : fixedTableOK clsRep2_2pc_8 Rep2_2.data.aL clsRep2_2A_8 = true := by decide +kernel
theorem sol_8 : solsRep2_2_8.all solOK = true := by decide +kernel
theorem cls_8_0 : zipAllOK (classOK clsRep2_2T_8 clsRep2_2A_8 omP5)
    ((solsRep2_2_8.drop (0 * 300)).take 300) ((clsRep2_2_8.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_8_1 : zipAllOK (classOK clsRep2_2T_8 clsRep2_2A_8 omP5)
    ((solsRep2_2_8.drop (1 * 300)).take 300) ((clsRep2_2_8.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_8_2 : zipAllOK (classOK clsRep2_2T_8 clsRep2_2A_8 omP5)
    ((solsRep2_2_8.drop (2 * 300)).take 300) ((clsRep2_2_8.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_8 : ∀ s ∈ solsRep2_2_8, HasClass (Rep2_2.data.piece 8) Rep2_2.data.aL omP5 s :=
  class_of_piece' _ _ pc_8 Rep2_2.data.aL rfl _ _ tab_8 fix_8 omP5 omP5_small _ sol_8
    (exists_of_bins _ _ clsRep2_2_8 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_8_0
      · exact cls_8_1
      · exact cls_8_2
      ))

end SRG88O5O11.Census.ClassRep2_2
