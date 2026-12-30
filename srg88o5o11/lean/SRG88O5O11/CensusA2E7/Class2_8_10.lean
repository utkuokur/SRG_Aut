import SRG88K.Data.A2E7.SolsRep2_8
import SRG88K.Data.A2E7.ClassesRep2_8
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_8

/-!
# The orbit matrices of the listed solutions `solsRep2_8`, piece 10: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_8

open SRG88K SRG88O5O11.Census

theorem pc_10 : (Rep2_8.data.piece 10 == clsRep2_8pc_10) = true := by decide +kernel
theorem tab_10 : gramTableOK clsRep2_8pc_10 clsRep2_8pc_10 clsRep2_8T_10 0 = true := by decide +kernel
theorem fix_10 : fixedTableOK clsRep2_8pc_10 Rep2_8.data.aL clsRep2_8A_10 = true := by decide +kernel
theorem sol_10 : solsRep2_8_10.all solOK = true := by decide +kernel
theorem cls_10_0 : zipAllOK (classOK clsRep2_8T_10 clsRep2_8A_10 omP5)
    ((solsRep2_8_10.drop (0 * 300)).take 300) ((clsRep2_8_10.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_10_1 : zipAllOK (classOK clsRep2_8T_10 clsRep2_8A_10 omP5)
    ((solsRep2_8_10.drop (1 * 300)).take 300) ((clsRep2_8_10.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_10_2 : zipAllOK (classOK clsRep2_8T_10 clsRep2_8A_10 omP5)
    ((solsRep2_8_10.drop (2 * 300)).take 300) ((clsRep2_8_10.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_10 : ∀ s ∈ solsRep2_8_10, HasClass (Rep2_8.data.piece 10) Rep2_8.data.aL omP5 s :=
  class_of_piece' _ _ pc_10 Rep2_8.data.aL rfl _ _ tab_10 fix_10 omP5 omP5_small _ sol_10
    (exists_of_bins _ _ clsRep2_8_10 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_10_0
      · exact cls_10_1
      · exact cls_10_2
      ))

end SRG88O5O11.Census.ClassRep2_8
