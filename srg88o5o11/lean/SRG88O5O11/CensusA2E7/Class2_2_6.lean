import SRG88K.Data.A2E7.SolsRep2_2
import SRG88K.Data.A2E7.ClassesRep2_2
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_2

/-!
# The orbit matrices of the listed solutions `solsRep2_2`, piece 6: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_2

open SRG88K SRG88O5O11.Census

theorem pc_6 : (Rep2_2.data.piece 6 == clsRep2_2pc_6) = true := by decide +kernel
theorem tab_6 : gramTableOK clsRep2_2pc_6 clsRep2_2pc_6 clsRep2_2T_6 0 = true := by decide +kernel
theorem fix_6 : fixedTableOK clsRep2_2pc_6 Rep2_2.data.aL clsRep2_2A_6 = true := by decide +kernel
theorem sol_6 : solsRep2_2_6.all solOK = true := by decide +kernel
theorem cls_6_0 : zipAllOK (classOK clsRep2_2T_6 clsRep2_2A_6 omP5)
    ((solsRep2_2_6.drop (0 * 300)).take 300) ((clsRep2_2_6.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_6_1 : zipAllOK (classOK clsRep2_2T_6 clsRep2_2A_6 omP5)
    ((solsRep2_2_6.drop (1 * 300)).take 300) ((clsRep2_2_6.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_6_2 : zipAllOK (classOK clsRep2_2T_6 clsRep2_2A_6 omP5)
    ((solsRep2_2_6.drop (2 * 300)).take 300) ((clsRep2_2_6.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_6 : ∀ s ∈ solsRep2_2_6, HasClass (Rep2_2.data.piece 6) Rep2_2.data.aL omP5 s :=
  class_of_piece' _ _ pc_6 Rep2_2.data.aL rfl _ _ tab_6 fix_6 omP5 omP5_small _ sol_6
    (exists_of_bins _ _ clsRep2_2_6 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_6_0
      · exact cls_6_1
      · exact cls_6_2
      ))

end SRG88O5O11.Census.ClassRep2_2
