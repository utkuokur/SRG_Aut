import SRG88K.Data.A2E7.SolsRep2_4
import SRG88K.Data.A2E7.ClassesRep2_4
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_4

/-!
# The orbit matrices of the listed solutions `solsRep2_4`, piece 4: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_4

open SRG88K SRG88O5O11.Census

theorem pc_4 : (Rep2_4.data.piece 4 == clsRep2_4pc_4) = true := by decide +kernel
theorem tab_4 : gramTableOK clsRep2_4pc_4 clsRep2_4pc_4 clsRep2_4T_4 0 = true := by decide +kernel
theorem fix_4 : fixedTableOK clsRep2_4pc_4 Rep2_4.data.aL clsRep2_4A_4 = true := by decide +kernel
theorem sol_4 : solsRep2_4_4.all solOK = true := by decide +kernel
theorem cls_4_0 : zipAllOK (classOK clsRep2_4T_4 clsRep2_4A_4 omP5)
    ((solsRep2_4_4.drop (0 * 300)).take 300) ((clsRep2_4_4.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_4_1 : zipAllOK (classOK clsRep2_4T_4 clsRep2_4A_4 omP5)
    ((solsRep2_4_4.drop (1 * 300)).take 300) ((clsRep2_4_4.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_4_2 : zipAllOK (classOK clsRep2_4T_4 clsRep2_4A_4 omP5)
    ((solsRep2_4_4.drop (2 * 300)).take 300) ((clsRep2_4_4.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_4 : ∀ s ∈ solsRep2_4_4, HasClass (Rep2_4.data.piece 4) Rep2_4.data.aL omP5 s :=
  class_of_piece' _ _ pc_4 Rep2_4.data.aL rfl _ _ tab_4 fix_4 omP5 omP5_small _ sol_4
    (exists_of_bins _ _ clsRep2_4_4 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_4_0
      · exact cls_4_1
      · exact cls_4_2
      ))

end SRG88O5O11.Census.ClassRep2_4
