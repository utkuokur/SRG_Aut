import SRG88K.Data.A2E7.SolsRep2_1
import SRG88K.Data.A2E7.ClassesRep2_1
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_1

/-!
# The orbit matrices of the listed solutions `solsRep2_1`, piece 2: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_1

open SRG88K SRG88O5O11.Census

theorem pc_2 : (Rep2_1.data.piece 2 == clsRep2_1pc_2) = true := by decide +kernel
theorem tab_2 : gramTableOK clsRep2_1pc_2 clsRep2_1pc_2 clsRep2_1T_2 0 = true := by decide +kernel
theorem fix_2 : fixedTableOK clsRep2_1pc_2 Rep2_1.data.aL clsRep2_1A_2 = true := by decide +kernel
theorem sol_2 : solsRep2_1_2.all solOK = true := by decide +kernel
theorem cls_2_0 : zipAllOK (classOK clsRep2_1T_2 clsRep2_1A_2 omP5)
    ((solsRep2_1_2.drop (0 * 300)).take 300) ((clsRep2_1_2.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_2_1 : zipAllOK (classOK clsRep2_1T_2 clsRep2_1A_2 omP5)
    ((solsRep2_1_2.drop (1 * 300)).take 300) ((clsRep2_1_2.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_2 : ∀ s ∈ solsRep2_1_2, HasClass (Rep2_1.data.piece 2) Rep2_1.data.aL omP5 s :=
  class_of_piece' _ _ pc_2 Rep2_1.data.aL rfl _ _ tab_2 fix_2 omP5 omP5_small _ sol_2
    (exists_of_bins _ _ clsRep2_1_2 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_2_0
      · exact cls_2_1
      ))

end SRG88O5O11.Census.ClassRep2_1
