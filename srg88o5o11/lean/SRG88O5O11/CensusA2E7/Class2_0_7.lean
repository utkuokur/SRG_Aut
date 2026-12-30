import SRG88K.Data.A2E7.SolsRep2_0
import SRG88K.Data.A2E7.ClassesRep2_0
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_0

/-!
# The orbit matrices of the listed solutions `solsRep2_0`, piece 7: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_0

open SRG88K SRG88O5O11.Census

theorem pc_7 : (Rep2_0.data.piece 7 == clsRep2_0pc_7) = true := by decide +kernel
theorem tab_7 : gramTableOK clsRep2_0pc_7 clsRep2_0pc_7 clsRep2_0T_7 0 = true := by decide +kernel
theorem fix_7 : fixedTableOK clsRep2_0pc_7 Rep2_0.data.aL clsRep2_0A_7 = true := by decide +kernel
theorem sol_7 : solsRep2_0_7.all solOK = true := by decide +kernel
theorem cls_7_0 : zipAllOK (classOK clsRep2_0T_7 clsRep2_0A_7 omP5)
    ((solsRep2_0_7.drop (0 * 300)).take 300) ((clsRep2_0_7.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_7_1 : zipAllOK (classOK clsRep2_0T_7 clsRep2_0A_7 omP5)
    ((solsRep2_0_7.drop (1 * 300)).take 300) ((clsRep2_0_7.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_7_2 : zipAllOK (classOK clsRep2_0T_7 clsRep2_0A_7 omP5)
    ((solsRep2_0_7.drop (2 * 300)).take 300) ((clsRep2_0_7.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_7 : ∀ s ∈ solsRep2_0_7, HasClass (Rep2_0.data.piece 7) Rep2_0.data.aL omP5 s :=
  class_of_piece' _ _ pc_7 Rep2_0.data.aL rfl _ _ tab_7 fix_7 omP5 omP5_small _ sol_7
    (exists_of_bins _ _ clsRep2_0_7 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_7_0
      · exact cls_7_1
      · exact cls_7_2
      ))

end SRG88O5O11.Census.ClassRep2_0
