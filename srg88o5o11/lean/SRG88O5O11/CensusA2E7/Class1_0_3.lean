import SRG88K.Data.A2E7.SolsRep1_0
import SRG88K.Data.A2E7.ClassesRep1_0
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_0

/-!
# The orbit matrices of the listed solutions `solsRep1_0`, piece 3: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_0

open SRG88K SRG88O5O11.Census

theorem pc_3 : (Rep1_0.data.piece 3 == clsRep1_0pc_3) = true := by decide +kernel
theorem tab_3 : gramTableOK clsRep1_0pc_3 clsRep1_0pc_3 clsRep1_0T_3 0 = true := by decide +kernel
theorem fix_3 : fixedTableOK clsRep1_0pc_3 Rep1_0.data.aL clsRep1_0A_3 = true := by decide +kernel
theorem sol_3 : solsRep1_0_3.all solOK = true := by decide +kernel
theorem cls_3_0 : zipAllOK (classOK clsRep1_0T_3 clsRep1_0A_3 omP5)
    ((solsRep1_0_3.drop (0 * 300)).take 300) ((clsRep1_0_3.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_3_1 : zipAllOK (classOK clsRep1_0T_3 clsRep1_0A_3 omP5)
    ((solsRep1_0_3.drop (1 * 300)).take 300) ((clsRep1_0_3.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_3_2 : zipAllOK (classOK clsRep1_0T_3 clsRep1_0A_3 omP5)
    ((solsRep1_0_3.drop (2 * 300)).take 300) ((clsRep1_0_3.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_3 : ∀ s ∈ solsRep1_0_3, HasClass (Rep1_0.data.piece 3) Rep1_0.data.aL omP5 s :=
  class_of_piece' _ _ pc_3 Rep1_0.data.aL rfl _ _ tab_3 fix_3 omP5 omP5_small _ sol_3
    (exists_of_bins _ _ clsRep1_0_3 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_3_0
      · exact cls_3_1
      · exact cls_3_2
      ))

end SRG88O5O11.Census.ClassRep1_0
