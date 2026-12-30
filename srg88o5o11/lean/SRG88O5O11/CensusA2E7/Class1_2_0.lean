import SRG88K.Data.A2E7.SolsRep1_2
import SRG88K.Data.A2E7.ClassesRep1_2
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_2

/-!
# The orbit matrices of the listed solutions `solsRep1_2`, piece 0: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_2

open SRG88K SRG88O5O11.Census

theorem pc_0 : (Rep1_2.data.piece 0 == clsRep1_2pc_0) = true := by decide +kernel
theorem tab_0 : gramTableOK clsRep1_2pc_0 clsRep1_2pc_0 clsRep1_2T_0 0 = true := by decide +kernel
theorem fix_0 : fixedTableOK clsRep1_2pc_0 Rep1_2.data.aL clsRep1_2A_0 = true := by decide +kernel
theorem sol_0 : solsRep1_2_0.all solOK = true := by decide +kernel
theorem cls_0_0 : zipAllOK (classOK clsRep1_2T_0 clsRep1_2A_0 omP5)
    ((solsRep1_2_0.drop (0 * 300)).take 300) ((clsRep1_2_0.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_0_1 : zipAllOK (classOK clsRep1_2T_0 clsRep1_2A_0 omP5)
    ((solsRep1_2_0.drop (1 * 300)).take 300) ((clsRep1_2_0.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_0 : ∀ s ∈ solsRep1_2_0, HasClass (Rep1_2.data.piece 0) Rep1_2.data.aL omP5 s :=
  class_of_piece' _ _ pc_0 Rep1_2.data.aL rfl _ _ tab_0 fix_0 omP5 omP5_small _ sol_0
    (exists_of_bins _ _ clsRep1_2_0 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_0_0
      · exact cls_0_1
      ))

end SRG88O5O11.Census.ClassRep1_2
