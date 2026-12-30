import SRG88K.Data.A2E7.SolsRep1_0
import SRG88K.Data.A2E7.ClassesRep1_0
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece1_0

/-!
# The orbit matrices of the listed solutions `solsRep1_0`, piece 5: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep1_0

open SRG88K SRG88O5O11.Census

theorem pc_5 : (Rep1_0.data.piece 5 == clsRep1_0pc_5) = true := by decide +kernel
theorem tab_5 : gramTableOK clsRep1_0pc_5 clsRep1_0pc_5 clsRep1_0T_5 0 = true := by decide +kernel
theorem fix_5 : fixedTableOK clsRep1_0pc_5 Rep1_0.data.aL clsRep1_0A_5 = true := by decide +kernel
theorem sol_5 : solsRep1_0_5.all solOK = true := by decide +kernel
theorem cls_5_0 : zipAllOK (classOK clsRep1_0T_5 clsRep1_0A_5 omP5)
    ((solsRep1_0_5.drop (0 * 300)).take 300) ((clsRep1_0_5.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_5_1 : zipAllOK (classOK clsRep1_0T_5 clsRep1_0A_5 omP5)
    ((solsRep1_0_5.drop (1 * 300)).take 300) ((clsRep1_0_5.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_5 : ∀ s ∈ solsRep1_0_5, HasClass (Rep1_0.data.piece 5) Rep1_0.data.aL omP5 s :=
  class_of_piece' _ _ pc_5 Rep1_0.data.aL rfl _ _ tab_5 fix_5 omP5 omP5_small _ sol_5
    (exists_of_bins _ _ clsRep1_0_5 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_5_0
      · exact cls_5_1
      ))

end SRG88O5O11.Census.ClassRep1_0
