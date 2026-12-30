import SRG88K.Data.A2E7.SolsRep2_7
import SRG88K.Data.A2E7.ClassesRep2_7
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_7

/-!
# The orbit matrices of the listed solutions `solsRep2_7`, piece 0: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_7

open SRG88K SRG88O5O11.Census

theorem pc_0 : (Rep2_7.data.piece 0 == clsRep2_7pc_0) = true := by decide +kernel
theorem tab_0 : gramTableOK clsRep2_7pc_0 clsRep2_7pc_0 clsRep2_7T_0 0 = true := by decide +kernel
theorem fix_0 : fixedTableOK clsRep2_7pc_0 Rep2_7.data.aL clsRep2_7A_0 = true := by decide +kernel
theorem sol_0 : solsRep2_7_0.all solOK = true := by decide +kernel
theorem cls_0_0 : zipAllOK (classOK clsRep2_7T_0 clsRep2_7A_0 omP5)
    ((solsRep2_7_0.drop (0 * 300)).take 300) ((clsRep2_7_0.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_0_1 : zipAllOK (classOK clsRep2_7T_0 clsRep2_7A_0 omP5)
    ((solsRep2_7_0.drop (1 * 300)).take 300) ((clsRep2_7_0.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_0 : ∀ s ∈ solsRep2_7_0, HasClass (Rep2_7.data.piece 0) Rep2_7.data.aL omP5 s :=
  class_of_piece' _ _ pc_0 Rep2_7.data.aL rfl _ _ tab_0 fix_0 omP5 omP5_small _ sol_0
    (exists_of_bins _ _ clsRep2_7_0 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_0_0
      · exact cls_0_1
      ))

end SRG88O5O11.Census.ClassRep2_7
