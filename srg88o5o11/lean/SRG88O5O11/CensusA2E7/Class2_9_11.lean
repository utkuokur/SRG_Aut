import SRG88K.Data.A2E7.SolsRep2_9
import SRG88K.Data.A2E7.ClassesRep2_9
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_9

/-!
# The orbit matrices of the listed solutions `solsRep2_9`, piece 11: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_9

open SRG88K SRG88O5O11.Census

theorem pc_11 : (Rep2_9.data.piece 11 == clsRep2_9pc_11) = true := by decide +kernel
theorem tab_11 : gramTableOK clsRep2_9pc_11 clsRep2_9pc_11 clsRep2_9T_11 0 = true := by decide +kernel
theorem fix_11 : fixedTableOK clsRep2_9pc_11 Rep2_9.data.aL clsRep2_9A_11 = true := by decide +kernel
theorem sol_11 : solsRep2_9_11.all solOK = true := by decide +kernel
theorem cls_11_0 : zipAllOK (classOK clsRep2_9T_11 clsRep2_9A_11 omP5)
    ((solsRep2_9_11.drop (0 * 300)).take 300) ((clsRep2_9_11.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_11_1 : zipAllOK (classOK clsRep2_9T_11 clsRep2_9A_11 omP5)
    ((solsRep2_9_11.drop (1 * 300)).take 300) ((clsRep2_9_11.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem cls_11_2 : zipAllOK (classOK clsRep2_9T_11 clsRep2_9A_11 omP5)
    ((solsRep2_9_11.drop (2 * 300)).take 300) ((clsRep2_9_11.drop (2 * 300)).take 300) = true := by
  decide +kernel
theorem piece_11 : ∀ s ∈ solsRep2_9_11, HasClass (Rep2_9.data.piece 11) Rep2_9.data.aL omP5 s :=
  class_of_piece' _ _ pc_11 Rep2_9.data.aL rfl _ _ tab_11 fix_11 omP5 omP5_small _ sol_11
    (exists_of_bins _ _ clsRep2_9_11 300 3 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_11_0
      · exact cls_11_1
      · exact cls_11_2
      ))

end SRG88O5O11.Census.ClassRep2_9
