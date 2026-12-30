import SRG88K.Data.A2E7.SolsRep2_4
import SRG88K.Data.A2E7.ClassesRep2_4
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusA2E7.Piece2_4

/-!
# The orbit matrices of the listed solutions `solsRep2_4`, piece 11: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassRep2_4

open SRG88K SRG88O5O11.Census

theorem pc_11 : (Rep2_4.data.piece 11 == clsRep2_4pc_11) = true := by decide +kernel
theorem tab_11 : gramTableOK clsRep2_4pc_11 clsRep2_4pc_11 clsRep2_4T_11 0 = true := by decide +kernel
theorem fix_11 : fixedTableOK clsRep2_4pc_11 Rep2_4.data.aL clsRep2_4A_11 = true := by decide +kernel
theorem sol_11 : solsRep2_4_11.all solOK = true := by decide +kernel
theorem cls_11_0 : zipAllOK (classOK clsRep2_4T_11 clsRep2_4A_11 omP5)
    ((solsRep2_4_11.drop (0 * 300)).take 300) ((clsRep2_4_11.drop (0 * 300)).take 300) = true := by
  decide +kernel
theorem cls_11_1 : zipAllOK (classOK clsRep2_4T_11 clsRep2_4A_11 omP5)
    ((solsRep2_4_11.drop (1 * 300)).take 300) ((clsRep2_4_11.drop (1 * 300)).take 300) = true := by
  decide +kernel
theorem piece_11 : ∀ s ∈ solsRep2_4_11, HasClass (Rep2_4.data.piece 11) Rep2_4.data.aL omP5 s :=
  class_of_piece' _ _ pc_11 Rep2_4.data.aL rfl _ _ tab_11 fix_11 omP5 omP5_small _ sol_11
    (exists_of_bins _ _ clsRep2_4_11 300 2 (by norm_num) (by decide +kernel) (by
      intro j hj
      interval_cases j
      · exact cls_11_0
      · exact cls_11_1
      ))

end SRG88O5O11.Census.ClassRep2_4
