import SRG88K.Data.ClassesE8
import SRG88O5O11.OrbitMatrices
import SRG88O5O11.CensusClass
import SRG88O5O11.CensusE8

/-!
# The orbit matrices of the listed solutions `solsE8`: kernel checks (generated)

Written by `tools/srg88/census_parent/classes_data.py proof`.
-/

namespace SRG88O5O11.Census.ClassE8

open SRG88K SRG88O5O11.Census

theorem pc_0 : (pieceIII 0 == clsE8pc_0) = true := by decide +kernel
theorem tab_0 : gramTableOK clsE8pc_0 clsE8pc_0 clsE8T_0 0 = true := by decide +kernel
theorem fix_0 : fixedTableOK clsE8pc_0 clsE8as clsE8A_0 = true := by decide +kernel
theorem sol_0 : solsE8_0.all solOK = true := by decide +kernel
theorem cls_0 : zipAllOK (classOK clsE8T_0 clsE8A_0 omP5) solsE8_0 clsE8_0 = true := by
  decide +kernel
theorem piece_0 : ∀ s ∈ solsE8_0, HasClass (pieceIII 0) clsE8as omP5 s :=
  class_of_piece _ _ pc_0 clsE8as rfl _ _ tab_0 fix_0 omP5 omP5_small _ sol_0 _ cls_0

theorem pc_1 : (pieceIII 1 == clsE8pc_1) = true := by decide +kernel
theorem tab_1 : gramTableOK clsE8pc_1 clsE8pc_1 clsE8T_1 0 = true := by decide +kernel
theorem fix_1 : fixedTableOK clsE8pc_1 clsE8as clsE8A_1 = true := by decide +kernel
theorem sol_1 : solsE8_1.all solOK = true := by decide +kernel
theorem cls_1 : zipAllOK (classOK clsE8T_1 clsE8A_1 omP5) solsE8_1 clsE8_1 = true := by
  decide +kernel
theorem piece_1 : ∀ s ∈ solsE8_1, HasClass (pieceIII 1) clsE8as omP5 s :=
  class_of_piece _ _ pc_1 clsE8as rfl _ _ tab_1 fix_1 omP5 omP5_small _ sol_1 _ cls_1

theorem pc_2 : (pieceIII 2 == clsE8pc_2) = true := by decide +kernel
theorem tab_2 : gramTableOK clsE8pc_2 clsE8pc_2 clsE8T_2 0 = true := by decide +kernel
theorem fix_2 : fixedTableOK clsE8pc_2 clsE8as clsE8A_2 = true := by decide +kernel
theorem sol_2 : solsE8_2.all solOK = true := by decide +kernel
theorem cls_2 : zipAllOK (classOK clsE8T_2 clsE8A_2 omP5) solsE8_2 clsE8_2 = true := by
  decide +kernel
theorem piece_2 : ∀ s ∈ solsE8_2, HasClass (pieceIII 2) clsE8as omP5 s :=
  class_of_piece _ _ pc_2 clsE8as rfl _ _ tab_2 fix_2 omP5 omP5_small _ sol_2 _ cls_2

theorem pc_3 : (pieceIII 3 == clsE8pc_3) = true := by decide +kernel
theorem tab_3 : gramTableOK clsE8pc_3 clsE8pc_3 clsE8T_3 0 = true := by decide +kernel
theorem fix_3 : fixedTableOK clsE8pc_3 clsE8as clsE8A_3 = true := by decide +kernel
theorem sol_3 : solsE8_3.all solOK = true := by decide +kernel
theorem cls_3 : zipAllOK (classOK clsE8T_3 clsE8A_3 omP5) solsE8_3 clsE8_3 = true := by
  decide +kernel
theorem piece_3 : ∀ s ∈ solsE8_3, HasClass (pieceIII 3) clsE8as omP5 s :=
  class_of_piece _ _ pc_3 clsE8as rfl _ _ tab_3 fix_3 omP5 omP5_small _ sol_3 _ cls_3

theorem pc_4 : (pieceIII 4 == clsE8pc_4) = true := by decide +kernel
theorem tab_4 : gramTableOK clsE8pc_4 clsE8pc_4 clsE8T_4 0 = true := by decide +kernel
theorem fix_4 : fixedTableOK clsE8pc_4 clsE8as clsE8A_4 = true := by decide +kernel
theorem sol_4 : solsE8_4.all solOK = true := by decide +kernel
theorem cls_4 : zipAllOK (classOK clsE8T_4 clsE8A_4 omP5) solsE8_4 clsE8_4 = true := by
  decide +kernel
theorem piece_4 : ∀ s ∈ solsE8_4, HasClass (pieceIII 4) clsE8as omP5 s :=
  class_of_piece _ _ pc_4 clsE8as rfl _ _ tab_4 fix_4 omP5 omP5_small _ sol_4 _ cls_4

theorem pc_5 : (pieceIII 5 == clsE8pc_5) = true := by decide +kernel
theorem tab_5 : gramTableOK clsE8pc_5 clsE8pc_5 clsE8T_5 0 = true := by decide +kernel
theorem fix_5 : fixedTableOK clsE8pc_5 clsE8as clsE8A_5 = true := by decide +kernel
theorem sol_5 : solsE8_5.all solOK = true := by decide +kernel
theorem cls_5 : zipAllOK (classOK clsE8T_5 clsE8A_5 omP5) solsE8_5 clsE8_5 = true := by
  decide +kernel
theorem piece_5 : ∀ s ∈ solsE8_5, HasClass (pieceIII 5) clsE8as omP5 s :=
  class_of_piece _ _ pc_5 clsE8as rfl _ _ tab_5 fix_5 omP5 omP5_small _ sol_5 _ cls_5

theorem pc_6 : (pieceIII 6 == clsE8pc_6) = true := by decide +kernel
theorem tab_6 : gramTableOK clsE8pc_6 clsE8pc_6 clsE8T_6 0 = true := by decide +kernel
theorem fix_6 : fixedTableOK clsE8pc_6 clsE8as clsE8A_6 = true := by decide +kernel
theorem sol_6 : solsE8_6.all solOK = true := by decide +kernel
theorem cls_6 : zipAllOK (classOK clsE8T_6 clsE8A_6 omP5) solsE8_6 clsE8_6 = true := by
  decide +kernel
theorem piece_6 : ∀ s ∈ solsE8_6, HasClass (pieceIII 6) clsE8as omP5 s :=
  class_of_piece _ _ pc_6 clsE8as rfl _ _ tab_6 fix_6 omP5 omP5_small _ sol_6 _ cls_6

theorem pc_7 : (pieceIII 7 == clsE8pc_7) = true := by decide +kernel
theorem tab_7 : gramTableOK clsE8pc_7 clsE8pc_7 clsE8T_7 0 = true := by decide +kernel
theorem fix_7 : fixedTableOK clsE8pc_7 clsE8as clsE8A_7 = true := by decide +kernel
theorem sol_7 : solsE8_7.all solOK = true := by decide +kernel
theorem cls_7 : zipAllOK (classOK clsE8T_7 clsE8A_7 omP5) solsE8_7 clsE8_7 = true := by
  decide +kernel
theorem piece_7 : ∀ s ∈ solsE8_7, HasClass (pieceIII 7) clsE8as omP5 s :=
  class_of_piece _ _ pc_7 clsE8as rfl _ _ tab_7 fix_7 omP5 omP5_small _ sol_7 _ cls_7

theorem pc_8 : (pieceIII 8 == clsE8pc_8) = true := by decide +kernel
theorem tab_8 : gramTableOK clsE8pc_8 clsE8pc_8 clsE8T_8 0 = true := by decide +kernel
theorem fix_8 : fixedTableOK clsE8pc_8 clsE8as clsE8A_8 = true := by decide +kernel
theorem sol_8 : solsE8_8.all solOK = true := by decide +kernel
theorem cls_8 : zipAllOK (classOK clsE8T_8 clsE8A_8 omP5) solsE8_8 clsE8_8 = true := by
  decide +kernel
theorem piece_8 : ∀ s ∈ solsE8_8, HasClass (pieceIII 8) clsE8as omP5 s :=
  class_of_piece _ _ pc_8 clsE8as rfl _ _ tab_8 fix_8 omP5 omP5_small _ sol_8 _ cls_8

theorem pc_9 : (pieceIII 9 == clsE8pc_9) = true := by decide +kernel
theorem tab_9 : gramTableOK clsE8pc_9 clsE8pc_9 clsE8T_9 0 = true := by decide +kernel
theorem fix_9 : fixedTableOK clsE8pc_9 clsE8as clsE8A_9 = true := by decide +kernel
theorem sol_9 : solsE8_9.all solOK = true := by decide +kernel
theorem cls_9 : zipAllOK (classOK clsE8T_9 clsE8A_9 omP5) solsE8_9 clsE8_9 = true := by
  decide +kernel
theorem piece_9 : ∀ s ∈ solsE8_9, HasClass (pieceIII 9) clsE8as omP5 s :=
  class_of_piece _ _ pc_9 clsE8as rfl _ _ tab_9 fix_9 omP5 omP5_small _ sol_9 _ cls_9

theorem pc_10 : (pieceIII 10 == clsE8pc_10) = true := by decide +kernel
theorem tab_10 : gramTableOK clsE8pc_10 clsE8pc_10 clsE8T_10 0 = true := by decide +kernel
theorem fix_10 : fixedTableOK clsE8pc_10 clsE8as clsE8A_10 = true := by decide +kernel
theorem sol_10 : solsE8_10.all solOK = true := by decide +kernel
theorem cls_10 : zipAllOK (classOK clsE8T_10 clsE8A_10 omP5) solsE8_10 clsE8_10 = true := by
  decide +kernel
theorem piece_10 : ∀ s ∈ solsE8_10, HasClass (pieceIII 10) clsE8as omP5 s :=
  class_of_piece _ _ pc_10 clsE8as rfl _ _ tab_10 fix_10 omP5 omP5_small _ sol_10 _ cls_10

theorem pc_11 : (pieceIII 11 == clsE8pc_11) = true := by decide +kernel
theorem tab_11 : gramTableOK clsE8pc_11 clsE8pc_11 clsE8T_11 0 = true := by decide +kernel
theorem fix_11 : fixedTableOK clsE8pc_11 clsE8as clsE8A_11 = true := by decide +kernel
theorem sol_11 : solsE8_11.all solOK = true := by decide +kernel
theorem cls_11 : zipAllOK (classOK clsE8T_11 clsE8A_11 omP5) solsE8_11 clsE8_11 = true := by
  decide +kernel
theorem piece_11 : ∀ s ∈ solsE8_11, HasClass (pieceIII 11) clsE8as omP5 s :=
  class_of_piece _ _ pc_11 clsE8as rfl _ _ tab_11 fix_11 omP5 omP5_small _ sol_11 _ cls_11

end SRG88O5O11.Census.ClassE8
