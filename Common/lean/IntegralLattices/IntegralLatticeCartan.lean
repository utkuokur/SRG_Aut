import IntegralLattices.IntegralLatticeRootSystem
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Simple roots and the Cartan matrix of a positive integral lattice

The roots of a positive integral lattice have a base (`root_base_exists`).  The Cartan matrix of a
base is the Gram matrix of the simple roots (`cartan_eq_pairing`, `cartan_as_gram`): symmetric, with
diagonal `2` and other entries `0` or `−1`, and positive definite (`cartan_posDef`).  The number of
simple roots is the dimension of the span of the roots (`root_base_card_eq_rank`), so at most the
dimension of the space (`root_base_card_le_dim`).
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open scoped Matrix

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)

theorem root_base_exists : Nonempty (rootPairing B L hsym hpos hint).Base :=
  (rootPairing B L hsym hpos hint).nonempty_base

variable (b : (rootPairing B L hsym hpos hint).Base)

theorem cartan_eq_pairing (i j : b.support) :
    (b.cartanMatrix i j : ℚ) = B i.val.val j.val.val :=
  b.algebraMap_cartanMatrixIn_apply ℤ i j

theorem cartan_symm : b.cartanMatrix.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  apply Int.cast_injective (α := ℚ)
  rw [cartan_eq_pairing, cartan_eq_pairing]
  exact hsym.eq _ _

theorem cartan_diagonal (i : b.support) : b.cartanMatrix i i = 2 :=
  b.cartanMatrix_apply_same i

theorem cartan_off_diagonal (i j : b.support) (hij : i ≠ j) :
    b.cartanMatrix i j = -1 ∨ b.cartanMatrix i j = 0 := by
  have hlow := (root_pairing_bounds B L hsym hpos i.val j.val).1
  rw [← cartan_eq_pairing B L hsym hpos hint b i j] at hlow
  have hlow' : (-2 : ℤ) ≤ b.cartanMatrix i j := by exact_mod_cast hlow
  have hhigh := b.cartanMatrix_le_zero_of_ne i j hij
  have hne : b.cartanMatrix i j ≠ -2 := by
    intro h
    have hp : B i.val.val j.val.val = -2 := by
      rw [← cartan_eq_pairing B L hsym hpos hint b i j, h]
      norm_num
    have he := (root_pairing_neg_two_iff B L hsym hpos i.val j.val).mp hp
    exact b.root_ne_neg_of_ne i.property j.property
      (fun h => hij (Subtype.ext h)) (Subtype.ext he)
  omega

theorem cartan_as_gram [DecidableEq b.support] : b.cartanMatrix.map (Int.cast : ℤ → ℚ) =
    (spanForm B L).toMatrix b.toWeightBasis := by
  classical
  ext i j
  change (b.cartanMatrix i j : ℚ) = _
  rw [LinearMap.BilinForm.toMatrix_apply, RootPairing.Base.toWeightBasis_apply,
    RootPairing.Base.toWeightBasis_apply]
  exact cartan_eq_pairing B L hsym hpos hint b i j

theorem cartan_posDef : (b.cartanMatrix.map (Int.cast : ℤ → ℚ)).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change (b.cartanMatrix.map (Int.cast : ℤ → ℚ)).conjTranspose = _
    simpa using! (cartan_symm B L hsym hpos hint b).map (Int.cast : ℤ → ℚ)
  · intro x hx
    simp only [star_trivial]
    rw [cartan_as_gram B L hsym hpos hint b,
      LinearMap.BilinForm.dotProduct_toMatrix_mulVec b.toWeightBasis]
    apply (spanForm_posDef B L hpos)
    intro hz
    apply hx
    have he := congrArg b.toWeightBasis.equivFun hz
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using he

theorem root_base_card_eq_rank : b.support.card = Module.finrank ℚ (RootSpace B L) := by
  simpa using (Module.finrank_eq_card_basis b.toWeightBasis).symm

theorem root_base_card_le_dim [FiniteDimensional ℚ E] :
    b.support.card ≤ Module.finrank ℚ E := by
  rw [root_base_card_eq_rank]
  exact Submodule.finrank_le _

end IntegralLattices.IntegralLatticeRoots
