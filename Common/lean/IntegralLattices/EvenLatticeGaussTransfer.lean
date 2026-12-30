import IntegralLattices.DiscriminantNondegenerate
import IntegralLattices.EvenLatticeGaussQuotient

/-!
# The normalized Gauss sum does not change under an even overlattice

`normalizedGauss Q` is the Gauss sum of a finite quadratic module divided by the square root of its
order, and `normalizedDiscriminant B L` is this number for the discriminant form of an even lattice
`L`.

* `normalizedGauss_isometry`: isometric quadratic modules have the same normalized Gauss sum.
* `lattice_normalized_gauss`: for even lattices `L ≤ N` with nondegenerate discriminant pairing of
  `L`, the discriminant forms of `L` and `N` have the same normalized Gauss sum (the form of `N` is
  the reduction of the form of `L` by the isotropic subgroup `N / L`).
* `normalized_discriminant_extension`: the same for a finitely generated `L` which spans the space,
  when `B` is nondegenerate.
-/

namespace IntegralLattices.EvenLatticeGaussTransfer

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic DiscriminantNondegenerate
  EvenExtension GaussCharacter QuadraticGaussOrthogonality QuadraticGaussReduction
  EvenLatticeGaussSubgroup EvenLatticeGaussQuotient

theorem normalizedGauss_isometry {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    [Fintype A] [Fintype C] (q : QuadraticMap ℤ A ModZ) (r : QuadraticMap ℤ C ModZ)
    (e : q.IsometryEquiv r) : normalizedGauss q = normalizedGauss r := by
  unfold normalizedGauss
  rw [gauss_equiv q r e.toEquiv e.map_app, Fintype.card_congr e.toEquiv]

section General
variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L N : Submodule ℤ E) (hLN : L ≤ N)
    (hInt : N ≤ B.dualSubmodule N) (hsym : B.IsSymm)
    (hL : EvenOn B L) (hN : EvenOn B N)

local notation "QL" => quadratic B hsym L hL
local notation "QN" => quadratic B hsym N hN
local notation "H" => extensionSubgroup B L N hLN hInt
local notation "P" => perp QL H
local notation "K" => isotropicCopy QL H

include hLN hInt in
theorem lattice_normalized_gauss [Fintype (Disc B L)] [Fintype (Disc B N)]
    (hnd : (QL).polarBilin.Nondegenerate) : normalizedGauss QL = normalizedGauss QN := by
  classical
  exact (normalized_gauss_reduction QL H
    (extension_isotropic B L N hLN hInt hsym hL hN) hnd).trans
      (normalizedGauss_isometry QN _ (discriminantIsometry B L N hLN hInt hsym hL hN)).symm

noncomputable def normalizedDiscriminant [Finite (Disc B L)] : ℂ := by
  letI := Fintype.ofFinite (Disc B L)
  exact normalizedGauss QL

include hLN hInt in
/-- General lattice transfer: full span and finite generation supply the
nondegeneracy of the quotient pairing via the already proved double dual. -/
theorem normalized_discriminant_extension [Finite (Disc B L)] [Finite (Disc B N)]
    (hB : B.Nondegenerate) (hfg : L.FG) (hspan : Submodule.span ℚ (L : Set E) = ⊤) :
    normalizedDiscriminant B L hsym hL = normalizedDiscriminant B N hsym hN := by
  let := Fintype.ofFinite (Disc B L)
  let := Fintype.ofFinite (Disc B N)
  exact lattice_normalized_gauss B L N hLN hInt hsym hL hN
    (pairing_nondegenerate B hsym L hL hB hfg hspan)

end General

end IntegralLattices.EvenLatticeGaussTransfer
