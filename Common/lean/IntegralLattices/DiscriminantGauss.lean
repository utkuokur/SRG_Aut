import IntegralLattices.GaussCharacter
import IntegralLattices.PrimarySplit

/-!
# The Gauss sum of a quadratic module killed by 12

`primary_gauss`: for a finite quadratic module `Q : A → ℚ/ℤ` with `12 • A = 0`, the Gauss sum of `Q`
is the product of the Gauss sums of its parts killed by 4 and by 3.
-/

namespace IntegralLattices.DiscriminantGauss

open DiscriminantNorm GaussCharacter PrimarySplit DiscriminantGroup

theorem primary_gauss {A : Type*} [AddCommGroup A] [Fintype A]
    [Fintype (killedPart (A := A) 4)] [Fintype (killedPart (A := A) 3)]
    (Q : QuadraticMap ℤ A ModZ) (hexp : ∀ x : A, (12 : ℤ) • x = 0) :
    gauss Q = gauss (fourPartQuadratic Q) *
      gauss (fun x : killedPart (A := A) 3 => Q x.val) := by
  rw [gauss_equiv (fun x : killedPart (A := A) 4 × killedPart (A := A) 3 =>
    fourPartQuadratic Q x.1 + Q x.2.val) Q (primaryEquiv hexp).symm.toEquiv
      (fun x => quadratic_primary_sum Q x.1 x.2)]
  exact gauss_prod (fourPartQuadratic Q) (fun x : killedPart (A := A) 3 => Q x.val)

end IntegralLattices.DiscriminantGauss
