import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Star.Rat
import IntegralLattices.LatticeDoubleDual

/-!
# The dot product on a subspace of `ℚⁿ`

The lattices of the projects live in subspaces of `ι → ℚ` (the span of the vectors of a graph, the space of a
census lattice, ...) with the dot product as their form.  This file states once what every such space needs:
the restricted form, its value, symmetry, positivity and nondegeneracy.
-/

namespace IntegralLattices.SubspaceDotForm

open Matrix
open LinearMap (BilinForm)

variable {ι : Type*} [Fintype ι] (S : Submodule ℚ (ι → ℚ))

/-- The dot product of `ι → ℚ`, restricted to the subspace `S`. -/
def form : BilinForm ℚ S :=
  BilinForm.restrict (dotProductBilin ℚ ℚ : BilinForm ℚ (ι → ℚ)) S

theorem form_apply (x y : S) : form S x y = dotProduct x.val y.val := rfl

theorem form_symm : (form S).IsSymm := ⟨fun x y => dotProduct_comm x.val y.val⟩

theorem form_pos (x : S) (hx : x ≠ 0) : 0 < form S x x := by
  have hne : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have h := (dotProduct_star_self_pos_iff (v := x.val)).mpr hne
  simpa only [star_trivial] using! h

theorem form_nondegenerate : (form S).Nondegenerate :=
  LatticeDoubleDual.nondegenerate_of_posDef _ fun x hx => form_pos S x hx

end IntegralLattices.SubspaceDotForm
