import IntegralLattices.QuadraticGaussOrthogonality
import Mathlib.LinearAlgebra.Prod

/-!
# The graph of an anti-isometry

For quadratic modules `Q` on `A` and `R` on `B` with values in `ℚ/ℤ`, `sumForm Q R` is the form `Q x
+ R y` on `A × B`.  If `e : A ≃ B` reverses the sign of the norm, its graph is isotropic for
`sumForm Q R` (`graph_isotropic`), and equal to its orthogonal complement when the pairing of `R` is
nondegenerate (`graph_self_perp`).
-/

namespace IntegralLattices.QuadraticAntiIsometryGraph

open DiscriminantNorm QuadraticGaussOrthogonality

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (Q : QuadraticMap ℤ A ModZ) (R : QuadraticMap ℤ B ModZ)

def sumForm : QuadraticMap ℤ (A × B) ModZ :=
  Q.comp (LinearMap.fst ℤ A B) + R.comp (LinearMap.snd ℤ A B)

theorem sumForm_apply (x : A × B) : sumForm Q R x = Q x.1 + R x.2 := rfl

theorem sumForm_polar (x y : A × B) :
    (sumForm Q R).polarBilin x y = Q.polarBilin x.1 y.1 + R.polarBilin x.2 y.2 := by
  change (Q (x.1+y.1) + R (x.2+y.2)) - (Q x.1 + R x.2) - (Q y.1 + R y.2) =
    (Q (x.1+y.1) - Q x.1 - Q y.1) + (R (x.2+y.2) - R x.2 - R y.2)
  abel

variable (e : A ≃ₗ[ℤ] B) (hanti : ∀ x, Q x + R (e x) = 0)

include hanti in
theorem polar_opposite (x y : A) :
    Q.polarBilin x y + R.polarBilin (e x) (e y) = 0 := by
  have hxy := hanti (x+y)
  rw [map_add e] at hxy
  change (Q (x+y)-Q x-Q y) + (R (e x+e y)-R (e x)-R (e y)) = 0
  calc
    _ = (Q (x+y) + R (e x+e y)) - (Q x+R (e x)) - (Q y+R (e y)) := by abel
    _ = 0 := by rw [hxy, hanti, hanti]; simp

include hanti in
theorem graph_isotropic (x : e.toLinearMap.graph) : sumForm Q R x.val = 0 := by
  rw [sumForm_apply, (LinearMap.mem_graph_iff e.toLinearMap x.val).mp x.property]
  exact hanti x.val.1

include hanti in
theorem graph_self_perp (hnd : R.polarBilin.Nondegenerate) :
    perp (sumForm Q R) e.toLinearMap.graph = e.toLinearMap.graph := by
  apply le_antisymm
  · intro x hx
    apply (LinearMap.mem_graph_iff e.toLinearMap x).mpr
    apply sub_eq_zero.mp
    apply hnd.1 (x.2-e x.1)
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    have h := hx ⟨(z, e z), (LinearMap.mem_graph_iff _ _).mpr rfl⟩
    rw [sumForm_polar] at h
    have ha := polar_opposite Q R e hanti x.1 z
    rw [map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr (add_left_cancel (h.trans ha.symm))
  · exact isotropic_le_perp _ _ (graph_isotropic Q R e hanti)

end IntegralLattices.QuadraticAntiIsometryGraph
