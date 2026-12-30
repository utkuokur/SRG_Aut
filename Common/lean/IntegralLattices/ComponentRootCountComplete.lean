import IntegralLattices.ComponentTypeAssignment
import IntegralLattices.ExceptionalRootCount

/-!
# The number of roots of a root diagram with given components

`exceptionalCounts`: the diagrams `E6`, `E7`, `E8` have 72, 126, 240 roots.  With the counts
`n(n+1)` for a path and `2m(m−1)` for `D_m`, every component of a root diagram has the number of
roots of its type.  `root_shapes_of_480_support`: an even lattice with at most sixteen simple roots
and 480 roots has sixteen simple roots, in two components `E8` or one component `D16`.
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open IntegralGramCoordinates ThreeArmCartan DThreeArm ThreeArmPerm

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

/-- The exceptional code counts: `E6`, `E7`, `E8`. -/
theorem exceptionalCounts : ExceptionalCounts :=
  ⟨ExceptionalRootCount.e6_code_count, ExceptionalRootCount.e7_code_count,
    E8Lattice.e8_code_count⟩

/-- `480` roots with at most sixteen simple roots: sixteen simple roots and
the diagram is two `E8` components or one `D16`. -/
theorem root_shapes_of_480_support (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ))
    [Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent]
    (h16 : b.support.card ≤ 16) (h480 : Nat.card (Root B L) = 480) :
    b.support.card = 16 ∧
    ∃ t : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent → RootCountBound.ComponentType,
      (∀ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent,
        Nat.card c = (t c).rank ∧
        Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = (t c).roots) ∧
      ((Fintype.card (dynkinDiagram B L hsym hpos hint b).ConnectedComponent = 2 ∧
          ∀ c, t c = .e8) ∨
        (Fintype.card (dynkinDiagram B L hsym hpos hint b).ConnectedComponent = 1 ∧
          ∀ c, t c = .dee 16)) :=
  root_shapes_of_480 B L hsym hpos hint b exceptionalCounts heven h16 h480

end IntegralLattices.IntegralLatticeRoots

