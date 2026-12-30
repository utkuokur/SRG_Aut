import IntegralLattices.ComponentRootCountComplete

/-!
`HasRank16Shape`: sixteen simple roots, and the root diagram is two `E8` components or one `D16`.
`hasRank16Shape_of_480`: this holds for an even lattice with at most sixteen simple roots and
exactly 480 roots.
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open scoped BigOperators
open RootCountBound

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

/-- The shape statement with `Nat.card`, needing no finiteness instance. -/
def HasRank16Shape : Prop :=
  b.support.card = 16 ∧
  ∃ t : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent → ComponentType,
    (∀ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent,
      Nat.card c = (t c).rank ∧
      Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = (t c).roots) ∧
    ((Nat.card (dynkinDiagram B L hsym hpos hint b).ConnectedComponent = 2 ∧
        ∀ c, t c = .e8) ∨
      (Nat.card (dynkinDiagram B L hsym hpos hint b).ConnectedComponent = 1 ∧
        ∀ c, t c = .dee 16))

theorem hasRank16Shape_of_480 (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ))
    (h16 : b.support.card ≤ 16) (h480 : Nat.card (Root B L) = 480) :
    HasRank16Shape B L hsym hpos hint b := by
  classical
  let : Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨hcard, t, hspec, hshape⟩ :=
    root_shapes_of_480_support B L hsym hpos hint b heven h16 h480
  refine ⟨hcard, t, hspec, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hshape

end IntegralLattices.IntegralLatticeRoots

