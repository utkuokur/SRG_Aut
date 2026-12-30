import IntegralLattices.PositiveGraphBranching
import IntegralLattices.SimplyLacedDiagram

/-!
# At most one vertex of degree three in a component of a root diagram

In the diagram of a positive definite simply-laced Cartan matrix, two vertices of degree at least
three in the same connected component are equal (`branching_eq_of_reachable`); the same for the
diagram of simple roots of a positive integral lattice (`dynkin_branching_eq_of_reachable`,
`dynkin_component_branching_subsingleton`).
-/

namespace IntegralLattices.SimplyLacedDiagram

variable {V : Type*} [Fintype V]
    (C : Matrix V V ℤ) (hsym : C.IsSymm) (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j = -1 ∨ C i j = 0)
    (hpos : (C.map (Int.cast : ℤ → ℚ)).PosDef)

include hoff hpos

theorem branching_eq_of_reachable {u v : V}
    (hr : (diagram C hsym hdiag).Reachable u v)
    (hu : 3 ≤ (diagram C hsym hdiag).degree u)
    (hv : 3 ≤ (diagram C hsym hdiag).degree v) : u = v := by
  classical
  exact PositiveGraphCartan.branching_eq_of_reachable _
    (by rw [diagram_cartan_eq C hsym hdiag hoff]; exact hpos) hr hu hv

end IntegralLattices.SimplyLacedDiagram

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

theorem dynkin_branching_eq_of_reachable {u v : b.support}
    (hr : (dynkinDiagram B L hsym hpos hint b).Reachable u v)
    (hu : 3 ≤ (dynkinDiagram B L hsym hpos hint b).degree u)
    (hv : 3 ≤ (dynkinDiagram B L hsym hpos hint b).degree v) : u = v := by
  classical
  exact SimplyLacedDiagram.branching_eq_of_reachable _ _ _
    (cartan_off_diagonal B L hsym hpos hint b) (cartan_posDef B L hsym hpos hint b) hr hu hv

theorem dynkin_component_branching_subsingleton
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    {v | v ∈ c.supp ∧ 3 ≤ (dynkinDiagram B L hsym hpos hint b).degree v}.Subsingleton := by
  intro u hu v hv
  exact dynkin_branching_eq_of_reachable B L hsym hpos hint b
    (c.reachable_of_mem_supp hu.1 hv.1) hu.2 hv.2

end IntegralLattices.IntegralLatticeRoots
