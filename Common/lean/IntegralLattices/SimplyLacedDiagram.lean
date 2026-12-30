import IntegralLattices.IntegralLatticeCartan
import IntegralLattices.PositiveGraphCartan

/-! Graphs attached to simply-laced positive Cartan matrices. Each
component is a tree and each vertex has degree at most three. -/

namespace IntegralLattices.SimplyLacedDiagram

variable {V : Type*} (C : Matrix V V ℤ) (hsym : C.IsSymm)
    (hdiag : ∀ i, C i i = 2)

def diagram : SimpleGraph V where
  Adj i j := C i j = -1
  symm := ⟨fun i j h => (hsym.apply i j).trans h⟩
  loopless := ⟨fun i h => by rw [hdiag i] at h; norm_num at h⟩

instance : DecidableRel (diagram C hsym hdiag).Adj := fun _ _ => inferInstanceAs (Decidable (_ = _))

theorem diagram_adj (i j : V) : (diagram C hsym hdiag).Adj i j ↔ C i j = -1 := Iff.rfl

variable [Fintype V] [DecidableEq V]
    (hoff : ∀ i j, i ≠ j → C i j = -1 ∨ C i j = 0)

include hoff

omit [Fintype V] in
theorem diagram_cartan_eq : PositiveGraphCartan.cartan (diagram C hsym hdiag) =
    C.map (Int.cast : ℤ → ℚ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    norm_num [PositiveGraphCartan.cartan, SimpleGraph.adjMatrix_apply, diagram_adj, hdiag]
  · rcases hoff i j hij with h | h <;>
      simp [PositiveGraphCartan.cartan, SimpleGraph.adjMatrix_apply, diagram_adj,
        hij, h]

variable (hpos : (C.map (Int.cast : ℤ → ℚ)).PosDef)

include hpos

omit [Fintype V] [DecidableEq V] in
theorem isAcyclic [Finite V] : (diagram C hsym hdiag).IsAcyclic := by
  classical
  exact PositiveGraphCartan.isAcyclic _ (by rw [diagram_cartan_eq C hsym hdiag hoff]; exact hpos)

omit [DecidableEq V] in
theorem degree_le_three (i : V) : (diagram C hsym hdiag).degree i ≤ 3 := by
  classical
  exact PositiveGraphCartan.degree_le_three _
    (by rw [diagram_cartan_eq C hsym hdiag hoff]; exact hpos) i

end IntegralLattices.SimplyLacedDiagram

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

noncomputable def dynkinDiagram : SimpleGraph b.support :=
  SimplyLacedDiagram.diagram b.cartanMatrix (cartan_symm B L hsym hpos hint b)
    (cartan_diagonal B L hsym hpos hint b)

noncomputable instance : DecidableRel (dynkinDiagram B L hsym hpos hint b).Adj :=
  fun i j => inferInstanceAs (Decidable (b.cartanMatrix i j = -1))

theorem dynkin_adj (i j : b.support) :
    (dynkinDiagram B L hsym hpos hint b).Adj i j ↔ b.cartanMatrix i j = -1 := Iff.rfl

theorem dynkin_isAcyclic : (dynkinDiagram B L hsym hpos hint b).IsAcyclic := by
  classical
  exact SimplyLacedDiagram.isAcyclic _ _ _ (cartan_off_diagonal B L hsym hpos hint b)
    (cartan_posDef B L hsym hpos hint b)

theorem dynkin_degree_le_three (i : b.support) :
    (dynkinDiagram B L hsym hpos hint b).degree i ≤ 3 := by
  classical
  exact SimplyLacedDiagram.degree_le_three _ _ _ (cartan_off_diagonal B L hsym hpos hint b)
    (cartan_posDef B L hsym hpos hint b) i

end IntegralLattices.IntegralLatticeRoots
