import IntegralLattices.ThreeArmCoverIsomorphism

/-!
# The connected diagrams with positive definite `2 − A`

`HasModel G`: the graph `G` is a path, or a diagram with three arms whose lengths are, in some
order, `1, 1, k` or `1, 2, 2` or `1, 2, 3` or `1, 2, 4` (`AllowedUnordered`: the solutions of
`1/(a+1) + 1/(b+1) + 1/(c+1) > 1`).  A connected graph with positive definite `2 − A` has such a
model (`connected_hasModel`), and so has every connected component of a graph with positive definite
`2 − A` (`component_hasModel`).
-/

namespace IntegralLattices.PositiveDiagramCover

open SimpleGraph TreePathCover TreeDiagramIsomorphism
open scoped BigOperators

/-- The arm list without choosing an ordering of the three neighbors. -/
def AllowedUnordered (a b c : ℕ) : Prop :=
  ThreeArmLengths.Allowed a b c ∨ ThreeArmLengths.Allowed a c b ∨
  ThreeArmLengths.Allowed b a c ∨ ThreeArmLengths.Allowed b c a ∨
  ThreeArmLengths.Allowed c a b ∨ ThreeArmLengths.Allowed c b a

theorem unordered_of_reciprocal {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 1 < 1/((a : ℚ)+1) + 1/((b : ℚ)+1) + 1/((c : ℚ)+1)) :
    AllowedUnordered a b c := by
  have hs (x y z : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
      (he : 1/((x : ℚ)+1) + 1/((y : ℚ)+1) + 1/((z : ℚ)+1) =
        1/((a : ℚ)+1) + 1/((b : ℚ)+1) + 1/((c : ℚ)+1)) :
      ThreeArmLengths.Allowed x y z :=
    ThreeArmLengths.allowed_of_reciprocal hx hxy hyz (by rwa [he])
  unfold AllowedUnordered
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact Or.inl (hs a b c ha hab hbc rfl)
    · rcases le_total a c with hac | hca
      · exact Or.inr (Or.inl (hs a c b ha hac hcb (by ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs c a b hc hca hab (by ring))))))
  · rcases le_total a c with hac | hca
    · exact Or.inr (Or.inr (Or.inl (hs b a c hb hba hac (by ring))))
    · rcases le_total b c with hbc | hcb
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hs b c a hb hbc hca (by ring)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hs c b a hc hcb hba (by ring))))))

/-- An isomorphism with a nonempty path, or with one of the allowed
three-arm graphs (the arms are unordered). -/
def HasModel {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ n : ℕ, Nonempty (pathGraph (n+1) ≃g G)) ∨
    ∃ len : Fin 3 → ℕ, (∀ r, 0 < len r) ∧
      AllowedUnordered (len 0) (len 1) (len 2) ∧
      Nonempty (ThreeArmCartan.graph len ≃g G)

theorem connected_hasModel {V : Type*} [Finite V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : (PositiveGraphCartan.cartan G).PosDef) (hc : G.Preconnected) : HasModel G := by
  have ha := PositiveGraphCartan.isAcyclic G hp
  rcases positive_connected_path_or_three_arm G hp hc with hpath | harms
  · obtain ⟨u, v, p, hpath, hs⟩ := hpath
    exact Or.inl ⟨p.length, ⟨spanningPathIso ha p hpath hs⟩⟩
  · obtain ⟨C⟩ := harms
    let e := C.iso ha
    have hm : (ThreeArmCartan.matrix C.lengths).PosDef := by
      rw [← ThreeArmCartan.embedding_submatrix G C.lengths e.toEmbedding]
      exact hp.submatrix e.injective
    have hr := ThreeArmCartan.reciprocal_of_posDef C.lengths C.lengths_pos hm
    have hnum : 1 < 1/((C.lengths 0 : ℚ)+1) + 1/((C.lengths 1 : ℚ)+1) +
        1/((C.lengths 2 : ℚ)+1) := by
      simpa [Fin.sum_univ_succ, add_assoc] using hr
    exact Or.inr ⟨C.lengths, C.lengths_pos,
      unordered_of_reciprocal (C.lengths_pos 0) (C.lengths_pos 1) (C.lengths_pos 2) hnum, ⟨e⟩⟩

theorem component_cartan {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [DecidableRel c.toSimpleGraph.Adj] :
    (PositiveGraphCartan.cartan G).submatrix (fun v : c.supp => v.val) (fun v : c.supp => v.val) =
      PositiveGraphCartan.cartan c.toSimpleGraph := by
  ext i j
  simp [PositiveGraphCartan.cartan, Matrix.submatrix, SimpleGraph.adjMatrix_apply,
    ConnectedComponent.toSimpleGraph, SimpleGraph.comap,
    Matrix.one_apply, Subtype.ext_iff]

theorem component_hasModel {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : (PositiveGraphCartan.cartan G).PosDef) (c : G.ConnectedComponent) :
    HasModel c.toSimpleGraph := by
  classical
  have hc := c.connected_toSimpleGraph
  let := hc.nonempty
  have hp' : (PositiveGraphCartan.cartan c.toSimpleGraph).PosDef := by
    rw [← component_cartan G c]
    exact hp.submatrix Subtype.val_injective
  exact connected_hasModel c.toSimpleGraph hp' hc.preconnected

end IntegralLattices.PositiveDiagramCover
