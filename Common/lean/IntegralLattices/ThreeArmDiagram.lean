import IntegralLattices.PositiveGraphCartan
import IntegralLattices.ThreeArmCartan

/-! Three-arm diagrams and their induced embeddings. Positivity is inherited
from the ambient graph by the injective principal-submatrix theorem. -/

namespace IntegralLattices.ThreeArmCartan

open scoped Matrix

theorem matrix_symm (len : Fin 3 → ℕ) : (matrix len).IsSymm := by
  ext x y
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      obtain ⟨r, i⟩ := a
      obtain ⟨s, j⟩ := b
      by_cases hrs : r = s
      · subst s
        simp only [Matrix.transpose_apply, matrix]
        simp only [eq_comm]
        ring_nf
      · simp [Matrix.transpose_apply, matrix, hrs, Ne.symm hrs]

theorem matrix_diagonal (len : Fin 3 → ℕ) (x : Vertex len) : matrix len x x = 2 := by
  cases x with
  | none => rfl
  | some a => simp [matrix]

theorem matrix_off_diagonal (len : Fin 3 → ℕ) {x y : Vertex len} (hxy : x ≠ y) :
    matrix len x y = -1 ∨ matrix len x y = 0 := by
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some b => simp only [matrix]; split_ifs <;> simp
  | some a =>
    cases y with
    | none => simp only [matrix]; split_ifs <;> simp
    | some b =>
      obtain ⟨r, i⟩ := a
      obtain ⟨s, j⟩ := b
      by_cases hrs : r = s
      · subst s
        have hij : i.val ≠ j.val := by
          intro he
          exact hxy (congrArg (fun k => some (Sigma.mk r k)) (Fin.ext he))
        simp only [matrix, ite_eq_right hij]
        have hn : ¬ (j.val = i.val+1 ∧ j.val+1 = i.val) := by omega
        split_ifs <;> norm_num <;> tauto
      · simp [matrix, hrs]

def graph (len : Fin 3 → ℕ) : SimpleGraph (Vertex len) where
  Adj x y := matrix len x y = -1
  symm := ⟨fun x y h => ((matrix_symm len).apply x y).trans h⟩
  loopless := ⟨fun x h => by rw [matrix_diagonal] at h; norm_num at h⟩

instance (len : Fin 3 → ℕ) : DecidableRel (graph len).Adj :=
  fun x y => inferInstanceAs (Decidable (matrix len x y = -1))

theorem graph_cartan (len : Fin 3 → ℕ) : PositiveGraphCartan.cartan (graph len) = matrix len := by
  ext x y
  have hadj : (graph len).Adj x y ↔ matrix len x y = -1 := Iff.rfl
  by_cases hxy : x = y
  · subst y
    norm_num [PositiveGraphCartan.cartan, SimpleGraph.adjMatrix_apply, hadj, matrix_diagonal]
  · rcases matrix_off_diagonal len hxy with h | h <;>
      simp [PositiveGraphCartan.cartan, SimpleGraph.adjMatrix_apply, hadj, hxy, h]

theorem embedding_submatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (len : Fin 3 → ℕ)
    (e : graph len ↪g G) :
    (PositiveGraphCartan.cartan G).submatrix e e = matrix len := by
  rw [← graph_cartan]
  ext x y
  simp [Matrix.submatrix, PositiveGraphCartan.cartan, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply, e.injective.eq_iff, e.map_adj_iff]

theorem embedded_lengths_allowed {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hp : (PositiveGraphCartan.cartan G).PosDef)
    {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (e : graph ![a, b, c] ↪g G) : ThreeArmLengths.Allowed a b c := by
  apply sorted_lengths_of_posDef ha hab hbc
  rw [← embedding_submatrix G ![a, b, c] e]
  exact hp.submatrix e.injective

/-- The arm lengths of `G` are restricted: whenever the three-arm diagram with arm lengths
`0 < a ≤ b ≤ c` embeds in `G`, the triple `(a, b, c)` is allowed (`ThreeArmLengths.Allowed`). -/
def ArmLengthsRestricted {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {a b c : ℕ}, 0 < a → a ≤ b → b ≤ c →
    (graph ![a, b, c] ↪g G) → ThreeArmLengths.Allowed a b c

theorem armLengthsRestricted_of_posDef {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hp : (PositiveGraphCartan.cartan G).PosDef) :
    ArmLengthsRestricted G :=
  fun ha hab hbc e => embedded_lengths_allowed G hp ha hab hbc e

end IntegralLattices.ThreeArmCartan
