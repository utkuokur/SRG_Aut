import IntegralLattices.ComponentRank
import IntegralLattices.DComponentRootCount
import IntegralLattices.RootCountBound
import IntegralLattices.RootDecomposition
import IntegralLattices.ThreeArmPermutation

/-!
# Every component of a root diagram has a type

Every connected component of the diagram of simple roots of a positive integral lattice has a type
`A_{n+1}`, `D_m` (`m ≥ 4`), `E6`, `E7` or `E8` with the rank and the number of roots of that type
(`component_type`; the three numbers for the exceptional types are the hypothesis
`ExceptionalCounts`, proved in `ComponentRootCountComplete`).  Summing over the components gives the
rank and the number of roots of the lattice (`exists_component_types`), and 480 roots with at most
sixteen simple roots force two components `E8` or one `D16` (`root_shapes_of_480`).
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open scoped BigOperators
open IntegralGramCoordinates ThreeArmCartan DThreeArm ThreeArmPerm RootCountBound

/-- Number of norm-two integer codes of a three-arm Gram matrix. -/
noncomputable def codeCount (len : Fin 3 → ℕ) : ℕ :=
  Nat.card {x : Vertex len → ℤ // pairing (matrix len) x x = 2}

/-- The exceptional code counts, a hypothesis here; `ComponentRootCountComplete` proves them. -/
structure ExceptionalCounts : Prop where
  e6 : codeCount ![1, 2, 2] = 72
  e7 : codeCount ![1, 2, 3] = 126
  e8 : codeCount ![1, 2, 4] = 240

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

/-- Each component has a classical type matching its rank and root count. -/
theorem component_type (hX : ExceptionalCounts)
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    ∃ t : ComponentType, t.Admissible ∧ Nat.card c = t.rank ∧
      Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = t.roots := by
  rcases component_rank_model B L hsym hpos hint b c with ⟨n, hr, hm⟩ | ⟨len, hlen, ha, hr, hm⟩
  · exact ⟨.path n, True.intro, hr, hm.path_root_count⟩
  · rcases allowedUnordered_shape len ha with ⟨r₀, hD⟩ | hE
    · refine ⟨.dee (len r₀ + 3), ?_, ?_, ?_⟩
      · show 4 ≤ len r₀ + 3
        have := hlen r₀
        omega
      · show Nat.card c = len r₀ + 3
        rw [hr]
        have h1 := Finset.sum_erase_add Finset.univ len (Finset.mem_univ r₀)
        rw [Finset.sum_eq_card_nsmul (fun r hr => hD r (Finset.ne_of_mem_erase hr)),
          Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
          Fin.sum_univ_three, smul_eq_mul] at h1
        omega
      · show _ = 2 * (len r₀ + 3) * (len r₀ + 3 - 1)
        rw [show len r₀ + 3 - 1 = len r₀ + 2 by omega]
        exact HasModel.dShape_root_count len r₀ hD (hlen r₀) hm
    · obtain ⟨k, hk, hsum, hcard⟩ := eShape_code_card_rank len hE
      obtain ⟨e⟩ := hm.root_equiv
      have hcount : Nat.card (Root B (componentLattice B L hsym hpos hint b c)) =
          codeCount ![1, 2, k] := by
        rw [← Nat.card_congr e]
        exact hcard
      rcases hk with rfl | rfl | rfl
      · exact ⟨.e6, True.intro, by rw [hr]; show _ = 6; omega, by rw [hcount, hX.e6]; rfl⟩
      · exact ⟨.e7, True.intro, by rw [hr]; show _ = 7; omega, by rw [hcount, hX.e7]; rfl⟩
      · exact ⟨.e8, True.intro, by rw [hr]; show _ = 8; omega, by rw [hcount, hX.e8]; rfl⟩

/-- A type for every component, with the rank and root-count totals. -/
theorem exists_component_types (hX : ExceptionalCounts)
    (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ))
    [Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent] :
    ∃ t : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent → ComponentType,
      (∀ c, (t c).Admissible) ∧
      (∀ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent, Nat.card c = (t c).rank ∧
        Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = (t c).roots) ∧
      (∑ c, (t c).rank = b.support.card) ∧ (∑ c, (t c).roots = Nat.card (Root B L)) := by
  choose t ht using component_type B L hsym hpos hint b hX
  refine ⟨t, fun d => (ht d).1, fun d => (ht d).2, ?_, ?_⟩
  · rw [← sum_component_card B L hsym hpos hint b]
    exact Finset.sum_congr rfl (fun d _ => ((ht d).2.1).symm)
  · rw [card_roots_eq_sum_components B L hsym hpos hint b heven]
    exact Finset.sum_congr rfl (fun d _ => ((ht d).2.2).symm)

/-- `480` roots with at most sixteen simple roots: the diagram has exactly
sixteen simple roots and is two `E8` components or one `D16`. -/
theorem root_shapes_of_480 (hX : ExceptionalCounts)
    (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ))
    [Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent]
    (h16 : b.support.card ≤ 16) (h480 : Nat.card (Root B L) = 480) :
    b.support.card = 16 ∧
    ∃ t : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent → ComponentType,
      (∀ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent, Nat.card c = (t c).rank ∧
        Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = (t c).roots) ∧
      ((Fintype.card (dynkinDiagram B L hsym hpos hint b).ConnectedComponent = 2 ∧
          ∀ c, t c = .e8) ∨
        (Fintype.card (dynkinDiagram B L hsym hpos hint b).ConnectedComponent = 1 ∧
          ∀ c, t c = .dee 16)) := by
  obtain ⟨t, hadm, hspec, hrank, hroots⟩ :=
    exists_component_types B L hsym hpos hint b hX heven
  have h16' : ∑ c, (t c).rank ≤ 16 := by rw [hrank]; exact h16
  have h480' : ∑ c, (t c).roots = 480 := by rw [hroots]; exact h480
  refine ⟨?_, t, hspec, shapes_of_480_fintype t hadm h16' h480'⟩
  rw [← hrank]
  exact rank_of_480_fintype t hadm h16' h480'

end IntegralLattices.IntegralLatticeRoots
