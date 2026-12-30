import IntegralLattices.RootComponentGram

/-! Roots of an even lattice decompose over the orthogonal component
lattices of its simple-root diagram: every root lies in exactly one
component lattice, so the root count is the sum of the component root
counts. Evenness of the ambient lattice is an explicit hypothesis (it holds
for the glued rank-sixteen lattices). Nothing about ranks, the full root
span or the classification is claimed here. -/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

theorem componentLattice_le_ambient
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    componentLattice B L hsym hpos hint b c ≤ L :=
  (componentLattice_le B L hsym hpos hint b c).trans (rootLattice_le B L)

/-- Roots of a component lattice are roots of the ambient lattice. -/
def componentRootIncl (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (r : Root B (componentLattice B L hsym hpos hint b c)) : Root B L :=
  ⟨r.val, componentLattice_le_ambient B L hsym hpos hint b c r.property.1, r.property.2⟩

theorem componentRootIncl_injective
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    Function.Injective (componentRootIncl B L hsym hpos hint b c) :=
  fun r s h => Subtype.ext (show (componentRootIncl B L hsym hpos hint b c r).val =
    (componentRootIncl B L hsym hpos hint b c s).val from congrArg Subtype.val h)

theorem finite_component_roots
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    Finite (Root B (componentLattice B L hsym hpos hint b c)) :=
  Finite.of_injective _ (componentRootIncl_injective B L hsym hpos hint b c)

/-- A root cannot lie in two distinct component lattices. -/
theorem component_unique {c d : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent}
    (hcd : c ≠ d) (r : Root B L) (hc : r.val ∈ componentLattice B L hsym hpos hint b c)
    (hd : r.val ∈ componentLattice B L hsym hpos hint b d) : False := by
  have h := distinct_component_lattices_orthogonal B L hsym hpos hint b c d hcd hc hd
  rw [r.property.2] at h
  norm_num at h

/-- Every root of an even lattice lies in some component lattice. -/
theorem exists_component_mem (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ)) (r : Root B L) :
    ∃ c, r.val ∈ componentLattice B L hsym hpos hint b c := by
  classical
  let : Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent := Fintype.ofFinite _
  have hmem : r.val ∈ ⨆ c ∈ (Finset.univ : Finset _), componentLattice B L hsym hpos hint b c := by
    simp only [Finset.mem_univ, iSup_pos]
    rw [← rootLattice_eq_iSup_components B L hsym hpos hint b]
    exact Submodule.subset_span r.property
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hmem
  have hnorm : ∀ c, ∃ n : ℤ, B (μ c : E) (μ c : E) = 2 * (n : ℚ) :=
    fun c => heven _ (componentLattice_le_ambient B L hsym hpos hint b c (μ c).property)
  choose k hk using hnorm
  have hk0 : ∀ c, 0 ≤ k c := by
    intro c
    have h := hpos.nonneg (μ c : E)
    change 0 ≤ B (μ c : E) (μ c : E) at h
    rw [hk c] at h
    exact_mod_cast (by linarith : (0 : ℚ) ≤ k c)
  have hdiag : ∀ c, ∑ d, B (μ d : E) (μ c : E) = B (μ c : E) (μ c : E) := by
    intro c
    refine Finset.sum_eq_single c (fun d _ hd => ?_) (fun h => absurd (Finset.mem_univ c) h)
    exact distinct_component_lattices_orthogonal B L hsym hpos hint b d c hd
      (μ d).property (μ c).property
  have hsum : ∑ x, k x = 1 := by
    have h2 : B r.val r.val = 2 := r.property.2
    rw [← hμ] at h2
    simp only [map_sum, LinearMap.sum_apply] at h2
    simp only [hdiag, hk, ← Finset.mul_sum] at h2
    have h3 : ((∑ x, k x : ℤ) : ℚ) = 1 := by push_cast; linarith
    exact_mod_cast h3
  obtain ⟨c, hc⟩ : ∃ c, k c ≠ 0 := by
    by_contra hall
    have hall' : ∀ c, k c = 0 := fun c => by
      by_contra h
      exact hall ⟨c, h⟩
    simp [hall'] at hsum
  refine ⟨c, ?_⟩
  have hrest : ∀ d, d ≠ c → k d = 0 := by
    intro d hd
    have h1 : 1 ≤ k c := by have := hk0 c; omega
    have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ c)
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.erase c, k x := Finset.sum_nonneg (fun x _ => hk0 x)
    have hzero : ∑ x ∈ Finset.univ.erase c, k x = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hk0 x)).mp hzero d
      (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩)
  have hzero : ∀ d, d ≠ c → (μ d : E) = 0 := by
    intro d hd
    apply hpos.anisotropic
    change B (μ d : E) (μ d : E) = 0
    rw [hk d, hrest d hd]
    simp
  rw [← hμ, Finset.sum_eq_single c (fun d _ hd => by rw [hzero d hd])
    (fun h => absurd (Finset.mem_univ c) h)]
  exact (μ c).property

/-- The component containing a root. -/
noncomputable def rootComponent (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ)) (r : Root B L) :
    (dynkinDiagram B L hsym hpos hint b).ConnectedComponent :=
  Classical.choose (exists_component_mem B L hsym hpos hint b heven r)

theorem rootComponent_mem (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ)) (r : Root B L) :
    r.val ∈ componentLattice B L hsym hpos hint b (rootComponent B L hsym hpos hint b heven r) :=
  Classical.choose_spec (exists_component_mem B L hsym hpos hint b heven r)

theorem rootComponent_eq_iff (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ)) (r : Root B L)
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    rootComponent B L hsym hpos hint b heven r = c ↔
      r.val ∈ componentLattice B L hsym hpos hint b c := by
  constructor
  · rintro rfl
    exact rootComponent_mem B L hsym hpos hint b heven r
  · intro hc
    by_contra hne
    exact component_unique B L hsym hpos hint b hne r
      (rootComponent_mem B L hsym hpos hint b heven r) hc

/-- Roots with a given component are exactly the roots of that component lattice. -/
noncomputable def fiberEquiv (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ))
    (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) :
    {r : Root B L // rootComponent B L hsym hpos hint b heven r = c} ≃
      Root B (componentLattice B L hsym hpos hint b c) where
  toFun r := ⟨r.val.val, (rootComponent_eq_iff B L hsym hpos hint b heven r.val c).mp r.property,
    r.val.property.2⟩
  invFun s := ⟨componentRootIncl B L hsym hpos hint b c s,
    (rootComponent_eq_iff B L hsym hpos hint b heven _ c).mpr s.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The roots of an even lattice are the disjoint union of the component roots. -/
noncomputable def rootsEquivSigma (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ)) :
    Root B L ≃ Σ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent,
      Root B (componentLattice B L hsym hpos hint b c) :=
  (Equiv.sigmaFiberEquiv (rootComponent B L hsym hpos hint b heven)).symm.trans
    (Equiv.sigmaCongrRight (fiberEquiv B L hsym hpos hint b heven))

/-- The root count of an even lattice is the sum of its component root counts. -/
theorem card_roots_eq_sum_components (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ))
    [Fintype (dynkinDiagram B L hsym hpos hint b).ConnectedComponent] :
    Nat.card (Root B L) =
      ∑ c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent,
        Nat.card (Root B (componentLattice B L hsym hpos hint b c)) := by
  have := fun c => finite_component_roots B L hsym hpos hint b c
  rw [Nat.card_congr (rootsEquivSigma B L hsym hpos hint b heven), Nat.card_sigma]

end IntegralLattices.IntegralLatticeRoots
