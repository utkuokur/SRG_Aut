import KovalSRG69.Reduction
import KovalSRG69.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Configurations in an arbitrary space

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 3 (Lemmas 3.1 and 3.2) for
a configuration in an arbitrary rational space `E` with a symmetric positive definite form `B`, as in the
hypothesis `NoG8Configuration` (`Reduction.lean`).  Section 7 works in an odd unimodular lattice `U` of rank 25
containing the configuration and a root `t` orthogonal to it, so the space is not the space of the vertex vectors:
a vector of `U` need not lie in the span of the vertices.

`SpaceConfig B Γ v`: the vectors `v k` have the Gram matrix `3I + A + J`.  We compare them with the model of
`Space.lean`: the coordinates `coord x = (B x (v j))_j` of the vertex `v k` are the column `vertex Γ k` of the
Gram matrix (`coord_vertex`), and a vector of the span of the vertices with coordinates `0` is `0`
(`eq_zero_of_coord`).  This gives the linear identities of the model:
`Σ_k A_mk v_k = 5 v_m + (5/23) Σ_k v_k` (`sum_adj_smul`) and `Σ_k G_km v_k = 8 v_m + 28 u` (`sum_gram_smul`), where
`u = (1/23) Σ_k v_k` (`uOf`); hence `u` lies in the integer span of the vertices (`u_mem_span`, Lemma 3.1).

**Moments** (Lemma 3.2) for every `x ∈ E`, with `c_k = ⟨x, v_k⟩` and `h = ⟨x, u⟩`: `Σ c = 23 h` (`sum_coord`),
`Σ_k c_k ⟨y, v_k⟩ = 8 ⟨x, y⟩ + 7 h ⟨y, u⟩` for `y` in the span of the vertices (`moment_of_mem`), and
`Σ c² ≤ 8 |x|² + 7 h²` (`moment_le`).  For the inequality, `par x = (1/8)(Σ_k c_k v_k − 7 h u)` is the orthogonal
projection of `x` to the span of the vertices (`form_par_vertex`), so `⟨par x, x⟩ ≤ |x|²` (`form_par_le`).

The span of the vertices has dimension 24 (`finrank_span`), as the kernel of `a ↦ Σ_k a_k v_k` is the kernel of
the Gram matrix; so in a space of dimension 25 it is the orthogonal complement of a nonzero vector `t` orthogonal to
all vertices (`mem_span_of_orth`).
-/

namespace KovalSRG69.Det8

open Finset Module
open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

section Coord

variable {V : Type*}

/-- The coordinates `(⟨x, v_j⟩)_j` of a vector. -/
def coord (B : BilinForm ℚ E) (v : V → E) : E →ₗ[ℚ] V → ℚ := LinearMap.pi fun j => B.flip (v j)

theorem coord_apply (B : BilinForm ℚ E) (v : V → E) (x : E) (j : V) : coord B v x j = B x (v j) := rfl

theorem adj_symm {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (k l : V) : Γ.adjMatrix ℚ k l = Γ.adjMatrix ℚ l k := by
  simp [SimpleGraph.adjMatrix_apply, Γ.adj_comm]

end Coord

variable {V : Type*} [Fintype V]

/-- Kovaľ's vector `u = s/23`, where `s` is the sum of the vertex vectors. -/
noncomputable def uOf (v : V → E) : E := (23 : ℚ)⁻¹ • ∑ k, v k

theorem sum_eq_uOf (v : V → E) : ∑ k, v k = (23 : ℚ) • uOf v := by
  rw [uOf, smul_smul]; norm_num

theorem sum_smul_mem_span (v : V → E) (a : V → ℚ) : ∑ k, a k • v k ∈ Submodule.span ℚ (Set.range v) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem uOf_mem_span_rat (v : V → E) : uOf v ∈ Submodule.span ℚ (Set.range v) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k, rfl⟩)

/-- The orthogonal projection `(1/8)(Σ_k ⟨x, v_k⟩ v_k − 7 ⟨x, u⟩ u)` of `x` to the span of the vertices
(`SpaceConfig.form_par_vertex`). -/
noncomputable def par (B : BilinForm ℚ E) (v : V → E) (x : E) : E :=
  (1 / 8 : ℚ) • (∑ k, B x (v k) • v k - (7 * B x (uOf v)) • uOf v)

theorem form_par (B : BilinForm ℚ E) (v : V → E) (x y : E) :
    B (par B v x) y = (1 / 8) * (∑ k, B x (v k) * B (v k) y - 7 * B x (uOf v) * B (uOf v) y) := by
  simp only [par, map_smul, map_sub, map_sum, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    smul_eq_mul]

theorem par_mem_span (B : BilinForm ℚ E) (v : V → E) (x : E) : par B v x ∈ Submodule.span ℚ (Set.range v) :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (sum_smul_mem_span v _)
    (Submodule.smul_mem _ _ (uOf_mem_span_rat v)))

/-- `Σ_k ⟨x, v_k⟩ = 23 ⟨x, u⟩`. -/
theorem sum_coord (B : BilinForm ℚ E) (v : V → E) (x : E) : ∑ k, B x (v k) = 23 * B x (uOf v) := by
  rw [uOf, map_smul, map_sum, smul_eq_mul]; ring

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

theorem five_smul_add {F : Type*} [AddCommGroup F] [Module ℚ F] (w : V → F) (m : V) :
    (5 : ℚ) • w m + (5 / 23 : ℚ) • ∑ k, w k = ∑ k, ((if k = m then 5 else 0) + 5 / 23 : ℚ) • w k := by
  simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, ← smul_sum]

/-- A **configuration in a space**: vectors `v k` of a rational space with a symmetric positive definite form
`B`, indexed by the vertices of a strongly regular graph with parameters `(69, 20, 7, 5)`, with the Gram matrix
`3I + A + J`. -/
structure SpaceConfig (B : BilinForm ℚ E) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V → E) : Prop where
  srg : Γ.IsSRGWith 69 20 7 5
  symm : B.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < B x x
  gramMatrix : ∀ k l, B (v k) (v l) = (if k = l then 3 else 0) + Γ.adjMatrix ℚ k l + 1

/-- A configuration in a lattice of a positive definite space is a configuration in the space. -/
theorem SpaceConfig.of_isConfiguration {B : BilinForm ℚ E} {N : Submodule ℤ E} {v : V → E}
    (hc : IsConfiguration B N Γ v) (hsymm : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) : SpaceConfig B Γ v :=
  ⟨hc.1, hsymm, hpos, hc.2.2⟩

/-! ### The model -/

omit [Fintype V] in
theorem vertex_comm (k i : V) : vertex Γ k i = vertex Γ i k := by
  simp only [vertex, adj_symm i k]
  by_cases hik : i = k
  · subst hik; rfl
  · simp [hik, Ne.symm hik]

open Matrix in
/-- In the model: `Σ_k A_mk v_k = 5 v_m + (5/23) Σ_k v_k`. -/
theorem model_sum_adj (h : Γ.IsSRGWith 69 20 7 5) (m : V) :
    ∑ k, Γ.adjMatrix ℚ m k • vertex Γ k = (5 : ℚ) • vertex Γ m + (5 / 23 : ℚ) • ∑ k, vertex Γ k := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  have e1 : ∑ k, Γ.adjMatrix ℚ m k * vertex Γ k i = (Γ.adjMatrix ℚ *ᵥ vertex Γ i) m := by
    simp only [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun k _ => by rw [vertex_comm]
  have e2 : ∑ k, vertex Γ k i = tot (vertex Γ i) := by
    simp only [tot]
    exact sum_congr rfl fun k _ => vertex_comm k i
  rw [e1, e2, (mem_space Γ).1 (vertex_mem_space h i) m, tot_vertex h i, vertex_comm i m]

omit [DecidableEq V] in
theorem model_gram_one (h : Γ.IsSRGWith 69 20 7 5) : gram Γ (fun _ => (1 : ℚ)) = fun _ => 92 := by
  funext i
  rw [gram_apply, adj_const h, tot_const h]; norm_num

/-- The Gram matrix maps onto the space of the model. -/
theorem range_gram (h : Γ.IsSRGWith 69 20 7 5) : LinearMap.range (gram Γ) = space Γ := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact gram_mem_space h a
  · intro y hy
    refine ⟨(1 / 8 : ℚ) • y - (7 * tot y / 4232 : ℚ) • fun _ => (1 : ℚ), ?_⟩
    rw [map_sub, map_smul, map_smul, gram_of_mem Γ hy, model_gram_one h]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

namespace SpaceConfig

variable {B : BilinForm ℚ E} {v : V → E}

theorem comm (H : SpaceConfig B Γ v) (x y : E) : B x y = B y x := H.symm.eq x y

theorem self_nonneg (H : SpaceConfig B Γ v) (x : E) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (H.pos x hx).le

/-- **Cauchy–Schwarz**: `⟨x, y⟩² ≤ |x|² |y|²`. -/
theorem sq_le (H : SpaceConfig B Γ v) (x y : E) : B x y ^ 2 ≤ B x x * B y y := by
  by_cases hy : y = 0
  · simp [hy]
  have ha := H.pos y hy
  have h0 := H.self_nonneg (B y y • x - B x y • y)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h0
  rw [H.comm y x] at h0
  nlinarith

theorem vertex_self (H : SpaceConfig B Γ v) (k : V) : B (v k) (v k) = 4 := by
  rw [H.gramMatrix]; simp; norm_num

theorem coord_vertex (H : SpaceConfig B Γ v) (k : V) : coord B v (v k) = vertex Γ k := by
  funext j
  rw [coord_apply, H.gramMatrix, vertex, adj_symm j k]
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [hjk, Ne.symm hjk]

/-- `coord (Σ_k a_k v_k) = Σ_k a_k vertex_k`, the same combination in the model. -/
theorem coord_sum (H : SpaceConfig B Γ v) (a : V → ℚ) :
    coord B v (∑ k, a k • v k) = ∑ k, a k • vertex Γ k := by
  simp only [map_sum, map_smul, H.coord_vertex]

/-- A vector of the span of the vertices with all coordinates `0` is `0`. -/
theorem eq_zero_of_coord (H : SpaceConfig B Γ v) {x : E} (hx : x ∈ Submodule.span ℚ (Set.range v))
    (h0 : ∀ j, B x (v j) = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
  by_contra hne
  have hp := H.pos _ hne
  have e : B (∑ k, a k • v k) (∑ k, a k • v k) = ∑ k, a k * B (∑ l, a l • v l) (v k) := by
    rw [map_sum (B (∑ l, a l • v l))]
    simp only [map_smul, smul_eq_mul]
  rw [e] at hp
  simp only [h0, mul_zero, sum_const_zero] at hp
  exact lt_irrefl _ hp

/-- Two combinations of the vertices are equal if the same combinations of the model vertices are. -/
theorem sum_smul_eq_of_model (H : SpaceConfig B Γ v) {a b : V → ℚ}
    (hab : ∑ k, a k • vertex Γ k = ∑ k, b k • vertex Γ k) : ∑ k, a k • v k = ∑ k, b k • v k := by
  rw [← sub_eq_zero]
  apply H.eq_zero_of_coord (Submodule.sub_mem _ (sum_smul_mem_span v a) (sum_smul_mem_span v b))
  intro j
  have e := congrFun (H.coord_sum a) j
  have e' := congrFun (H.coord_sum b) j
  rw [coord_apply] at e e'
  rw [map_sub, LinearMap.sub_apply, e, e', hab, sub_self]

/-- **`Σ_k A_mk v_k = 5 v_m + (5/23) Σ_k v_k`.** -/
theorem sum_adj_smul (H : SpaceConfig B Γ v) (m : V) :
    ∑ k, Γ.adjMatrix ℚ m k • v k = (5 : ℚ) • v m + (5 / 23 : ℚ) • ∑ k, v k := by
  rw [five_smul_add v m]
  apply H.sum_smul_eq_of_model
  rw [model_sum_adj H.srg m, five_smul_add]

/-! ### The vector `u` (Lemma 3.1) -/

theorem sum_vertex_form (H : SpaceConfig B Γ v) (k : V) : ∑ l, B (v k) (v l) = 92 := by
  have e : ∑ l, B (v k) (v l) = tot (vertex Γ k) := by
    simp only [tot]
    exact sum_congr rfl fun l _ => by rw [← coord_apply, H.coord_vertex]
  rw [e, tot_vertex H.srg k]

theorem vertex_u (H : SpaceConfig B Γ v) (k : V) : B (v k) (uOf v) = 4 := by
  rw [uOf, map_smul, map_sum, smul_eq_mul, H.sum_vertex_form]; norm_num

theorem u_vertex (H : SpaceConfig B Γ v) (k : V) : B (uOf v) (v k) = 4 := by rw [H.comm, H.vertex_u]

theorem u_u (H : SpaceConfig B Γ v) : B (uOf v) (uOf v) = 12 := by
  have e : B (uOf v) (uOf v) = (23 : ℚ)⁻¹ * ∑ k, B (v k) (uOf v) := by
    change B ((23 : ℚ)⁻¹ • ∑ k, v k) (uOf v) = _
    rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, smul_eq_mul]
  rw [e]
  simp only [H.vertex_u, sum_const, card_univ, H.srg.card, nsmul_eq_mul]
  norm_num

/-- `Σ_k G_km v_k = 8 v_m + 28 u`: the identity `M = 8I + 7uuᵀ` on the vertex `v_m`. -/
theorem sum_gram_smul (H : SpaceConfig B Γ v) (m : V) :
    ∑ k, B (v k) (v m) • v k = (8 : ℚ) • v m + (28 : ℚ) • uOf v := by
  have e1 : ∑ k, B (v k) (v m) • v k =
      (3 : ℚ) • v m + ∑ k, Γ.adjMatrix ℚ m k • v k + ∑ k, v k := by
    simp only [H.gramMatrix, add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true,
      one_smul, adj_symm _ m]
  rw [e1, H.sum_adj_smul, sum_eq_uOf, smul_smul]
  module

/-- **Lemma 3.1**: `u` lies in the integer span of the vertices: `u = 14 (Σ_k G_km v_k − 8 v_m) − 17 Σ_k v_k`. -/
theorem u_mem_span (H : SpaceConfig B Γ v) : uOf v ∈ Submodule.span ℤ (Set.range v) := by
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, H.srg.card]; norm_num
  obtain ⟨m⟩ := hne
  set g : V → ℤ := fun k => (if k = m then 3 else 0) + (if Γ.Adj k m then 1 else 0) + 1 with hg
  have hgB : ∀ k, (g k : ℚ) = B (v k) (v m) := fun k => by
    rw [H.gramMatrix, SimpleGraph.adjMatrix_apply]; simp [hg]
  have e : uOf v = (14 : ℤ) • (∑ k, g k • v k - (8 : ℤ) • v m) - (17 : ℤ) • ∑ k, v k := by
    have e1 : ∑ k, g k • v k = ∑ k, B (v k) (v m) • v k :=
      sum_congr rfl fun k _ => by rw [← hgB, Int.cast_smul_eq_zsmul]
    rw [e1, H.sum_gram_smul, sum_eq_uOf]
    simp only [← Int.cast_smul_eq_zsmul ℚ]
    module
  rw [e]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)) ?_
  · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k, rfl⟩)

/-- A lattice containing the vertices contains `u`. -/
theorem u_mem (H : SpaceConfig B Γ v) {U : Submodule ℤ E} (hv : ∀ k, v k ∈ U) : uOf v ∈ U :=
  (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hv k)) H.u_mem_span

/-! ### The moments (Lemma 3.2) -/

/-- `Σ_k A_mk ⟨x, v_k⟩ = 5 ⟨x, v_m⟩ + 5 ⟨x, u⟩`. -/
theorem adj_coord (H : SpaceConfig B Γ v) (x : E) (m : V) :
    ∑ k, Γ.adjMatrix ℚ m k * B x (v k) = 5 * B x (v m) + 5 * B x (uOf v) := by
  have e := congrArg (B x) (H.sum_adj_smul m)
  simp only [map_sum, map_add, map_smul, smul_eq_mul] at e
  rw [e, sum_coord]; ring

/-- `⟨par x, v_j⟩ = ⟨x, v_j⟩`. -/
theorem form_par_vertex (H : SpaceConfig B Γ v) (x : E) (j : V) : B (par B v x) (v j) = B x (v j) := by
  rw [form_par, H.u_vertex]
  have e1 : ∀ k, B x (v k) * B (v k) (v j) =
      (if k = j then 3 * B x (v j) else 0) + Γ.adjMatrix ℚ j k * B x (v k) + B x (v k) := by
    intro k
    rw [H.gramMatrix, adj_symm k j]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp only [hkj, ite_false, zero_add, SimpleGraph.adjMatrix_apply]
      split_ifs <;> ring
  rw [sum_congr rfl fun k _ => e1 k, sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ j),
    H.adj_coord, sum_coord]
  ring

/-- `⟨par x, y⟩ = ⟨x, y⟩` for `y` in the span of the vertices. -/
theorem form_par_of_mem (H : SpaceConfig B Γ v) (x : E) {y : E} (hy : y ∈ Submodule.span ℚ (Set.range v)) :
    B (par B v x) y = B x y := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hy
  simp only [map_sum, map_smul, smul_eq_mul, H.form_par_vertex]

/-- `⟨par x, x⟩ ≤ |x|²`: `|x|² = |par x|² + |x − par x|²`. -/
theorem form_par_le (H : SpaceConfig B Γ v) (x : E) : B (par B v x) x ≤ B x x := by
  have h0 := H.self_nonneg (x - par B v x)
  have e : B x (par B v x) = B (par B v x) (par B v x) := (H.form_par_of_mem x (par_mem_span B v x)).symm
  simp only [map_sub, LinearMap.sub_apply] at h0
  rw [e, H.comm (par B v x) x, ← e] at h0
  rw [H.comm]
  linarith

/-- `Σ_k ⟨x, v_k⟩⟨y, v_k⟩ = 8 ⟨par x, y⟩ + 7 ⟨x, u⟩⟨y, u⟩`. -/
theorem moment (H : SpaceConfig B Γ v) (x y : E) :
    ∑ k, B x (v k) * B y (v k) = 8 * B (par B v x) y + 7 * B x (uOf v) * B y (uOf v) := by
  rw [form_par, H.comm (uOf v) y]
  have e : ∑ k, B x (v k) * B (v k) y = ∑ k, B x (v k) * B y (v k) :=
    sum_congr rfl fun k _ => by rw [H.comm (v k) y]
  rw [e]; ring

/-- **Lemma 3.2** for `y` in the span of the vertices: `Σ_k ⟨x, v_k⟩⟨y, v_k⟩ = 8 ⟨x, y⟩ + 7 ⟨x, u⟩⟨y, u⟩`. -/
theorem moment_of_mem (H : SpaceConfig B Γ v) (x : E) {y : E} (hy : y ∈ Submodule.span ℚ (Set.range v)) :
    ∑ k, B x (v k) * B y (v k) = 8 * B x y + 7 * B x (uOf v) * B y (uOf v) := by
  rw [H.moment, H.form_par_of_mem x hy]

/-- **Lemma 3.2** as an inequality for every `x`: `Σ_k ⟨x, v_k⟩² ≤ 8 |x|² + 7 ⟨x, u⟩²`. -/
theorem moment_le (H : SpaceConfig B Γ v) (x : E) : ∑ k, B x (v k) ^ 2 ≤ 8 * B x x + 7 * B x (uOf v) ^ 2 := by
  have e := H.moment x x
  simp only [← sq] at e
  rw [e]
  nlinarith [H.form_par_le x]

/-! ### The span of the vertices -/

/-- **The vertices span a space of dimension 24.**  The kernel of `a ↦ Σ_k a_k v_k` is the kernel of the Gram
matrix. -/
theorem finrank_span (H : SpaceConfig B Γ v) : finrank ℚ (Submodule.span ℚ (Set.range v)) = 24 := by
  set ψ := Fintype.linearCombination ℚ v with hψ
  have hψa : ∀ a, ψ a = ∑ k, a k • v k := fun a => Fintype.linearCombination_apply ℚ v a
  have hker : LinearMap.ker ψ = LinearMap.ker (gram Γ) := by
    ext a
    simp only [LinearMap.mem_ker, hψa]
    constructor
    · intro h0
      have e := H.coord_sum a
      rw [h0, map_zero, sum_smul_vertex] at e
      exact e.symm
    · intro h0
      apply H.eq_zero_of_coord (sum_smul_mem_span v a)
      intro j
      have e := congrFun (H.coord_sum a) j
      rw [coord_apply, sum_smul_vertex, h0] at e
      exact e
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 := LinearMap.finrank_range_add_finrank_ker (gram Γ)
  rw [Fintype.range_linearCombination] at h1
  rw [range_gram H.srg, finrank_space H.srg] at h2
  rw [hker] at h1
  omega

/-- In a space of dimension 24 the vertices span the space. -/
theorem span_eq_top (H : SpaceConfig B Γ v) (hE : finrank ℚ E = 24) : Submodule.span ℚ (Set.range v) = ⊤ := by
  have : FiniteDimensional ℚ E := Module.finite_of_finrank_eq_succ hE
  exact Submodule.eq_top_of_finrank_eq (H.finrank_span.trans hE.symm)

/-- In a space of dimension 25, the vectors orthogonal to a vector `t ≠ 0` orthogonal to all vertices are the
span of the vertices. -/
theorem mem_span_of_orth (H : SpaceConfig B Γ v) (hE : finrank ℚ E = 25) {t : E} (ht : t ≠ 0)
    (htv : ∀ k, B (v k) t = 0) {x : E} (hx : B x t = 0) : x ∈ Submodule.span ℚ (Set.range v) := by
  have : FiniteDimensional ℚ E := Module.finite_of_finrank_eq_succ hE
  set T := LinearMap.ker (B.flip t) with hT
  have hle : Submodule.span ℚ (Set.range v) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp [hT, htv k]
  have hne : T ≠ ⊤ := by
    intro htop
    have : t ∈ T := htop ▸ Submodule.mem_top
    simp only [hT, LinearMap.mem_ker] at this
    exact (H.pos t ht).ne' this
  have hlt := Submodule.finrank_lt hne
  rw [hE] at hlt
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [H.finrank_span]; omega)
  rw [heq]
  simpa [hT] using hx

end SpaceConfig

end KovalSRG69.Det8
