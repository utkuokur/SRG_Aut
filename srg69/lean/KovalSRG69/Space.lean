import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The vertex lattice of a putative srg(69, 20, 7, 5)

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 3: Lemma 3.1 (`u_mem_lattice`,
`form_u_u`, `form_vertex_u`), Lemma 3.2 (`moment_sum`, `moment_sq`), Corollary 3.3
(`moment_bound`) and Lemma 3.4 (`eight_smul_mem_lattice`).

Let `A` be the adjacency matrix of a strongly regular graph `Γ` with parameters `(69, 20, 7, 5)`.  Kovaľ takes 69
vectors `v₁, …, v₆₉` of `ℝ²⁴` whose Gram matrix is `G = 3I + A + J`.  We use a model of these vectors that needs no
choice of vectors:

* the space `space Γ` of the vectors `x : V → ℚ` with `A x = 5x + (5/23)(Σx)·1`: the eigenspace of `A` for the
  eigenvalue `5` together with the all-ones vector;
* the vertex vector `vertex Γ k`, the column `k` of `G` (`vertex_mem_space`);
* the bilinear form `form x y = x·y/8 − 7(Σx)(Σy)/4232` on `ℚ^V`.

Then `form (vertex Γ k) (vertex Γ l) = G k l` (`form_vertex_vertex`), and the coordinates of a vector of the space are
its inner products with the vertex vectors, `form (vertex Γ k) x = x k` (`form_vertex`).  So the dual `L_X^#` of the
vertex lattice `L_X` is the set of vectors of the space with integer coordinates (`dual`).
-/

namespace KovalSRG69

open Finset Matrix

variable {V : Type*} [Fintype V]

/-! ### The form -/

/-- The sum of the coordinates of a vector. -/
def tot (x : V → ℚ) : ℚ := ∑ i, x i

theorem tot_add (x y : V → ℚ) : tot (x + y) = tot x + tot y := by
  simp [tot, sum_add_distrib]

theorem tot_smul (c : ℚ) (x : V → ℚ) : tot (c • x) = c * tot x := by
  simp [tot, mul_sum]

theorem dotProduct_const (x : V → ℚ) (c : ℚ) : x ⬝ᵥ (fun _ => c) = c * tot x := by
  simp only [dotProduct, tot, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The bilinear form `x·y/8 − 7(Σx)(Σy)/4232`.  On the vertex vectors it is their Gram matrix `3I + A + J`
(`form_vertex_vertex`); on `ℚ^V` it is positive semidefinite (`form_self_nonneg`). -/
def form : (V → ℚ) →ₗ[ℚ] (V → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x ⬝ᵥ y / 8 - 7 * tot x * tot y / 4232)
    (fun x y z => by simp only [add_dotProduct, tot_add]; ring)
    (fun c x y => by simp only [smul_dotProduct, tot_smul, smul_eq_mul]; ring)
    (fun x y z => by simp only [dotProduct_add, tot_add]; ring)
    (fun c x y => by simp only [dotProduct_smul, tot_smul, smul_eq_mul]; ring)

theorem form_apply (x y : V → ℚ) : form x y = x ⬝ᵥ y / 8 - 7 * tot x * tot y / 4232 := rfl

theorem form_comm (x y : V → ℚ) : form x y = form y x := by
  rw [form_apply, form_apply, dotProduct_comm]; ring

theorem form_add_self (x y : V → ℚ) : form (x + y) (x + y) = form x x + 2 * form x y + form y y := by
  simp only [map_add, LinearMap.add_apply]; rw [form_comm y x]; ring

theorem form_sub_self (x y : V → ℚ) : form (x - y) (x - y) = form x x - 2 * form x y + form y y := by
  simp only [map_sub, LinearMap.sub_apply]; rw [form_comm y x]; ring

theorem form_smul_sub_smul (a b : ℚ) (x y : V → ℚ) :
    form (a • x - b • y) (a • x - b • y) = a ^ 2 * form x x - 2 * a * b * form x y + b ^ 2 * form y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [form_comm y x]; ring

/-- Kovaľ's vector `u = s/23`, where `s` is the sum of the vertex vectors: all coordinates are `4`. -/
def u : V → ℚ := fun _ => 4

omit [Fintype V] in
theorem u_eq : (u : V → ℚ) = fun _ => 4 := rfl

/-! ### The space, the vertex vectors and the two lattices -/

variable [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- The Gram matrix `G = 3I + A + J` of the vertex vectors, as a linear map. -/
def gram : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x i := 3 * x i + (Γ.adjMatrix ℚ *ᵥ x) i + tot x
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mulVec_add, tot_add]; ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, mulVec_smul, tot_smul, smul_eq_mul, RingHom.id_apply]; ring

omit [DecidableEq V] in
theorem gram_apply (x : V → ℚ) (i : V) : gram Γ x i = 3 * x i + (Γ.adjMatrix ℚ *ᵥ x) i + tot x := rfl

omit [DecidableEq V] in
theorem gram_eq (x : V → ℚ) : gram Γ x = (3 : ℚ) • x + Γ.adjMatrix ℚ *ᵥ x + fun _ => tot x := by
  funext i; simp [gram_apply]

/-- The vertex vector `v_k`: the column `k` of `G = 3I + A + J`. -/
def vertex (k : V) : V → ℚ := fun i => (if i = k then 3 else 0) + Γ.adjMatrix ℚ i k + 1

theorem vertex_eq_gram (k : V) : vertex Γ k = gram Γ (Pi.single k 1) := by
  funext i
  simp [vertex, gram_apply, tot, Pi.single_apply]

/-- `G a = Σ_k a_k v_k`: the vector with coefficients `a` in the vertex vectors. -/
theorem sum_smul_vertex (a : V → ℚ) : ∑ k, a k • vertex Γ k = gram Γ a := by
  funext i
  rw [Finset.sum_apply, gram_apply]
  simp only [Pi.smul_apply, smul_eq_mul, vertex, mul_add, sum_add_distrib, mul_ite, mul_zero, mul_one, sum_ite_eq,
    mem_univ, ite_true, mulVec, dotProduct, tot]
  have : ∑ k, a k * Γ.adjMatrix ℚ i k = ∑ k, Γ.adjMatrix ℚ i k * a k := sum_congr rfl fun k _ => mul_comm _ _
  rw [this]; ring

omit [Fintype V] in
/-- The vertices have integer coordinates. -/
theorem vertex_int (k i : V) : ∃ z : ℤ, (z : ℚ) = vertex Γ k i :=
  ⟨(if i = k then 3 else 0) + (if Γ.Adj i k then 1 else 0) + 1, by simp [vertex, SimpleGraph.adjMatrix_apply]⟩

/-- The space of the vertex vectors (`vertex_mem_space`): `A x = 5x + (5/23)(Σx)·1`. -/
def space : Submodule ℚ (V → ℚ) where
  carrier := {x | ∀ i, (Γ.adjMatrix ℚ *ᵥ x) i = 5 * x i + 5 / 23 * tot x}
  add_mem' {x y} hx hy i := by
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [mulVec_add, Pi.add_apply, hx i, hy i, tot_add]; ring
  zero_mem' i := by simp [tot]
  smul_mem' c x hx i := by
    simp only [Set.mem_ofPred_eq] at hx
    simp only [mulVec_smul, Pi.smul_apply, hx i, tot_smul, smul_eq_mul]; ring

omit [DecidableEq V] in
theorem mem_space {x : V → ℚ} : x ∈ space Γ ↔ ∀ i, (Γ.adjMatrix ℚ *ᵥ x) i = 5 * x i + 5 / 23 * tot x :=
  Iff.rfl

omit [DecidableEq V] in
/-- On the space, `G x = 8x + (28/23)(Σx)·1`. -/
theorem gram_of_mem {y : V → ℚ} (hy : y ∈ space Γ) : gram Γ y = (8 : ℚ) • y + fun _ => 28 / 23 * tot y := by
  funext i
  rw [gram_apply, (mem_space Γ).1 hy i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The vertex lattice `L_X`: the integer span of the vertex vectors. -/
def lattice : Submodule ℤ (V → ℚ) := Submodule.span ℤ (Set.range (vertex Γ))

/-- The dual lattice `L_X^#`: the vectors of the space with integer coordinates.  They are the vectors of the space
whose inner products with all vertex vectors are integers (`form_vertex`). -/
def dual : Submodule ℤ (V → ℚ) where
  carrier := {x | x ∈ space Γ ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = x i}
  add_mem' {x y} hx hy := ⟨(space Γ).add_mem hx.1 hy.1, fun i => by
    obtain ⟨a, ha⟩ := hx.2 i
    obtain ⟨b, hb⟩ := hy.2 i
    exact ⟨a + b, by simp [← ha, ← hb]⟩⟩
  zero_mem' := ⟨(space Γ).zero_mem, fun _ => ⟨0, by simp⟩⟩
  smul_mem' c x hx := ⟨by rw [← Int.cast_smul_eq_zsmul ℚ]; exact (space Γ).smul_mem _ hx.1, fun i => by
    obtain ⟨a, ha⟩ := hx.2 i
    exact ⟨c * a, by simp [← ha]⟩⟩

omit [Fintype V] in
theorem vertex_mem_lattice (k : V) : vertex Γ k ∈ lattice Γ := Submodule.subset_span ⟨k, rfl⟩

/-- The vectors of the vertex lattice are the vectors `G c` with `c` an integer vector. -/
theorem mem_lattice_iff (x : V → ℚ) : x ∈ lattice Γ ↔ ∃ c : V → ℤ, gram Γ (fun k => (c k : ℚ)) = x := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, rfl⟩ <;> refine ⟨c, ?_⟩ <;>
    simp only [← sum_smul_vertex, Int.cast_smul_eq_zsmul]

/-- `G x` lies in the vertex lattice for every integer vector `x`. -/
theorem gram_mem_lattice {x : V → ℚ} (hx : ∀ i, ∃ z : ℤ, (z : ℚ) = x i) : gram Γ x ∈ lattice Γ := by
  choose z hz using hx
  have : x = fun k => (z k : ℚ) := funext fun k => (hz k).symm
  exact (mem_lattice_iff Γ _).2 ⟨z, by rw [this]⟩

/-! ### The strongly regular graph -/

section SRG

variable {Γ}

omit [DecidableEq V] in
theorem tot_const (h : Γ.IsSRGWith 69 20 7 5) (a : ℚ) : tot (fun _ : V => a) = 69 * a := by
  simp [tot, h.card]

omit [DecidableEq V] in
theorem adj_const (h : Γ.IsSRGWith 69 20 7 5) (a : ℚ) (i : V) : (Γ.adjMatrix ℚ *ᵥ fun _ => a) i = 20 * a := by
  have := Γ.adjMatrix_mulVec_const_apply_of_regular (α := ℚ) (a := a) h.regular (v := i)
  simpa using this

omit [DecidableEq V] in
theorem tot_adj (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : tot (Γ.adjMatrix ℚ *ᵥ x) = 20 * tot x := by
  have h1 : tot (Γ.adjMatrix ℚ *ᵥ x) = (fun _ => (1 : ℚ)) ⬝ᵥ (Γ.adjMatrix ℚ *ᵥ x) := by
    simp [tot, dotProduct]
  have h2 : (Γ.adjMatrix ℚ *ᵥ fun _ => (1 : ℚ)) = fun _ => 20 := by
    funext i; rw [adj_const h]; norm_num
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix, h2, dotProduct_comm,
    dotProduct_const]

omit [Fintype V] in
/-- The entries of the adjacency matrix of the complement: `J − I − A`. -/
theorem compl_adjMatrix_apply (i j : V) :
    Γᶜ.adjMatrix ℚ i j = 1 - (if i = j then 1 else 0) - Γ.adjMatrix ℚ i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases ha : Γ.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hij, ha]

/-- `A² = 15I + 2A + 5J`, applied to a vector. -/
theorem adj_adj (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) (i : V) :
    (Γ.adjMatrix ℚ *ᵥ (Γ.adjMatrix ℚ *ᵥ x)) i = 15 * x i + 2 * (Γ.adjMatrix ℚ *ᵥ x) i + 5 * tot x := by
  have hA : ∀ j, (Γ.adjMatrix ℚ ^ 2) i j = 15 * (if i = j then 1 else 0) + 2 * Γ.adjMatrix ℚ i j + 5 := by
    intro j
    rw [h.matrix_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    simp only [Matrix.one_apply, compl_adjMatrix_apply, nsmul_eq_mul]
    push_cast; ring
  rw [mulVec_mulVec, ← sq]
  simp only [mulVec, dotProduct, hA, tot, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq V] in
theorem tot_gram (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : tot (gram Γ x) = 92 * tot x := by
  rw [gram_eq, tot_add, tot_add, tot_smul, tot_adj h, tot_const h]; ring

/-- The space contains `G x` for every `x`; in particular every vertex vector (`vertex_mem_space`). -/
theorem gram_mem_space (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : gram Γ x ∈ space Γ := by
  rw [mem_space]
  intro i
  rw [tot_gram h, gram_apply]
  conv_lhs => rw [gram_eq]
  rw [mulVec_add, mulVec_add, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adj_adj h, adj_const h]
  ring

theorem vertex_mem_space (h : Γ.IsSRGWith 69 20 7 5) (k : V) : vertex Γ k ∈ space Γ := by
  rw [vertex_eq_gram]; exact gram_mem_space h _

theorem tot_vertex (h : Γ.IsSRGWith 69 20 7 5) (k : V) : tot (vertex Γ k) = 92 := by
  rw [vertex_eq_gram, tot_gram h]; simp [tot]

omit [DecidableEq V] in
/-- `G` is symmetric. -/
theorem gram_dotProduct (a y : V → ℚ) : gram Γ a ⬝ᵥ y = a ⬝ᵥ gram Γ y := by
  have h1 : (Γ.adjMatrix ℚ *ᵥ a) ⬝ᵥ y = a ⬝ᵥ (Γ.adjMatrix ℚ *ᵥ y) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix, dotProduct_comm]
  rw [gram_eq, gram_eq]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, dotProduct_const]
  rw [dotProduct_comm (fun _ => tot a), dotProduct_const]; ring

omit [DecidableEq V] in
/-- **The coordinates are the inner products**: `⟨G a, y⟩ = a·y` for `y` in the space. -/
theorem form_gram (h : Γ.IsSRGWith 69 20 7 5) (a : V → ℚ) {y : V → ℚ} (hy : y ∈ space Γ) :
    form (gram Γ a) y = a ⬝ᵥ y := by
  rw [form_apply, gram_dotProduct, tot_gram h, gram_of_mem Γ hy, dotProduct_add, dotProduct_smul,
    dotProduct_const, smul_eq_mul]
  ring

/-- `⟨v_k, y⟩ = y_k` for `y` in the space. -/
theorem form_vertex (h : Γ.IsSRGWith 69 20 7 5) (k : V) {y : V → ℚ} (hy : y ∈ space Γ) :
    form (vertex Γ k) y = y k := by
  rw [vertex_eq_gram, form_gram h _ hy, single_dotProduct, one_mul]

/-- **The Gram matrix of the vertex vectors is `3I + A + J`.** -/
theorem form_vertex_vertex (h : Γ.IsSRGWith 69 20 7 5) (k l : V) :
    form (vertex Γ k) (vertex Γ l) = (if k = l then 3 else 0) + Γ.adjMatrix ℚ k l + 1 :=
  form_vertex h k (vertex_mem_space h l)

theorem form_vertex_self (h : Γ.IsSRGWith 69 20 7 5) (k : V) : form (vertex Γ k) (vertex Γ k) = 4 := by
  rw [form_vertex_vertex h]; simp; norm_num

/-! ### Lemma 3.1: the vector `u` -/

omit [DecidableEq V] in
theorem u_mem_space (h : Γ.IsSRGWith 69 20 7 5) : (u : V → ℚ) ∈ space Γ := by
  rw [mem_space]
  intro i
  rw [u_eq, adj_const h, tot_const h]; norm_num

omit [DecidableEq V] in
/-- `⟨x, u⟩ = (Σx)/23` for every `x`. -/
theorem form_u (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : form x u = tot x / 23 := by
  rw [form_apply, u_eq, dotProduct_const, tot_const h]; ring

omit [DecidableEq V] in
theorem form_u_u (h : Γ.IsSRGWith 69 20 7 5) : form (u : V → ℚ) u = 12 := by
  rw [form_u h, u_eq, tot_const h]; norm_num

theorem form_vertex_u (h : Γ.IsSRGWith 69 20 7 5) (k : V) : form (vertex Γ k) u = 4 :=
  form_vertex h k (u_mem_space h)

/-- **Lemma 3.1**: `u` lies in the vertex lattice.  Indeed `28u = Σ_k G_km v_k − 8 v_m` and `23u = Σ_k v_k`, and
`u = 14 · 28u − 17 · 23u`. -/
theorem u_mem_lattice (h : Γ.IsSRGWith 69 20 7 5) : (u : V → ℚ) ∈ lattice Γ := by
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, h.card]; norm_num
  obtain ⟨m⟩ := hne
  have h28 : (28 : ℤ) • (u : V → ℚ) = gram Γ (vertex Γ m) - (8 : ℤ) • vertex Γ m := by
    rw [gram_of_mem Γ (vertex_mem_space h m), tot_vertex h m]
    funext i
    simp [u]; norm_num
  have h23 : (23 : ℤ) • (u : V → ℚ) = gram Γ (fun _ => 1) := by
    funext i
    rw [gram_apply, adj_const h, tot_const h]
    simp [u]; norm_num
  have m28 : (28 : ℤ) • (u : V → ℚ) ∈ lattice Γ := by
    rw [h28]
    exact sub_mem (gram_mem_lattice Γ (vertex_int Γ m))
      (Submodule.smul_mem _ _ (vertex_mem_lattice Γ m))
  have m23 : (23 : ℤ) • (u : V → ℚ) ∈ lattice Γ := by
    rw [h23]; exact gram_mem_lattice Γ fun _ => ⟨1, by simp⟩
  have : (u : V → ℚ) = (14 : ℤ) • ((28 : ℤ) • u) - (17 : ℤ) • ((23 : ℤ) • u) := by
    funext i; simp [u]; norm_num
  rw [this]
  exact sub_mem (Submodule.smul_mem _ _ m28) (Submodule.smul_mem _ _ m23)

/-! ### The dual lattice -/

theorem lattice_le_dual (h : Γ.IsSRGWith 69 20 7 5) : lattice Γ ≤ dual Γ := by
  rw [lattice, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact ⟨vertex_mem_space h k, vertex_int Γ k⟩

/-- A vector of the space lies in the dual lattice if and only if its inner products with the vertex vectors are
integers. -/
theorem mem_dual_iff (h : Γ.IsSRGWith 69 20 7 5) {x : V → ℚ} :
    x ∈ dual Γ ↔ x ∈ space Γ ∧ ∀ k, ∃ z : ℤ, (z : ℚ) = form x (vertex Γ k) := by
  constructor
  · rintro ⟨hx, hz⟩
    exact ⟨hx, fun k => by rw [form_comm, form_vertex h k hx]; exact hz k⟩
  · rintro ⟨hx, hz⟩
    exact ⟨hx, fun k => by rw [← form_vertex h k hx, form_comm]; exact hz k⟩

/-- The pairing of the vertex lattice with its dual is integral. -/
theorem form_lattice_dual (h : Γ.IsSRGWith 69 20 7 5) {y x : V → ℚ} (hy : y ∈ lattice Γ) (hx : x ∈ dual Γ) :
    ∃ z : ℤ, (z : ℚ) = form y x := by
  obtain ⟨c, rfl⟩ := (mem_lattice_iff Γ y).1 hy
  rw [form_gram h _ hx.1]
  choose z hz using hx.2
  exact ⟨∑ i, c i * z i, by simp [dotProduct, hz]⟩

/-- **Lemma 3.2**, the integer `h`: for `x` in the dual lattice, `h = ⟨x, u⟩` is an integer, and `Σx = 23h`. -/
theorem exists_h (h : Γ.IsSRGWith 69 20 7 5) {x : V → ℚ} (hx : x ∈ dual Γ) :
    ∃ k : ℤ, (k : ℚ) = form x u ∧ tot x = 23 * k := by
  obtain ⟨z, hz⟩ := form_lattice_dual h (u_mem_lattice h) hx
  rw [form_comm] at hz
  refine ⟨z, hz, ?_⟩
  rw [hz, form_u h]; ring

/-- **Lemma 3.4**: `8 L_X^# ⊆ L_X`. -/
theorem eight_smul_mem_lattice (h : Γ.IsSRGWith 69 20 7 5) {x : V → ℚ} (hx : x ∈ dual Γ) :
    (8 : ℤ) • x ∈ lattice Γ := by
  obtain ⟨k, -, htot⟩ := exists_h h hx
  have e : (8 : ℤ) • x = gram Γ x - (7 * k) • (u : V → ℚ) := by
    rw [gram_of_mem Γ hx.1, htot]
    funext i
    simp [u]; ring
  rw [e]
  exact sub_mem (gram_mem_lattice Γ hx.2) (Submodule.smul_mem _ _ (u_mem_lattice h))

/-! ### Lemma 3.2 and Corollary 3.3: the moment identities -/

omit [DecidableEq V] in
/-- `Σ_i ⟨x, v_i⟩ = 23 ⟨x, u⟩`. -/
theorem moment_sum (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : tot x = 23 * form x u := by
  rw [form_u h]; ring

omit [DecidableEq V] in
/-- `Σ_i ⟨x, v_i⟩² = 8 |x|² + 7 ⟨x, u⟩²`. -/
theorem moment_sq (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : x ⬝ᵥ x = 8 * form x x + 7 * form x u ^ 2 := by
  rw [form_apply, form_u h]; ring

omit [DecidableEq V] in
/-- **Corollary 3.3**: `8|x|² + 7h² ≥ 23|h|` for `x` in the dual lattice, `h = ⟨x, u⟩`. -/
theorem moment_bound (h : Γ.IsSRGWith 69 20 7 5) {x : V → ℚ} (hx : x ∈ dual Γ) :
    23 * |form x u| ≤ 8 * form x x + 7 * form x u ^ 2 := by
  have hint : ∀ i, 0 ≤ x i * (x i - 1) ∧ 0 ≤ x i * (x i + 1) := by
    intro i
    obtain ⟨z, hz⟩ := hx.2 i
    rw [← hz]
    have h1 : (0 : ℤ) ≤ z * (z - 1) := by rcases le_or_gt z 0 with h0 | h0 <;> nlinarith
    have h2 : (0 : ℤ) ≤ z * (z + 1) := by rcases le_or_gt z (-1) with h0 | h0 <;> nlinarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have s1 : 0 ≤ x ⬝ᵥ x - tot x := by
    have := sum_nonneg fun i (_ : i ∈ univ) => (hint i).1
    simpa [dotProduct, tot, mul_sub, sum_sub_distrib] using this
  have s2 : 0 ≤ x ⬝ᵥ x + tot x := by
    have := sum_nonneg fun i (_ : i ∈ univ) => (hint i).2
    simpa [dotProduct, tot, mul_add, sum_add_distrib] using this
  rw [moment_sq h x, moment_sum h x] at s1 s2
  rcases abs_cases (form x u) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] <;> linarith

omit [DecidableEq V] in
/-- The form is positive semidefinite on `ℚ^V` (Cauchy–Schwarz: `(Σx)² ≤ 69 x·x`). -/
theorem form_self_nonneg (h : Γ.IsSRGWith 69 20 7 5) (x : V → ℚ) : 0 ≤ form x x := by
  have hcs : tot x * tot x ≤ 69 * (x ⬝ᵥ x) := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
    simpa [tot, dotProduct, card_univ, h.card, sq] using this
  rw [form_apply]
  nlinarith [mul_self_nonneg (tot x)]

end SRG

end KovalSRG69
