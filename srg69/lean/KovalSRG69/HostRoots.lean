import KovalSRG69.Space

/-!
# Roots of a host lattice

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Lemma 4.5.

A *host* is an integral lattice `N` that contains the vertex vectors (and with them `u`, `u_mem_lattice`).  Every
vector of a host has integer inner products with the vertex vectors, so it lies in the dual lattice `L_X^#` of the
vertex lattice (`dual`).  We prove the lemma for every vector `r` of norm 2 of the dual lattice (`dual_root`):
`h = ⟨r, u⟩ ∈ {0, ±1}`; if `h = 0`, every `⟨r, v_i⟩ ∈ {0, ±1}`; if `h = ±1`, every `⟨r, v_i⟩ ∈ {0, h}`.  The
statement for hosts follows (`host_root`).

The proof follows Kovaľ.  With `c_i = ⟨r, v_i⟩` and `k = ⟨r, u⟩`, the moment identities give `Σc = 23k` and
`Σc² = 16 + 7k²`, and Cauchy–Schwarz gives `c_i² ≤ 8` and `k² ≤ 24` (`root_data`).  The sums
`Σ (c_i − a)(c_i − a − 1) ≥ 0` exclude `k = ±2, ±4` and settle `k = ±1` (`root_int_core`).  The cases `k = ±3`
(`form_u_ne_three`) and the coordinates `±2` when `k = 0` (`coords_of_form_u_zero`) are excluded by the roots
`r ± v_i`, which pair `7` or `4` with `u`.
-/

namespace KovalSRG69

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The integers of a root `r` of the dual lattice: `c_i = ⟨r, v_i⟩` and `k = ⟨r, u⟩` satisfy `Σc = 23k` and
`Σc² = 16 + 7k²` (Lemma 3.2), and by Cauchy–Schwarz `c_i² ≤ |r|²|v_i|² = 8` and `k² ≤ |r|²|u|² = 24`. -/
theorem root_data (h : Γ.IsSRGWith 69 20 7 5) {r : V → ℚ} (hr : r ∈ dual Γ) (h2 : form r r = 2) :
    ∃ (c : V → ℤ) (k : ℤ), (∀ i, (c i : ℚ) = r i) ∧ (k : ℚ) = form r u ∧ ∑ i, c i = 23 * k ∧
      ∑ i, c i ^ 2 = 16 + 7 * k ^ 2 ∧ (∀ i, c i ^ 2 ≤ 8) ∧ k ^ 2 ≤ 24 := by
  choose c hc using hr.2
  obtain ⟨k, hk, htot⟩ := exists_h h hr
  refine ⟨c, k, hc, hk, ?_, ?_, ?_, ?_⟩
  · have : ((∑ i, c i : ℤ) : ℚ) = ((23 * k : ℤ) : ℚ) := by
      push_cast
      rw [← htot, tot]
      exact sum_congr rfl fun i _ => hc i
    exact_mod_cast this
  · have e : r ⬝ᵥ r = ((∑ i, c i ^ 2 : ℤ) : ℚ) := by
      push_cast
      simp only [dotProduct, ← hc, sq]
    have hsq := moment_sq h r
    rw [h2, ← hk, e] at hsq
    have : ((∑ i, c i ^ 2 : ℤ) : ℚ) = ((16 + 7 * k ^ 2 : ℤ) : ℚ) := by push_cast at hsq ⊢; linarith
    exact_mod_cast this
  · intro i
    have h0 := form_self_nonneg h ((c i : ℚ) • r - (2 : ℚ) • vertex Γ i)
    rw [form_smul_sub_smul, h2, form_comm r, form_vertex h i hr.1, form_vertex_self h, ← hc i] at h0
    have : ((c i ^ 2 : ℤ) : ℚ) ≤ ((8 : ℤ) : ℚ) := by push_cast; nlinarith
    exact_mod_cast this
  · have h0 := form_self_nonneg h ((k : ℚ) • r - (2 : ℚ) • u)
    rw [form_smul_sub_smul, h2, ← hk, form_u_u h] at h0
    have : ((k ^ 2 : ℤ) : ℚ) ≤ ((24 : ℤ) : ℚ) := by push_cast; nlinarith
    exact_mod_cast this

omit [DecidableEq V] in
/-- The integer part of Lemma 4.5: if `Σc = 23k` and `Σc² = 16 + 7k²` over 69 integers `c_i`, then `k ≠ ±2, ±4`,
and `k = ±1` forces every `c_i ∈ {0, k}`.  (The sums `Σ (c_i − a)(c_i − a − 1)` are nonnegative.) -/
theorem root_int_core {c : V → ℤ} {k : ℤ} (hcard : Fintype.card V = 69) (hsum : ∑ i, c i = 23 * k)
    (hsq : ∑ i, c i ^ 2 = 16 + 7 * k ^ 2) :
    k ≠ 2 ∧ k ≠ -2 ∧ k ≠ 4 ∧ k ≠ -4 ∧ (k = 1 → ∀ i, c i = 0 ∨ c i = 1) ∧
      (k = -1 → ∀ i, c i = 0 ∨ c i = -1) := by
  have key : ∀ a : ℤ, ∑ i, (c i - a) * (c i - (a + 1)) =
      16 + 7 * k ^ 2 - (2 * a + 1) * (23 * k) + 69 * (a * (a + 1)) := by
    intro a
    have e : ∀ i, (c i - a) * (c i - (a + 1)) = c i ^ 2 - (2 * a + 1) * c i + a * (a + 1) := fun i => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, hcard, hsq, hsum,
      nsmul_eq_mul]
    push_cast; ring
  have cons : ∀ z a : ℤ, 0 ≤ (z - a) * (z - (a + 1)) := by
    intro z a
    rcases le_or_gt z a with h1 | h1 <;> nlinarith
  have nonneg : ∀ a, 0 ≤ ∑ i, (c i - a) * (c i - (a + 1)) := fun a => sum_nonneg fun i _ => cons (c i) a
  have zero : ∀ a, ∑ i, (c i - a) * (c i - (a + 1)) = 0 → ∀ i, c i = a ∨ c i = a + 1 := by
    intro a hz i
    have := (sum_eq_zero_iff_of_nonneg fun j _ => cons (c j) a).1 hz i (mem_univ _)
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; have := nonneg 0; rw [key] at this; norm_num at this
  · rintro rfl; have := nonneg (-1); rw [key] at this; norm_num at this
  · rintro rfl; have := nonneg 1; rw [key] at this; norm_num at this
  · rintro rfl; have := nonneg (-2); rw [key] at this; norm_num at this
  · rintro rfl i
    rcases zero 0 (by rw [key]; norm_num) i with e | e
    · left; exact e
    · right; simpa using e
  · rintro rfl i
    rcases zero (-1) (by rw [key]; norm_num) i with e | e
    · right; exact e
    · left; simpa using e

/-- The pairing `⟨r, u⟩` of a root `r` of the dual lattice is `0`, `±1` or `±3`, and the pairings with the vertex
vectors are as in Lemma 4.5 when it is `±1`. -/
theorem root_cases (h : Γ.IsSRGWith 69 20 7 5) {r : V → ℚ} (hr : r ∈ dual Γ) (h2 : form r r = 2) :
    (form r u = 0 ∨ form r u = 1 ∨ form r u = -1 ∨ form r u = 3 ∨ form r u = -3) ∧
      (form r u = 1 → ∀ i, r i = 0 ∨ r i = 1) ∧ (form r u = -1 → ∀ i, r i = 0 ∨ r i = -1) := by
  obtain ⟨c, k, hc, hk, hsum, hsq, -, hk24⟩ := root_data h hr h2
  obtain ⟨n2, nm2, n4, nm4, h1, hm1⟩ := root_int_core h.card hsum hsq
  have hk4 : k ≤ 4 := by nlinarith
  have hkm4 : -4 ≤ k := by nlinarith
  rw [← hk]
  refine ⟨?_, fun e i => ?_, fun e i => ?_⟩
  · have : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 3 ∨ k = -3 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rcases h1 (by exact_mod_cast e) i with e' | e'
    · left; rw [← hc i, e']; norm_num
    · right; rw [← hc i, e']; norm_num
  · rcases hm1 (by exact_mod_cast e) i with e' | e'
    · left; rw [← hc i, e']; norm_num
    · right; rw [← hc i, e']; norm_num

/-- A root of the dual lattice does not pair `3` with `u`.  Otherwise no coordinate is `−2` (else `r + v_i` would be
a root pairing `7` with `u`), so some coordinate is `2` (else all would be `1`, against `Σc² = 79`), and then
`v_i − r` is a root pairing `1` with `u` and `2` with `v_i`. -/
theorem form_u_ne_three (h : Γ.IsSRGWith 69 20 7 5) {r : V → ℚ} (hr : r ∈ dual Γ) (h2 : form r r = 2) :
    form r u ≠ 3 := by
  intro h3
  obtain ⟨c, k, hc, hk, hsum, hsq, hc8, -⟩ := root_data h hr h2
  have hk3 : k = 3 := by exact_mod_cast hk.trans h3
  subst hk3
  have hno : ∀ i, c i ≠ -2 := by
    intro i hi
    have hy : r + vertex Γ i ∈ dual Γ := (dual Γ).add_mem hr (lattice_le_dual h (vertex_mem_lattice Γ i))
    have hy2 : form (r + vertex Γ i) (r + vertex Γ i) = 2 := by
      rw [form_add_self, h2, form_comm r, form_vertex h i hr.1, form_vertex_self h, ← hc i, hi]; norm_num
    obtain ⟨-, k', -, hk', -, -, -, hk'24⟩ := root_data h hy hy2
    have e : (k' : ℚ) = 7 := by
      rw [hk', map_add, LinearMap.add_apply, h3, form_vertex_u h]; norm_num
    have : k' = 7 := by exact_mod_cast e
    rw [this] at hk'24; norm_num at hk'24
  have hex : ∃ i, c i = 2 := by
    by_contra hne
    simp only [not_exists] at hne
    have hle : ∀ i, c i ≤ 1 := by
      intro i
      have : c i ≤ 2 := by nlinarith [hc8 i]
      have := hne i
      omega
    have hs : ∑ i, (1 - c i) = 0 := by
      rw [sum_sub_distrib, hsum]; simp [h.card]
    have hall : ∀ i, c i = 1 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hle j)).1 hs i (mem_univ _)
      linarith
    have : ∑ i, c i ^ 2 = 69 := by simp [hall, h.card]
    rw [hsq] at this; norm_num at this
  obtain ⟨i, hi⟩ := hex
  have hy : vertex Γ i - r ∈ dual Γ := (dual Γ).sub_mem (lattice_le_dual h (vertex_mem_lattice Γ i)) hr
  have hy2 : form (vertex Γ i - r) (vertex Γ i - r) = 2 := by
    rw [form_sub_self, form_vertex_self h, form_vertex h i hr.1, ← hc i, hi, h2]; norm_num
  have hyu : form (vertex Γ i - r) u = 1 := by
    rw [map_sub, LinearMap.sub_apply, form_vertex_u h, h3]; norm_num
  have hvi : vertex Γ i i = 4 := by simp [vertex]; norm_num
  have := (root_cases h hy hy2).2.1 hyu i
  rw [Pi.sub_apply, hvi, ← hc i, hi] at this
  norm_num at this

/-- If a root of the dual lattice is orthogonal to `u`, its coordinates are `0, ±1`: a coordinate `±2` would make
`v_i ∓ r` a root pairing `4` with `u`. -/
theorem coords_of_form_u_zero (h : Γ.IsSRGWith 69 20 7 5) {r : V → ℚ} (hr : r ∈ dual Γ) (h2 : form r r = 2)
    (h0 : form r u = 0) : ∀ i, r i = -1 ∨ r i = 0 ∨ r i = 1 := by
  obtain ⟨c, k, hc, -, -, -, hc8, -⟩ := root_data h hr h2
  intro i
  have hlo : -2 ≤ c i := by nlinarith [hc8 i]
  have hhi : c i ≤ 2 := by nlinarith [hc8 i]
  have hv : vertex Γ i ∈ dual Γ := lattice_le_dual h (vertex_mem_lattice Γ i)
  have hn2 : c i ≠ 2 := by
    intro hi
    have hy2 : form (vertex Γ i - r) (vertex Γ i - r) = 2 := by
      rw [form_sub_self, form_vertex_self h, form_vertex h i hr.1, ← hc i, hi, h2]; norm_num
    have hyu : form (vertex Γ i - r) u = 4 := by
      rw [map_sub, LinearMap.sub_apply, form_vertex_u h, h0]; norm_num
    rcases (root_cases h ((dual Γ).sub_mem hv hr) hy2).1 with e | e | e | e | e <;> rw [hyu] at e <;>
      norm_num at e
  have hnm2 : c i ≠ -2 := by
    intro hi
    have hy2 : form (vertex Γ i + r) (vertex Γ i + r) = 2 := by
      rw [form_add_self, form_vertex_self h, form_vertex h i hr.1, ← hc i, hi, h2]; norm_num
    have hyu : form (vertex Γ i + r) u = 4 := by
      rw [map_add, LinearMap.add_apply, form_vertex_u h, h0]; norm_num
    rcases (root_cases h ((dual Γ).add_mem hv hr) hy2).1 with e | e | e | e | e <;> rw [hyu] at e <;>
      norm_num at e
  have : c i = -1 ∨ c i = 0 ∨ c i = 1 := by omega
  rcases this with e | e | e
  · left; rw [← hc i, e]; norm_num
  · right; left; rw [← hc i, e]; norm_num
  · right; right; rw [← hc i, e]; norm_num

/-- **Roots of the dual lattice** (Lemma 4.5 for `L_X^#`). -/
theorem dual_root (h : Γ.IsSRGWith 69 20 7 5) {r : V → ℚ} (hr : r ∈ dual Γ) (h2 : form r r = 2) :
    (form r u = 0 ∧ ∀ i, r i = -1 ∨ r i = 0 ∨ r i = 1) ∨
      (form r u = 1 ∧ ∀ i, r i = 0 ∨ r i = 1) ∨ (form r u = -1 ∧ ∀ i, r i = 0 ∨ r i = -1) := by
  obtain ⟨hcases, h1, hm1⟩ := root_cases h hr h2
  have hnm3 : form r u ≠ -3 := by
    intro e
    have hneg2 : form (-r) (-r) = 2 := by simp [h2]
    apply form_u_ne_three h ((dual Γ).neg_mem hr) hneg2
    rw [map_neg, LinearMap.neg_apply, e]; norm_num
  rcases hcases with e | e | e | e | e
  · exact Or.inl ⟨e, coords_of_form_u_zero h hr h2 e⟩
  · exact Or.inr (Or.inl ⟨e, h1 e⟩)
  · exact Or.inr (Or.inr ⟨e, hm1 e⟩)
  · exact absurd e (form_u_ne_three h hr h2)
  · exact absurd e hnm3

/-- **Lemma 4.5 (host roots).**  Let `N` be an integral lattice in the space that contains the vertex vectors, and
`r ∈ N` a root.  Then `h = ⟨r, u⟩ ∈ {0, ±1}`; if `h = 0`, every `⟨r, v_i⟩ ∈ {0, ±1}`; if `h = ±1`, every
`⟨r, v_i⟩ ∈ {0, h}`. -/
theorem host_root (h : Γ.IsSRGWith 69 20 7 5) (N : Submodule ℤ (V → ℚ)) (hNS : ∀ x ∈ N, x ∈ space Γ)
    (hLN : lattice Γ ≤ N) (hint : ∀ x ∈ N, ∀ y ∈ N, ∃ z : ℤ, (z : ℚ) = form x y) {r : V → ℚ} (hr : r ∈ N)
    (h2 : form r r = 2) :
    (form r u = 0 ∧ ∀ i, form r (vertex Γ i) = -1 ∨ form r (vertex Γ i) = 0 ∨ form r (vertex Γ i) = 1) ∨
      (form r u = 1 ∧ ∀ i, form r (vertex Γ i) = 0 ∨ form r (vertex Γ i) = 1) ∨
      (form r u = -1 ∧ ∀ i, form r (vertex Γ i) = 0 ∨ form r (vertex Γ i) = -1) := by
  have hcoord : ∀ i, form r (vertex Γ i) = r i := fun i => by rw [form_comm, form_vertex h i (hNS r hr)]
  have hd : r ∈ dual Γ :=
    (mem_dual_iff h).2 ⟨hNS r hr, fun i => hint r hr _ (hLN (vertex_mem_lattice Γ i))⟩
  simp only [hcoord]
  exact dual_root h hd h2

end KovalSRG69
