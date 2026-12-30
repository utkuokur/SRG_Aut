import KovalSRG69.Reduction
import KovalSRG69.HostRoots

/-!
# Niemeier lattices with roots, by Venkov's theorem

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 6 excludes the 23 Niemeier
lattices with roots by Niemeier's classification and 4,211 computed candidates for `u` (Kovaľ's §10.4 sketches a
shorter argument, also through the classification).  Here we use neither.  The input is **Venkov's theorem**: the
roots of an even unimodular lattice of rank 24 form a spherical 2-design,
`Σ_r ⟨r, x⟩² = (#roots/12) |x|²` (`VenkovRoots`; Venkov 1978, from the vanishing of the cusp forms of weight 14;
proved in `Venkov/Lattice.lean`, `venkovRoots`).

For `x = u` the left side is at most `#roots`, since every root pairs `0` or `±1` with `u` (Lemma 4.5), and the
right side is `#roots` (`|u|² = 12`).  So every root pairs `±1` with `u` (`root_pair_u`).  Then two roots `r ≠ ±s`
are orthogonal: `⟨r, s⟩ = ±1` would make `r ∓ s` a root pairing `0` or `±2` with `u` (`root_orth`).  By the
2-design property the roots span the space (`eq_zero_of_orth`).  So the roots pairing `1` with `u` form an orthogonal
frame `P` (24 vectors of norm 2), `u = ½ Σ_{r ∈ P} r`, and every vertex is `½ Σ_{r ∈ S_k} r` for an 8-subset `S_k`
of `P` (Lemma 4.5 again: a vertex pairs `0` or `1` with every `r ∈ P`).  The subsets `T` of `P` with `½ Σ_T r` in the
host form a doubly even self-dual binary code without words of weight 4 (the glue code, a Golay code), and the
`S_k` are 69 of its octads forming a regular intersecting family.  **Brouwer and Calderbank** proved that no such
family exists (`NoOctadFamily`; Graphs Combin. 2 (1986), 309–316: a regular intersecting family of octads has at
most 69 members, with equality only for a quasi-symmetric 2-(24, 8, 7) design, which does not exist).

This replaces Kovaľ's external input E4 (Niemeier's classification) and the computation of Table 4 by Venkov's
theorem; Brouwer–Calderbank (E3) is used by Kovaľ too.
-/

universe u

namespace KovalSRG69

open LinearMap (BilinForm)
open Finset IntegralLattices EvenExtension DiscriminantGroup DiscriminantQuadratic MaximalEvenEnlargement

/-! ### The two theorems which the argument uses -/

/-- **Venkov's theorem**: the roots of a Niemeier lattice form a spherical 2-design, `Σ_r ⟨r, x⟩² = (#roots/12) |x|²`.
Proved in `Venkov/Lattice.lean` (`Venkov.venkovRoots`). -/
def VenkovRoots : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] (B : BilinForm ℚ E) (N : Submodule ℤ E),
    EvenLattice24 B N → B.dualSubmodule N ≤ N → ∀ R : Finset E, (∀ r, r ∈ R ↔ r ∈ N ∧ B r r = 2) →
      ∀ x : E, ∑ r ∈ R, B r x ^ 2 = (R.card : ℚ) / 12 * B x x

/-- **Brouwer–Calderbank**, together with the uniqueness of the Golay code; `noOctadFamily_of_pb` (`Conditional.lean`)
proves it from the verdicts of CakePB on the 186 formulas `pbFormulas`.  Let `C` be a binary
linear code on the finite set `P` (a set of subsets of `P` containing `∅` and closed under symmetric differences)
which contains every subset of `P` meeting all words of `C` evenly, whose words have sizes divisible by 4, and which
has no word of size 4.  Then no 69 words `S_k` of size 8, indexed by the vertices of a strongly regular graph with
parameters `(69, 20, 7, 5)`, meet in 4 points for adjacent and in 2 points for nonadjacent vertices, with every point
of `P` in 23 of them and every pair of points in 7.  (The counts force `|P| = 24`; `C` is then a Golay code, the
`S_k` are octads forming a regular intersecting family of 69 octads, and Brouwer and Calderbank proved that no such
family exists.) -/
def NoOctadFamily : Prop :=
  ∀ (X : Type u) [DecidableEq X] (P : Finset X) (C : Set (Finset X)),
    (∀ T ∈ C, T ⊆ P) → ∅ ∈ C → (∀ T ∈ C, ∀ T' ∈ C, symmDiff T T' ∈ C) →
    (∀ T ⊆ P, (∀ T' ∈ C, Even (T ∩ T').card) → T ∈ C) → (∀ T ∈ C, 4 ∣ T.card ∧ T.card ≠ 4) →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj], Γ.IsSRGWith 69 20 7 5 →
    ∀ S : V → Finset X, (∀ k, S k ∈ C ∧ (S k).card = 8) →
      (∀ k l, k ≠ l → (S k ∩ S l).card = if Γ.Adj k l then 4 else 2) →
      (∀ x ∈ P, (univ.filter fun k => x ∈ S k).card = 23) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (univ.filter fun k => x ∈ S k ∧ y ∈ S k).card = 7) → False

/-! ### A unimodular host with roots -/

variable {V : Type u} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- `u` as a vector of the space. -/
def uIn (h : Γ.IsSRGWith 69 20 7 5) : space Γ := ⟨u, u_mem_space h⟩

/-- A unimodular host `N` of the vertex lattice with its set `R` of roots, which is not empty and satisfies
Venkov's identity. -/
structure RootHost (h : Γ.IsSRGWith 69 20 7 5) (N : Submodule ℤ (space Γ)) (R : Finset (space Γ)) : Prop where
  le : latticeIn h ≤ N
  integral : N ≤ (spaceForm Γ).dualSubmodule N
  even : EvenOn (spaceForm Γ) N
  unimodular : (spaceForm Γ).dualSubmodule N ≤ N
  mem_roots : ∀ r, r ∈ R ↔ r ∈ N ∧ spaceForm Γ r r = 2
  venkov : ∀ x, ∑ r ∈ R, spaceForm Γ r x ^ 2 = (R.card : ℚ) / 12 * spaceForm Γ x x
  nonempty : R.Nonempty

variable {h : Γ.IsSRGWith 69 20 7 5} {N : Submodule ℤ (space Γ)} {R : Finset (space Γ)}

theorem spaceForm_vertexIn (x : space Γ) (k : V) : spaceForm Γ x (vertexIn h k) = (x : V → ℚ) k := by
  rw [spaceForm_apply, form_comm]
  exact form_vertex h k x.2

omit [DecidableEq V] in
theorem spaceForm_uIn_self : spaceForm Γ (uIn h) (uIn h) = 12 := form_u_u h

omit [DecidableEq V] in
theorem spaceForm_comm (x y : space Γ) : spaceForm Γ x y = spaceForm Γ y x := form_comm _ _

namespace RootHost

theorem vertexIn_mem' (H : RootHost h N R) (k : V) : vertexIn h k ∈ N := H.le (vertexIn_mem h k)

theorem mem_dual (H : RootHost h N R) {x : space Γ} (hx : x ∈ N) : (x : V → ℚ) ∈ dual Γ :=
  (mem_dualIn h).1 fun y hy => H.integral hx y (H.le hy)

theorem int_of_mem (H : RootHost h N R) {x y : space Γ} (hx : x ∈ N) (hy : y ∈ N) :
    ∃ z : ℤ, (z : ℚ) = spaceForm Γ x y :=
  Submodule.mem_one.mp (H.integral hx y hy)

/-- Lemma 4.5 for the roots of the host. -/
theorem root_cases (H : RootHost h N R) {r : space Γ} (hr : r ∈ R) :
    (spaceForm Γ r (uIn h) = 0 ∧ ∀ k, (r : V → ℚ) k = -1 ∨ (r : V → ℚ) k = 0 ∨ (r : V → ℚ) k = 1) ∨
      (spaceForm Γ r (uIn h) = 1 ∧ ∀ k, (r : V → ℚ) k = 0 ∨ (r : V → ℚ) k = 1) ∨
      (spaceForm Γ r (uIn h) = -1 ∧ ∀ k, (r : V → ℚ) k = 0 ∨ (r : V → ℚ) k = -1) :=
  dual_root h (H.mem_dual ((H.mem_roots r).1 hr).1) ((H.mem_roots r).1 hr).2

/-- **Every root pairs `±1` with `u`**: by Venkov's identity for `x = u`, `Σ_r ⟨r, u⟩² = #roots`, while every
term is at most 1. -/
theorem root_pair_u (H : RootHost h N R) {r : space Γ} (hr : r ∈ R) :
    spaceForm Γ r (uIn h) = 1 ∨ spaceForm Γ r (uIn h) = -1 := by
  have hsq : ∀ s ∈ R, spaceForm Γ s (uIn h) ^ 2 ≤ 1 := by
    intro s hs
    rcases H.root_cases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  have hsum : ∑ s ∈ R, (1 - spaceForm Γ s (uIn h) ^ 2) = 0 := by
    rw [sum_sub_distrib, H.venkov, spaceForm_uIn_self, sum_const, nsmul_eq_mul, mul_one]
    ring
  have h0 := (sum_eq_zero_iff_of_nonneg fun s hs => sub_nonneg.2 (hsq s hs)).1 hsum r hr
  rcases H.root_cases hr with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at h0
    norm_num at h0
  · exact Or.inl e
  · exact Or.inr e

theorem neg_mem_roots (H : RootHost h N R) {r : space Γ} (hr : r ∈ R) : -r ∈ R := by
  obtain ⟨hN, h2⟩ := (H.mem_roots r).1 hr
  exact (H.mem_roots _).2 ⟨N.neg_mem hN, by simpa using h2⟩

/-- **Two roots `r ≠ ±s` are orthogonal.** -/
theorem root_orth (H : RootHost h N R) {r s : space Γ} (hr : r ∈ R) (hs : s ∈ R) (h1 : s ≠ r) (h2 : s ≠ -r) :
    spaceForm Γ r s = 0 := by
  obtain ⟨hrN, hr2⟩ := (H.mem_roots r).1 hr
  obtain ⟨hsN, hs2⟩ := (H.mem_roots s).1 hs
  obtain ⟨z, hz⟩ := H.int_of_mem hrN hsN
  have hsr : spaceForm Γ s r = spaceForm Γ r s := spaceForm_comm s r
  have hm : spaceForm Γ (r - s) (r - s) = 4 - 2 * z := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hr2, hs2, hsr, ← hz]
    ring
  have hp : spaceForm Γ (r + s) (r + s) = 4 + 2 * z := by
    simp only [map_add, LinearMap.add_apply]
    rw [hr2, hs2, hsr, ← hz]
    ring
  have hm0 : 0 < spaceForm Γ (r - s) (r - s) := spaceForm_pos h _ (sub_ne_zero.2 (Ne.symm h1))
  have hp0 : 0 < spaceForm Γ (r + s) (r + s) :=
    spaceForm_pos h _ fun e => h2 (by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact e)
  have hz1 : z ≤ 1 := by
    have : (z : ℚ) < 2 := by linarith
    exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this)
  have hz2 : -1 ≤ z := by
    have : (-2 : ℚ) < z := by linarith
    have : (-2 : ℤ) < z := by exact_mod_cast this
    omega
  have hu_r := H.root_pair_u hr
  have hu_s := H.root_pair_u hs
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl
  · have hrs : r + s ∈ R := (H.mem_roots _).2 ⟨N.add_mem hrN hsN, by rw [hp]; norm_num⟩
    have e := H.root_pair_u hrs
    simp only [map_add, LinearMap.add_apply] at e
    rcases hu_r with e1 | e1 <;> rcases hu_s with e2 | e2 <;> rcases e with e | e <;> linarith
  · rw [← hz]
    norm_num
  · have hrs : r - s ∈ R := (H.mem_roots _).2 ⟨N.sub_mem hrN hsN, by rw [hm]; norm_num⟩
    have e := H.root_pair_u hrs
    simp only [map_sub, LinearMap.sub_apply] at e
    rcases hu_r with e1 | e1 <;> rcases hu_s with e2 | e2 <;> rcases e with e | e <;> linarith

/-- **The roots span the space**: a vector orthogonal to all roots is zero, by Venkov's identity. -/
theorem eq_zero_of_orth (H : RootHost h N R) {x : space Γ} (hx : ∀ r ∈ R, spaceForm Γ r x = 0) : x = 0 := by
  have hv := H.venkov x
  rw [sum_eq_zero fun r hr => by rw [hx r hr]; ring] at hv
  have hc : (0 : ℚ) < R.card := by exact_mod_cast H.nonempty.card_pos
  by_contra hne
  have := spaceForm_pos h x hne
  have : 0 < (R.card : ℚ) / 12 * spaceForm Γ x x := by positivity
  linarith

end RootHost

/-! ### The frame -/

/-- The roots pairing `1` with `u`. -/
def posRoots (h : Γ.IsSRGWith 69 20 7 5) (R : Finset (space Γ)) : Finset (space Γ) :=
  R.filter fun r => spaceForm Γ r (uIn h) = 1

omit [DecidableEq V] in
theorem mem_posRoots {r : space Γ} : r ∈ posRoots h R ↔ r ∈ R ∧ spaceForm Γ r (uIn h) = 1 := mem_filter

/-- The vector `½ Σ_{r ∈ T} r`, for a set `T` of roots pairing `1` with `u`. -/
def half (h : Γ.IsSRGWith 69 20 7 5) (R T : Finset (space Γ)) : space Γ :=
  ∑ r ∈ posRoots h R, (if r ∈ T then (1 / 2 : ℚ) else 0) • r

/-- The vertex `k` pairs `1` with the roots of `block h R k` and `0` with the other roots of the frame. -/
def block (h : Γ.IsSRGWith 69 20 7 5) (R : Finset (space Γ)) (k : V) : Finset (space Γ) :=
  (posRoots h R).filter fun r => spaceForm Γ r (vertexIn h k) = 1

theorem block_subset (k : V) : block h R k ⊆ posRoots h R := filter_subset _ _

/-- The glue code: the subsets `T` of the frame with `½ Σ_T r` in the host. -/
def glue (h : Γ.IsSRGWith 69 20 7 5) (N : Submodule ℤ (space Γ)) (R : Finset (space Γ)) : Set (Finset (space Γ)) :=
  {T | T ⊆ posRoots h R ∧ half h R T ∈ N}

namespace RootHost

theorem posRoots_mem (H : RootHost h N R) {r : space Γ} (hr : r ∈ posRoots h R) : r ∈ N :=
  ((H.mem_roots r).1 (mem_posRoots.1 hr).1).1

theorem neg_mem_posRoots (H : RootHost h N R) {r : space Γ} (hr : r ∈ R) (hn : r ∉ posRoots h R) :
    -r ∈ posRoots h R := by
  rw [mem_posRoots] at hn ⊢
  refine ⟨H.neg_mem_roots hr, ?_⟩
  rcases H.root_pair_u hr with e | e
  · exact absurd ⟨hr, e⟩ hn
  · rw [map_neg, LinearMap.neg_apply, e, neg_neg]

/-- The roots pairing `1` with `u` are an orthogonal frame of vectors of norm 2. -/
theorem posRoots_form (H : RootHost h N R) {r s : space Γ} (hr : r ∈ posRoots h R) (hs : s ∈ posRoots h R) :
    spaceForm Γ r s = if r = s then 2 else 0 := by
  split_ifs with e
  · subst e
    exact ((H.mem_roots r).1 (mem_posRoots.1 hr).1).2
  · apply H.root_orth (mem_posRoots.1 hr).1 (mem_posRoots.1 hs).1 (Ne.symm e)
    intro hsr
    have h1 := (mem_posRoots.1 hs).2
    rw [hsr, map_neg, LinearMap.neg_apply, (mem_posRoots.1 hr).2] at h1
    norm_num at h1

theorem eq_zero_of_orth_pos (H : RootHost h N R) {x : space Γ}
    (hx : ∀ r ∈ posRoots h R, spaceForm Γ r x = 0) : x = 0 := by
  apply H.eq_zero_of_orth
  intro r hr
  by_cases hp : r ∈ posRoots h R
  · exact hx r hp
  · have h1 := hx (-r) (H.neg_mem_posRoots hr hp)
    rw [map_neg, LinearMap.neg_apply] at h1
    linarith

/-- Every vector is `½ Σ_{r ∈ P} ⟨r, x⟩ r`. -/
theorem expand (H : RootHost h N R) (x : space Γ) :
    x = ∑ r ∈ posRoots h R, (spaceForm Γ r x / 2) • r := by
  rw [← sub_eq_zero]
  apply H.eq_zero_of_orth_pos
  intro s hs
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  rw [sum_eq_single s (fun r hr hrs => by rw [H.posRoots_form hs hr, ite_eq_right (Ne.symm hrs)]; ring)
    (fun hn => absurd hs hn), H.posRoots_form hs hs, ite_eq_left rfl]
  ring

theorem form_half (H : RootHost h N R) {s : space Γ} (hs : s ∈ posRoots h R) (T : Finset (space Γ)) :
    spaceForm Γ s (half h R T) = if s ∈ T then 1 else 0 := by
  simp only [half, map_sum, map_smul, smul_eq_mul]
  rw [sum_eq_single s (fun r hr hrs => by rw [H.posRoots_form hs hr, ite_eq_right (Ne.symm hrs)]; ring)
    (fun hn => absurd hs hn), H.posRoots_form hs hs, ite_eq_left rfl]
  split_ifs <;> norm_num

/-- `⟨½ Σ_T r, ½ Σ_T' r⟩ = |T ∩ T'|/2`. -/
theorem form_half_half (H : RootHost h N R) {T : Finset (space Γ)} (hT : T ⊆ posRoots h R)
    (T' : Finset (space Γ)) : spaceForm Γ (half h R T) (half h R T') = ((T ∩ T').card : ℚ) / 2 := by
  have e : ∀ r ∈ posRoots h R, (if r ∈ T then (1 / 2 : ℚ) else 0) * spaceForm Γ r (half h R T') =
      if r ∈ T ∩ T' then (1 / 2 : ℚ) else 0 := by
    intro r hr
    rw [H.form_half hr]
    by_cases h1 : r ∈ T <;> by_cases h2 : r ∈ T' <;> simp [h1, h2]
  rw [half, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.mpr (inter_subset_left.trans hT), sum_const, nsmul_eq_mul]
  ring

/-- Lemma 4.5: a vertex pairs `0` or `1` with every root of the frame. -/
theorem form_vertex_pos (H : RootHost h N R) {r : space Γ} (hr : r ∈ posRoots h R) (k : V) :
    spaceForm Γ r (vertexIn h k) = if r ∈ block h R k then 1 else 0 := by
  have hc : (r : V → ℚ) k = 0 ∨ (r : V → ℚ) k = 1 := by
    rcases H.root_cases (mem_posRoots.1 hr).1 with ⟨e, -⟩ | ⟨-, hk⟩ | ⟨e, -⟩
    · rw [(mem_posRoots.1 hr).2] at e
      norm_num at e
    · exact hk k
    · rw [(mem_posRoots.1 hr).2] at e
      norm_num at e
  simp only [block, mem_filter, spaceForm_vertexIn]
  rcases hc with e | e <;> simp [e, hr]

/-- **The vertex `k` is `½ Σ` of the roots of `block h R k`.** -/
theorem vertexIn_eq_half (H : RootHost h N R) (k : V) : vertexIn h k = half h R (block h R k) := by
  conv_lhs => rw [H.expand (vertexIn h k)]
  apply sum_congr rfl
  intro r hr
  rw [H.form_vertex_pos hr]
  split_ifs <;> norm_num

/-- **`u = ½ Σ_{r ∈ P} r`.** -/
theorem uIn_eq_half (H : RootHost h N R) : uIn h = half h R (posRoots h R) := by
  conv_lhs => rw [H.expand (uIn h)]
  apply sum_congr rfl
  intro r hr
  rw [(mem_posRoots.1 hr).2, ite_eq_left hr]

theorem card_block (H : RootHost h N R) (k : V) : (block h R k).card = 8 := by
  have e := H.form_half_half (block_subset (h := h) (R := R) k) (block h R k)
  rw [← H.vertexIn_eq_half, inter_self, spaceForm_apply] at e
  simp only [vertexIn] at e
  rw [form_vertex_self h] at e
  have : ((block h R k).card : ℚ) = 8 := by linarith
  exact_mod_cast this

theorem card_block_inter (H : RootHost h N R) {k l : V} (hkl : k ≠ l) :
    (block h R k ∩ block h R l).card = if Γ.Adj k l then 4 else 2 := by
  have e := H.form_half_half (block_subset (h := h) (R := R) k) (block h R l)
  rw [← H.vertexIn_eq_half, ← H.vertexIn_eq_half, spaceForm_apply] at e
  simp only [vertexIn] at e
  rw [form_vertex_vertex h, ite_eq_right hkl, SimpleGraph.adjMatrix_apply] at e
  split_ifs at e ⊢ with ha
  · have : ((block h R k ∩ block h R l).card : ℚ) = 4 := by linarith
    exact_mod_cast this
  · have : ((block h R k ∩ block h R l).card : ℚ) = 2 := by linarith
    exact_mod_cast this

/-! ### The glue code -/

theorem block_mem_glue (H : RootHost h N R) (k : V) : block h R k ∈ glue h N R :=
  ⟨block_subset k, by rw [← H.vertexIn_eq_half]; exact H.vertexIn_mem' k⟩

omit [DecidableEq V] in
theorem empty_mem_glue : (∅ : Finset (space Γ)) ∈ glue h N R :=
  ⟨empty_subset _, by simp [half]⟩

theorem symmDiff_mem_glue (H : RootHost h N R) {T T' : Finset (space Γ)} (hT : T ∈ glue h N R)
    (hT' : T' ∈ glue h N R) : symmDiff T T' ∈ glue h N R := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases mem_symmDiff.1 hr with ⟨hr, -⟩ | ⟨hr, -⟩
    · exact hT.1 hr
    · exact hT'.1 hr
  · have e : half h R (symmDiff T T') =
        half h R T + half h R T' - ∑ r ∈ (posRoots h R).filter (fun r => r ∈ T ∧ r ∈ T'), r := by
      rw [sum_filter, half, half, half, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      by_cases h1 : r ∈ T <;> by_cases h2 : r ∈ T' <;> simp [h1, h2, mem_symmDiff]
      module
    rw [e]
    exact N.sub_mem (N.add_mem hT.2 hT'.2) (sum_mem fun r hr => H.posRoots_mem (mem_filter.1 hr).1)

/-- **The glue code contains every set meeting all its words evenly**, by unimodularity: for `y` in the host,
`2⟨½ Σ_T r, y⟩ = Σ_{r ∈ T} ⟨r, y⟩ ≡ |T ∩ T_y| (mod 2)`, where `T_y`, the roots pairing oddly with `y`, is a word. -/
theorem mem_glue_of_even (H : RootHost h N R) {T : Finset (space Γ)} (hT : T ⊆ posRoots h R)
    (hev : ∀ T' ∈ glue h N R, Even (T ∩ T').card) : T ∈ glue h N R := by
  refine ⟨hT, H.unimodular fun y hy => ?_⟩
  have hint : ∀ r ∈ posRoots h R, ∃ z : ℤ, (z : ℚ) = spaceForm Γ r y :=
    fun r hr => H.int_of_mem (H.posRoots_mem hr) hy
  choose! z hz using hint
  set Ty := (posRoots h R).filter fun r => z r % 2 = 1 with hTy_def
  have hTy : half h R Ty ∈ N := by
    have e : half h R Ty = y - ∑ r ∈ posRoots h R, ((z r / 2 : ℤ) : ℚ) • r := by
      conv_rhs => rw [H.expand y]
      rw [half, ← sum_sub_distrib]
      apply sum_congr rfl
      intro r hr
      rw [← hz r hr]
      rcases Int.emod_two_eq (z r) with hm | hm
      · rw [ite_eq_right (by simp [hTy_def, hm])]
        have : (z r : ℚ) = 2 * ((z r / 2 : ℤ) : ℚ) := by exact_mod_cast (by omega : z r = 2 * (z r / 2))
        rw [this]
        module
      · rw [ite_eq_left (by simp [hTy_def, hr, hm])]
        have : (z r : ℚ) = 2 * ((z r / 2 : ℤ) : ℚ) + 1 := by
          exact_mod_cast (by omega : z r = 2 * (z r / 2) + 1)
        rw [this]
        module
    rw [e]
    exact N.sub_mem hy (sum_mem fun r hr => by
      have e1 : ((z r / 2 : ℤ) : ℚ) • r = (z r / 2) • r := by ext i; simp
      rw [e1]
      exact N.smul_mem _ (H.posRoots_mem hr))
  obtain ⟨m, hm⟩ := hev Ty ⟨filter_subset _ _, hTy⟩
  have htwo : 2 * spaceForm Γ (half h R T) y = ∑ r ∈ T, (z r : ℚ) := by
    rw [half, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    have e : ∀ r ∈ posRoots h R, 2 * ((if r ∈ T then (1 / 2 : ℚ) else 0) * spaceForm Γ r y) =
        if r ∈ T then (z r : ℚ) else 0 := by
      intro r hr
      rw [← hz r hr]
      split_ifs <;> ring
    rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.mpr hT]
  have hparity : ∑ r ∈ T, z r = 2 * (∑ r ∈ T, z r / 2 + m) := by
    have e1 : ∀ r ∈ T, z r = 2 * (z r / 2) + if r ∈ Ty then 1 else 0 := by
      intro r hr
      rcases Int.emod_two_eq (z r) with hm' | hm'
      · rw [ite_eq_right (by simp [hTy_def, hm'])]
        omega
      · rw [ite_eq_left (by simp [hTy_def, hT hr, hm'])]
        omega
    rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hm]
    push_cast
    ring
  refine Submodule.mem_one.mpr ⟨∑ r ∈ T, z r / 2 + m, ?_⟩
  have hq : ((∑ r ∈ T, z r : ℤ) : ℚ) = 2 * ((∑ r ∈ T, z r / 2 + m : ℤ) : ℚ) := by exact_mod_cast hparity
  push_cast at hq ⊢
  change _ = spaceForm Γ (half h R T) y
  linear_combination (-1 / 2 : ℚ) * htwo + (-1 / 2 : ℚ) * hq

/-- **The words of the glue code have sizes divisible by 4** (the host is even) **and none has size 4** (it
would give a root `½ Σ_T r` pairing `2` with `u`). -/
theorem glue_card (H : RootHost h N R) {T : Finset (space Γ)} (hT : T ∈ glue h N R) :
    4 ∣ T.card ∧ T.card ≠ 4 := by
  obtain ⟨hsub, hmem⟩ := hT
  have hn := H.form_half_half hsub T
  rw [inter_self] at hn
  obtain ⟨n, hn'⟩ := H.even _ hmem
  have hz : (T.card : ℤ) = 4 * n := by
    have : (T.card : ℚ) = 4 * n := by linarith
    exact_mod_cast this
  refine ⟨⟨T.card / 4, by omega⟩, fun h4 => ?_⟩
  have hroot : half h R T ∈ R := (H.mem_roots _).2 ⟨hmem, by rw [hn, h4]; norm_num⟩
  have hu := H.root_pair_u hroot
  rw [H.uIn_eq_half, H.form_half_half hsub, inter_eq_left.mpr hsub, h4] at hu
  norm_num at hu

/-! ### The counts of points and pairs -/

theorem coord_eq (H : RootHost h N R) {r : space Γ} (hr : r ∈ posRoots h R) (k : V) :
    (r : V → ℚ) k = if r ∈ block h R k then 1 else 0 := by
  rw [← spaceForm_vertexIn]
  exact H.form_vertex_pos hr k

/-- Every root of the frame lies in 23 of the sets `S_k`: `Σ_k ⟨r, v_k⟩² = 8|r|² + 7⟨r, u⟩² = 23`. -/
theorem count_point (H : RootHost h N R) {r : space Γ} (hr : r ∈ posRoots h R) :
    (univ.filter fun k => r ∈ block h R k).card = 23 := by
  have hm := moment_sq h (r : V → ℚ)
  have h2 : form (r : V → ℚ) r = 2 := ((H.mem_roots r).1 (mem_posRoots.1 hr).1).2
  have h1 : form (r : V → ℚ) u = 1 := (mem_posRoots.1 hr).2
  have hdot : (r : V → ℚ) ⬝ᵥ (r : V → ℚ) = ((univ.filter fun k => r ∈ block h R k).card : ℚ) := by
    simp only [dotProduct, H.coord_eq hr]
    rw [← sum_boole]
    apply sum_congr rfl
    intro k _
    split_ifs <;> norm_num
  have : ((univ.filter fun k => r ∈ block h R k).card : ℚ) = 23 := by
    rw [← hdot, hm, h2, h1]
    norm_num
  exact_mod_cast this

/-- Every two roots of the frame lie together in 7 of the sets `S_k`:
`Σ_k ⟨r + s, v_k⟩² = 8|r + s|² + 7⟨r + s, u⟩² = 60 = 23 + 23 + 2 · 7`. -/
theorem count_pair (H : RootHost h N R) {r s : space Γ} (hr : r ∈ posRoots h R) (hs : s ∈ posRoots h R)
    (hrs : r ≠ s) : (univ.filter fun k => r ∈ block h R k ∧ s ∈ block h R k).card = 7 := by
  have hm := moment_sq h ((r + s : space Γ) : V → ℚ)
  have hrr : spaceForm Γ r r = 2 := by rw [H.posRoots_form hr hr, ite_eq_left rfl]
  have hss : spaceForm Γ s s = 2 := by rw [H.posRoots_form hs hs, ite_eq_left rfl]
  have hrs0 : spaceForm Γ r s = 0 := by rw [H.posRoots_form hr hs, ite_eq_right hrs]
  have hsr0 : spaceForm Γ s r = 0 := by rw [spaceForm_comm, hrs0]
  have hn : form ((r + s : space Γ) : V → ℚ) ((r + s : space Γ) : V → ℚ) = 4 := by
    change spaceForm Γ (r + s) (r + s) = 4
    simp only [map_add, LinearMap.add_apply]
    rw [hrr, hss, hrs0, hsr0]
    norm_num
  have hu : form ((r + s : space Γ) : V → ℚ) u = 2 := by
    change spaceForm Γ (r + s) (uIn h) = 2
    simp only [map_add, LinearMap.add_apply]
    rw [(mem_posRoots.1 hr).2, (mem_posRoots.1 hs).2]
    norm_num
  have e : ∀ k, ((r + s : space Γ) : V → ℚ) k * ((r + s : space Γ) : V → ℚ) k =
      (if r ∈ block h R k then 1 else 0) + (if s ∈ block h R k then 1 else 0) +
        2 * (if r ∈ block h R k ∧ s ∈ block h R k then 1 else 0) := by
    intro k
    rw [Submodule.coe_add, Pi.add_apply, H.coord_eq hr, H.coord_eq hs]
    split_ifs <;> simp_all; norm_num
  have hdot : ((r + s : space Γ) : V → ℚ) ⬝ᵥ ((r + s : space Γ) : V → ℚ) =
      23 + 23 + 2 * ((univ.filter fun k => r ∈ block h R k ∧ s ∈ block h R k).card : ℚ) := by
    simp only [dotProduct, e, sum_add_distrib, ← mul_sum, sum_boole]
    rw [H.count_point hr, H.count_point hs]
    norm_num
  have : ((univ.filter fun k => r ∈ block h R k ∧ s ∈ block h R k).card : ℚ) = 7 := by
    rw [hm, hn, hu] at hdot
    linarith
  exact_mod_cast this

/-- **No configuration lies in a Niemeier lattice with roots**, given Venkov's theorem (in `H`) and
Brouwer–Calderbank. -/
theorem false_of_octads (hO : NoOctadFamily.{u}) (H : RootHost h N R) : False :=
  hO (space Γ) (posRoots h R) (glue h N R) (fun _ hT => hT.1) empty_mem_glue
    (fun _ hT _ hT' => H.symmDiff_mem_glue hT hT') (fun _ hT hev => H.mem_glue_of_even hT hev)
    (fun _ hT => H.glue_card hT) V Γ h (block h R) (fun k => ⟨H.block_mem_glue k, H.card_block k⟩)
    (fun _ _ hkl => H.card_block_inter hkl) (fun _ hx => H.count_point hx)
    (fun _ hx _ hy hxy => H.count_pair hx hy hxy)

end RootHost

/-- The roots of a host of the vertex lattice form a finite set: their coordinates are `0` or `±1` (Lemma 4.5). -/
theorem roots_finite (h : Γ.IsSRGWith 69 20 7 5) {N : Submodule ℤ (space Γ)} (hLN : latticeIn h ≤ N)
    (hint : N ≤ (spaceForm Γ).dualSubmodule N) : {r : space Γ | r ∈ N ∧ spaceForm Γ r r = 2}.Finite := by
  let g : (V → Fin 3) → (V → ℚ) := fun f i => ((f i : ℕ) : ℚ) - 1
  apply ((Set.finite_range g).preimage Subtype.val_injective.injOn).subset
  rintro r ⟨hr, h2⟩
  have hd : (r : V → ℚ) ∈ dual Γ := (mem_dualIn h).1 fun y hy => hint hr y (hLN hy)
  have hc : ∀ i, (r : V → ℚ) i = -1 ∨ (r : V → ℚ) i = 0 ∨ (r : V → ℚ) i = 1 := by
    rcases dual_root h hd h2 with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩
    · exact hk
    · intro i
      rcases hk i with e | e <;> simp [e]
    · intro i
      rcases hk i with e | e <;> simp [e]
  refine ⟨fun i => if (r : V → ℚ) i = -1 then 0 else if (r : V → ℚ) i = 0 then 1 else 2, ?_⟩
  funext i
  rcases hc i with e | e | e <;> norm_num [g, e]

end KovalSRG69
