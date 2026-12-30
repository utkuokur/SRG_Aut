import KovalSRG69.RootHost
import KovalSRG69.Venkov.Lattice
import KovalSRG69.Leech.Theta

/-!
# The Leech lattice without `Co₀` (replaces Kovaľ, Section 5)

Let `N` be a rootless even unimodular host of the vertex lattice and `u` the vector of norm 12 (pairing 4 with
every vertex).  Kovaľ splits the norm-12 vectors of the Leech lattice into two `Co₀`-orbits.  Here instead: every
class of `N/2N` contains a vector of norm at most 8 (`Leech.exists_short_rep`, from the numbers of vectors of norm
4, 6, 8, `Leech.shellCounts`).  So `w = u + 2x₀` has norm at most 8 for some `x₀ ∈ N`; since
`|w|² = 12 + 4(⟨u, x₀⟩ + |x₀|²)`, the norm is 0, 4 or 8.
* Norm 0 is impossible: `x₀ = -u/2` would have the odd norm 3 (`ne_zero`).
* Norm 4 (Kovaľ's second orbit): `u = y₁ + y₂` with `y₁ = -x₀`, `y₂ = u + x₀` of norm 4 pairing 6 with `u`; every
  vertex pairs at most 2 with each `yᵢ`, so exactly 2, so it is orthogonal to `y₁ - y₂`, which forces `y₁ = y₂`
  (`false_of_four`).
* Norm 8 (Kovaľ's first orbit): `r = u/2 + x₀` has norm 2, and `N' = N₀ + ℤ r` with `N₀ = {x ∈ N : ⟨x, u⟩ even}`
  is an even unimodular lattice containing the vertices, with the root `r`; the case of a host with roots
  (`RootHost.false_of_octads`, by Venkov's theorem and Brouwer–Calderbank) excludes it (`false_of_eight`).
-/

universe u

namespace KovalSRG69

open LinearMap (BilinForm)
open Finset IntegralLattices EvenExtension

variable {V : Type u} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {h : Γ.IsSRGWith 69 20 7 5} {N : Submodule ℤ (space Γ)}

namespace Rootless

/-- A rootless even unimodular host of the vertex lattice. -/
structure Host (h : Γ.IsSRGWith 69 20 7 5) (N : Submodule ℤ (space Γ)) : Prop where
  le : latticeIn h ≤ N
  integral : N ≤ (spaceForm Γ).dualSubmodule N
  even : EvenOn (spaceForm Γ) N
  unimodular : (spaceForm Γ).dualSubmodule N ≤ N
  rootless : ∀ r ∈ N, spaceForm Γ r r ≠ 2
  fg : N.FG
  span : Submodule.span ℚ (N : Set (space Γ)) = ⊤

theorem Host.int (H : Host h N) {x y : space Γ} (hx : x ∈ N) (hy : y ∈ N) : ∃ z : ℤ, spaceForm Γ x y = z := by
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (H.integral hx y hy)
  exact ⟨z, hz.symm⟩

theorem Host.u_mem (H : Host h N) : uIn h ∈ N := H.le ((mem_latticeIn h).2 (u_mem_lattice h))

theorem Host.vertex_mem (H : Host h N) (k : V) : vertexIn h k ∈ N := H.le (vertexIn_mem h k)

theorem vertexIn_self (k : V) : spaceForm Γ (vertexIn h k) (vertexIn h k) = 4 := by
  rw [spaceForm_apply]
  change form (vertex Γ k) (vertex Γ k) = 4
  rw [form_vertex_vertex h k k]
  simp only [ite_true, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false]
  norm_num

theorem vertexIn_u (k : V) : spaceForm Γ (vertexIn h k) (uIn h) = 4 := by
  rw [spaceForm_apply]
  exact form_vertex_u h k

/-- Nonzero vectors of a rootless even lattice have norm at least 4. -/
theorem Host.four_le (H : Host h N) {x : space Γ} (hx : x ∈ N) (hx0 : x ≠ 0) : 4 ≤ spaceForm Γ x x := by
  obtain ⟨n, hn⟩ := H.even x hx
  have hpos := spaceForm_pos h x hx0
  have hne := H.rootless x hx
  rw [hn] at hpos hne ⊢
  have h1 : (0 : ℤ) < n := by
    have : (0 : ℚ) < n := by linarith
    exact_mod_cast this
  have h2 : n ≠ 1 := fun e => hne (by rw [e]; norm_num)
  have h3 : (2 : ℤ) ≤ n := by omega
  have : (2 : ℚ) ≤ n := by exact_mod_cast h3
  linarith

/-- Two distinct vectors of norm 4 pair at most 2. -/
theorem Host.pair_le_two (H : Host h N) {x y : space Γ} (hx : x ∈ N) (hy : y ∈ N)
    (hx4 : spaceForm Γ x x = 4) (hy4 : spaceForm Γ y y = 4) (hne : x ≠ y) : spaceForm Γ x y ≤ 2 := by
  have h4 := H.four_le (N.sub_mem hx hy) (sub_ne_zero.2 hne)
  have hyx : spaceForm Γ y x = spaceForm Γ x y := spaceForm_comm y x
  simp only [map_sub, LinearMap.sub_apply] at h4
  rw [hx4, hy4, hyx] at h4
  linarith

omit [DecidableEq V] in
/-- The norm of `u + 2x₀`. -/
theorem norm_w (x₀ : space Γ) {t s : ℤ} (ht : spaceForm Γ (uIn h) x₀ = t) (hs : spaceForm Γ x₀ x₀ = s) :
    spaceForm Γ (uIn h + x₀ + x₀) (uIn h + x₀ + x₀) = 12 + 4 * t + 4 * s := by
  have hx₀u : spaceForm Γ x₀ (uIn h) = spaceForm Γ (uIn h) x₀ := spaceForm_comm _ _
  simp only [map_add, LinearMap.add_apply]
  rw [spaceForm_uIn_self, hx₀u, ht, hs]
  ring

/-- **`u + 2x₀ ≠ 0`**: otherwise `x₀ = -u/2` has the odd norm 3. -/
theorem Host.ne_zero (H : Host h N) {x₀ : space Γ} (hx₀ : x₀ ∈ N) : uIn h + x₀ + x₀ ≠ 0 := by
  intro h0
  have hu : uIn h = -(x₀ + x₀) := by
    rw [add_assoc] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h12 : spaceForm Γ (uIn h) (uIn h) = 12 := spaceForm_uIn_self
  rw [hu] at h12
  simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply] at h12
  obtain ⟨n, hn⟩ := H.even x₀ hx₀
  rw [hn] at h12
  have : (8 : ℚ) * n = 12 := by linarith
  have : (8 : ℤ) * n = 12 := by exact_mod_cast this
  omega

/-- **Norm 4 (Kovaľ's orbit `B`)**: `u = y₁ + y₂` with `y₁ = -x₀` and `y₂ = u + x₀` of norm 4; every vertex pairs
2 with both, so is orthogonal to `y₁ - y₂`, which is then 0: impossible. -/
theorem Host.false_of_four (H : Host h N) {x₀ : space Γ} (hx₀ : x₀ ∈ N)
    (hw : spaceForm Γ (uIn h + x₀ + x₀) (uIn h + x₀ + x₀) = 4) : False := by
  have hu := H.u_mem
  obtain ⟨t, ht⟩ := H.int hu hx₀
  obtain ⟨s, hs⟩ := H.int hx₀ hx₀
  rw [norm_w x₀ ht hs] at hw
  have hts : t + s = -2 := by
    have : (t : ℚ) + s = -2 := by linarith
    exact_mod_cast this
  have hx₀u : spaceForm Γ x₀ (uIn h) = spaceForm Γ (uIn h) x₀ := spaceForm_comm _ _
  have h12 : spaceForm Γ (uIn h) (uIn h) = 12 := spaceForm_uIn_self
  -- `|x₀|² = 4`
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hs
    have : s = 0 := by exact_mod_cast hs.symm
    have h0 : (t : ℚ) = 0 := by rw [← ht]; simp
    have : t = 0 := by exact_mod_cast h0
    omega
  have hs4 : (4 : ℚ) ≤ s := hs ▸ H.four_le hx₀ hx0
  have hux : spaceForm Γ (uIn h + x₀) (uIn h + x₀) = 12 + 2 * t + s := by
    simp only [map_add, LinearMap.add_apply]
    rw [h12, hx₀u, ht, hs]
    ring
  have hs' : s = 4 := by
    by_cases h0 : uIn h + x₀ = 0
    · have hx : x₀ = -uIn h := by rw [add_comm] at h0; exact eq_neg_of_add_eq_zero_left h0
      rw [hx] at hs ht
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at hs ht
      rw [h12] at hs ht
      have : s = 12 := by exact_mod_cast hs.symm
      have : t = -12 := by
        have : (t : ℚ) = -12 := by linarith
        exact_mod_cast this
      omega
    · have h4 := H.four_le (N.add_mem hu hx₀) h0
      rw [hux] at h4
      have : (4 : ℤ) ≤ 12 + 2 * t + s := by exact_mod_cast h4
      have : (4 : ℤ) ≤ s := by exact_mod_cast hs4
      omega
  have ht' : t = -6 := by omega
  subst hs' ht'
  -- `y₁ = -x₀`, `y₂ = u + x₀`
  set y₁ := -x₀
  set y₂ := uIn h + x₀
  have hy₁ : y₁ ∈ N := N.neg_mem hx₀
  have hy₂ : y₂ ∈ N := N.add_mem hu hx₀
  have hy₁4 : spaceForm Γ y₁ y₁ = 4 := by
    simp only [y₁, map_neg, LinearMap.neg_apply, neg_neg]; rw [hs]; norm_num
  have hy₂4 : spaceForm Γ y₂ y₂ = 4 := by rw [hux]; norm_num
  have hy₁u : spaceForm Γ y₁ (uIn h) = 6 := by
    simp only [y₁, map_neg, LinearMap.neg_apply]; rw [hx₀u, ht]; norm_num
  have hy₂u : spaceForm Γ y₂ (uIn h) = 6 := by
    simp only [y₂, map_add, LinearMap.add_apply]; rw [h12, hx₀u, ht]; norm_num
  have hsum : y₁ + y₂ = uIn h := by simp [y₁, y₂]
  -- every vertex pairs 2 with `y₁` and with `y₂`
  have horth : ∀ k, spaceForm Γ (y₁ - y₂) (vertexIn h k) = 0 := by
    intro k
    have hv := H.vertex_mem k
    have hne : ∀ y, spaceForm Γ y (uIn h) = 6 → vertexIn h k ≠ y := fun y hy e => by
      rw [← e, vertexIn_u] at hy; norm_num at hy
    have h1 := H.pair_le_two hv hy₁ (vertexIn_self k) hy₁4 (hne y₁ hy₁u)
    have h2 := H.pair_le_two hv hy₂ (vertexIn_self k) hy₂4 (hne y₂ hy₂u)
    have h3 : spaceForm Γ (vertexIn h k) y₁ + spaceForm Γ (vertexIn h k) y₂ = 4 := by
      rw [← map_add, hsum, vertexIn_u]
    rw [spaceForm_comm, map_sub]
    linarith
  have hzero : y₁ - y₂ = 0 := by
    apply Subtype.ext
    funext k
    rw [← spaceForm_vertexIn (h := h) (y₁ - y₂) k, horth k]
    rfl
  have hy : y₁ = y₂ := sub_eq_zero.1 hzero
  have : spaceForm Γ (uIn h) (uIn h) = 16 := by
    rw [← hsum, ← hy]
    simp only [map_add, LinearMap.add_apply]
    rw [hy₁4]; norm_num
  rw [h12] at this
  norm_num at this

/-! ### Norm 8: the neighbour with a root -/

/-- `N₀ = {x ∈ N : ⟨x, u⟩ even}`. -/
def evenPart (N : Submodule ℤ (space Γ)) (u : space Γ) : Submodule ℤ (space Γ) where
  carrier := {x | x ∈ N ∧ ∃ m : ℤ, spaceForm Γ x u = 2 * m}
  add_mem' := by
    rintro x y ⟨hx, m, hm⟩ ⟨hy, n, hn⟩
    exact ⟨N.add_mem hx hy, m + n, by rw [map_add, LinearMap.add_apply, hm, hn]; push_cast; ring⟩
  zero_mem' := ⟨N.zero_mem, 0, by simp⟩
  smul_mem' := by
    rintro c x ⟨hx, m, hm⟩
    refine ⟨N.smul_mem c hx, c * m, ?_⟩
    rw [bilin_zsmul_left (spaceForm Γ), hm]
    push_cast
    ring

omit [DecidableEq V] in
theorem mem_evenPart {u x : space Γ} : x ∈ evenPart N u ↔ x ∈ N ∧ ∃ m : ℤ, spaceForm Γ x u = 2 * m := Iff.rfl

section Eight

variable (H : Host h N) {x₀ : space Γ} (hx₀ : x₀ ∈ N)
  (hw : spaceForm Γ (uIn h + x₀ + x₀) (uIn h + x₀ + x₀) = 8)
include H hx₀ hw

/-- `t = ⟨u, x₀⟩` is odd. -/
theorem odd_pair : ∃ t : ℤ, spaceForm Γ (uIn h) x₀ = t ∧ Odd t := by
  obtain ⟨t, ht⟩ := H.int H.u_mem hx₀
  obtain ⟨s, hs⟩ := H.int hx₀ hx₀
  obtain ⟨n, hn⟩ := H.even x₀ hx₀
  rw [norm_w x₀ ht hs] at hw
  have hsn : s = 2 * n := by
    have : (s : ℚ) = 2 * n := by rw [← hs, hn]
    exact_mod_cast this
  have hts : t + s = -1 := by
    have : (t : ℚ) + s = -1 := by linarith
    exact_mod_cast this
  exact ⟨t, ht, ⟨-n - 1, by omega⟩⟩

/-- The root `r = u/2 + x₀`. -/
noncomputable def root (h : Γ.IsSRGWith 69 20 7 5) (x₀ : space Γ) : space Γ := (1 / 2 : ℚ) • uIn h + x₀

omit [DecidableEq V] in
omit H hx₀ hw in
theorem form_root (y : space Γ) : spaceForm Γ y (root h x₀) = spaceForm Γ y (uIn h) / 2 + spaceForm Γ y x₀ := by
  simp only [root, map_add, map_smul, smul_eq_mul]
  ring

theorem root_norm : spaceForm Γ (root h x₀) (root h x₀) = 2 := by
  obtain ⟨t, ht⟩ := H.int H.u_mem hx₀
  obtain ⟨s, hs⟩ := H.int hx₀ hx₀
  have hw' := hw
  rw [norm_w x₀ ht hs] at hw'
  rw [form_root, spaceForm_comm (root h x₀), form_root, spaceForm_comm (root h x₀), form_root, spaceForm_uIn_self,
    spaceForm_comm x₀ (uIn h), ht, hs]
  linarith

omit hw in
/-- `r` pairs integrally with `N₀`. -/
theorem root_pair_int {a : space Γ} (ha : a ∈ evenPart N (uIn h)) : ∃ z : ℤ, spaceForm Γ a (root h x₀) = z := by
  obtain ⟨haN, m, hm⟩ := ha
  obtain ⟨z, hz⟩ := H.int haN hx₀
  exact ⟨m + z, by rw [form_root, hm, hz]; push_cast; ring⟩

/-- A vector pairing integrally with `N₀` and with `x₀` lies in `N`. -/
theorem mem_of_pair {y : space Γ} (h1 : ∀ a ∈ evenPart N (uIn h), ∃ z : ℤ, spaceForm Γ y a = z)
    (h2 : ∃ z : ℤ, spaceForm Γ y x₀ = z) : y ∈ N := by
  obtain ⟨t, ht, ⟨k, hk⟩⟩ := odd_pair H hx₀ hw
  apply H.unimodular
  intro n hn
  obtain ⟨e, he⟩ := H.int hn H.u_mem
  rcases Int.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨z, hz⟩ := h1 n ⟨hn, m, by rw [he, hm]; push_cast; ring⟩
    exact Submodule.mem_one.mpr ⟨z, hz.symm⟩
  · have hmem : n - x₀ ∈ evenPart N (uIn h) := by
      refine ⟨N.sub_mem hn hx₀, m - k, ?_⟩
      rw [map_sub, LinearMap.sub_apply, he, spaceForm_comm x₀ (uIn h), ht, hm, hk]
      push_cast; ring
    obtain ⟨z, hz⟩ := h1 _ hmem
    obtain ⟨z', hz'⟩ := h2
    rw [map_sub] at hz
    have e : ((z + z' : ℤ) : ℚ) = spaceForm Γ y n := by push_cast; linarith
    exact Submodule.mem_one.mpr ⟨z + z', e⟩

omit hw in
/-- A vector of `N` pairing integrally with `r` lies in `N₀`. -/
theorem mem_evenPart_of {y : space Γ} (hy : y ∈ N) (hr : ∃ z : ℤ, spaceForm Γ y (root h x₀) = z) :
    y ∈ evenPart N (uIn h) := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨z', hz'⟩ := H.int hy hx₀
  refine ⟨hy, z - z', ?_⟩
  rw [form_root, hz'] at hz
  push_cast
  linarith

/-- The neighbour `N' = N₀ + ℤ r`. -/
noncomputable def nbr (h : Γ.IsSRGWith 69 20 7 5) (N : Submodule ℤ (space Γ)) (x₀ : space Γ) :
    Submodule ℤ (space Γ) :=
  EvenExtension.extension (evenPart N (uIn h)) (root h x₀)

omit [DecidableEq V] in
omit H hx₀ hw in
theorem mem_nbr {y : space Γ} :
    y ∈ nbr h N x₀ ↔ ∃ a ∈ evenPart N (uIn h), ∃ m : ℤ, y = a + m • root h x₀ := by
  rw [nbr, EvenExtension.extension, Submodule.span_union, Submodule.span_eq, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨a, ha, m, rfl⟩
  · rintro ⟨a, ha, m, rfl⟩
    exact ⟨a, ha, m • root h x₀, Submodule.mem_span_singleton.2 ⟨m, rfl⟩, rfl⟩

omit hx₀ hw in
theorem evenPart_integral : evenPart N (uIn h) ≤ (spaceForm Γ).dualSubmodule (evenPart N (uIn h)) :=
  fun _ hx y hy => H.integral hx.1 y hy.1

omit hw in
theorem root_mem_dual : root h x₀ ∈ (spaceForm Γ).dualSubmodule (evenPart N (uIn h)) := by
  intro a ha
  obtain ⟨z, hz⟩ := root_pair_int H hx₀ ha
  refine Submodule.mem_one.mpr ⟨z, ?_⟩
  rw [spaceForm_comm, hz]
  rfl

theorem nbr_integral : nbr h N x₀ ≤ (spaceForm Γ).dualSubmodule (nbr h N x₀) :=
  EvenExtension.extension_integral (spaceForm Γ) spaceForm_symm _ (evenPart_integral H) _
    (root_mem_dual H hx₀) ⟨2, by rw [root_norm H hx₀ hw]; norm_num⟩

theorem nbr_even : EvenOn (spaceForm Γ) (nbr h N x₀) :=
  EvenExtension.extension_even (spaceForm Γ) spaceForm_symm _ (evenPart_integral H)
    (fun x hx => H.even x hx.1) _ (root_mem_dual H hx₀) ⟨1, by rw [root_norm H hx₀ hw]; norm_num⟩

/-- **The neighbour is unimodular.** -/
theorem nbr_unimodular : (spaceForm Γ).dualSubmodule (nbr h N x₀) ≤ nbr h N x₀ := by
  intro x hx
  have hpair : ∀ y ∈ nbr h N x₀, ∃ z : ℤ, spaceForm Γ x y = z := fun y hy => by
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp (hx y hy)
    exact ⟨z, hz.symm⟩
  have hN0 : ∀ a ∈ evenPart N (uIn h), a ∈ nbr h N x₀ := fun a ha =>
    EvenExtension.le_extension _ _ ha
  have hr : root h x₀ ∈ nbr h N x₀ := EvenExtension.mem_extension _ _
  obtain ⟨t, ht, ⟨k, hk⟩⟩ := odd_pair H hx₀ hw
  -- `2⟨x, x₀⟩` is an integer, as `2x₀ ∈ N₀`
  have h2x : x₀ + x₀ ∈ evenPart N (uIn h) :=
    ⟨N.add_mem hx₀ hx₀, t, by rw [map_add, LinearMap.add_apply, spaceForm_comm x₀ (uIn h), ht]; ring⟩
  obtain ⟨m, hm⟩ := hpair _ (hN0 _ h2x)
  rw [map_add] at hm
  rcases Int.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `⟨x, x₀⟩ ∈ ℤ`: `x ∈ N`, then `x ∈ N₀`
    have hxN : x ∈ N := mem_of_pair H hx₀ hw (fun a ha => hpair a (hN0 a ha))
      ⟨j, by have : 2 * spaceForm Γ x x₀ = 2 * j := by rw [two_mul, hm, hj]; push_cast; ring
             linarith⟩
    exact hN0 _ (mem_evenPart_of H hx₀ hxN (hpair _ hr))
  · -- `⟨x, x₀⟩ ∈ ½ + ℤ`: the same for `x - r`
    obtain ⟨s, hs⟩ := H.int hx₀ hx₀
    have h1 : ∀ a ∈ evenPart N (uIn h), ∃ z : ℤ, spaceForm Γ (x - root h x₀) a = z := fun a ha => by
      obtain ⟨z, hz⟩ := hpair a (hN0 a ha)
      obtain ⟨z', hz'⟩ := root_pair_int H hx₀ ha
      refine ⟨z - z', ?_⟩
      rw [map_sub, LinearMap.sub_apply, hz, spaceForm_comm, hz']
      push_cast; ring
    have h2 : ∃ z : ℤ, spaceForm Γ (x - root h x₀) x₀ = z := by
      refine ⟨j - k - s, ?_⟩
      rw [map_sub, LinearMap.sub_apply, spaceForm_comm (root h x₀), form_root, spaceForm_comm x₀ (uIn h), ht,
        hs]
      have : 2 * spaceForm Γ x x₀ = 2 * j + 1 := by rw [two_mul, hm, hj]; push_cast; ring
      rw [hk]
      push_cast
      linarith
    have hxN : x - root h x₀ ∈ N := mem_of_pair H hx₀ hw h1 h2
    have hx0 : x - root h x₀ ∈ evenPart N (uIn h) := by
      refine mem_evenPart_of H hx₀ hxN ?_
      obtain ⟨z, hz⟩ := hpair _ hr
      exact ⟨z - 2, by rw [map_sub, LinearMap.sub_apply, hz, root_norm H hx₀ hw]; push_cast; ring⟩
    have := (nbr h N x₀).add_mem (hN0 _ hx0) hr
    rwa [sub_add_cancel] at this

omit hx₀ hw in
theorem latticeIn_le_nbr : latticeIn h ≤ nbr h N x₀ := by
  refine le_trans (Submodule.span_le.2 ?_) (EvenExtension.le_extension _ _)
  rintro _ ⟨k, rfl⟩
  exact ⟨H.vertex_mem k, 2, by rw [vertexIn_u]; norm_num⟩

omit hx₀ hw in
theorem nbr_fg : (nbr h N x₀).FG := by
  apply Submodule.FG.of_le (H.fg.sup (Submodule.fg_span_singleton (root h x₀)))
  rw [nbr, EvenExtension.extension, Submodule.span_union, Submodule.span_eq]
  exact sup_le_sup_right (fun y hy => hy.1) _

omit hx₀ hw in
theorem nbr_span : Submodule.span ℚ (nbr h N x₀ : Set (space Γ)) = ⊤ := by
  rw [eq_top_iff, ← H.span, Submodule.span_le]
  intro y hy
  have h2 : y + y ∈ nbr h N x₀ := by
    refine EvenExtension.le_extension _ _ ⟨N.add_mem hy hy, ?_⟩
    obtain ⟨e, he⟩ := H.int hy H.u_mem
    exact ⟨e, by rw [map_add, LinearMap.add_apply, he]; ring⟩
  have : y = (1 / 2 : ℚ) • (y + y) := by rw [← two_smul ℚ y, smul_smul]; norm_num
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h2)

/-- **Norm 8 (Kovaľ's orbit `A`)**: the neighbour `N'` is an even unimodular host with the root `r`, excluded by
Venkov's theorem and Brouwer–Calderbank. -/
theorem false_of_eight (hV : VenkovRoots.{u}) (hO : NoOctadFamily.{u}) : False := by
  classical
  have hle := latticeIn_le_nbr (x₀ := x₀) H
  have hint := nbr_integral H hx₀ hw
  have huni := nbr_unimodular H hx₀ hw
  have hL : EvenLattice24 (spaceForm Γ) (nbr h N x₀) :=
    ⟨spaceForm_symm, spaceForm_pos h, finrank_space h, nbr_fg H, nbr_span H, hint,
      nbr_even H hx₀ hw⟩
  let R := (roots_finite h hle hint).toFinset
  have hmem : ∀ r, r ∈ R ↔ r ∈ nbr h N x₀ ∧ spaceForm Γ r r = 2 := fun r => by simp [R]
  exact RootHost.false_of_octads hO ⟨hle, hint, nbr_even H hx₀ hw, huni, hmem,
    hV (space Γ) (spaceForm Γ) (nbr h N x₀) hL huni R hmem,
    ⟨root h x₀, (hmem _).2 ⟨EvenExtension.mem_extension _ _, root_norm H hx₀ hw⟩⟩⟩

end Eight

/-! ### The theorem -/

end Rootless

namespace Rootless

open IntegralLattices.LatticeGramBasis in
/-- **No configuration in a rootless host** (Kovaľ, Section 5), from the shell counts (`Leech.shellCounts`),
Venkov's theorem and Brouwer–Calderbank. -/
theorem Host.false (hV : VenkovRoots.{u}) (hO : NoOctadFamily.{u}) (H : Host h N) : False := by
  classical
  have hL : EvenLattice24 (spaceForm Γ) N :=
    ⟨spaceForm_symm, spaceForm_pos h, finrank_space h, H.fg, H.span, H.integral, H.even⟩
  have hP := Venkov.positiveEvenUnimodular hL H.unimodular
  set G := gramInt hP
  set e := coords hP
  have hq : ∀ x : Fin 24 → ℤ, (Leech.qf G x : ℚ) = spaceForm Γ (e.symm x) (e.symm x) := by
    intro x
    rw [coe_coords_symm, gram_quadratic_eq, gram_eq_map]
    simp only [Leech.qf, Leech.bf, dotProduct, Matrix.mulVec, Matrix.map_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmemN : ∀ x : Fin 24 → ℤ, ((e.symm x : N) : space Γ) ∈ N := fun x => (e.symm x).2
  -- the hypotheses of `ShellCounts`
  have hsymm : G.IsSymm := Matrix.IsSymm.ext fun i j => by
    have := (gram_symm hP).apply i j
    rw [gram_eq_map] at this
    simpa using this
  have heven : ∀ x, Even (Leech.qf G x) := fun x => by
    obtain ⟨n, hn⟩ := H.even _ (hmemN x)
    rw [← hq] at hn
    exact ⟨n, by exact_mod_cast (by rw [hn]; ring : (Leech.qf G x : ℚ) = n + n)⟩
  have hpos : ∀ x, x ≠ 0 → 0 < Leech.qf G x := fun x hx => by
    have hne : ((e.symm x : N) : space Γ) ≠ 0 := by
      intro h0
      apply hx
      have : e.symm x = 0 := Subtype.ext h0
      rw [← e.apply_symm_apply x, this, e.map_zero]
    have := spaceForm_pos h _ hne
    rw [← hq] at this
    exact_mod_cast this
  have hdet : G.det = 1 := by
    have := gram_det_eq_one hP
    rw [gram_eq_map, det_map_int] at this
    exact_mod_cast this
  have hroot : ∀ x, Leech.qf G x ≠ 2 := fun x h2 => by
    apply H.rootless _ (hmemN x)
    rw [← hq, h2]
    norm_num
  obtain ⟨h4, h6, h8⟩ := Leech.shellCounts G (LatticeThetaAnalytic.gramInt_posDef hP)
    (LatticeThetaAnalytic.gramInt_diag_even hP) hdet hroot
  -- a short vector in the class of `u`
  set a := e ⟨uIn h, H.u_mem⟩
  obtain ⟨b, hab, hb8⟩ := Leech.exists_short_rep hsymm heven hpos hroot h4 h6 h8 a
  set c : Fin 24 → ℤ := fun i => (a i - b i) / 2
  have hac : a = b + (2 : ℤ) • c := by
    funext i
    simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hab i)]
    ring
  set w : space Γ := ((e.symm b : N) : space Γ)
  set x₀ : space Γ := -((e.symm c : N) : space Γ)
  have hx₀ : x₀ ∈ N := N.neg_mem (hmemN c)
  have hw : uIn h + x₀ + x₀ = w := by
    have hu : uIn h = ((e.symm a : N) : space Γ) := by rw [LinearEquiv.symm_apply_apply]
    rw [hu, hac, e.symm.map_add, e.symm.map_smul, Submodule.coe_add, Submodule.coe_smul, two_smul]
    simp only [x₀, w]
    abel
  have hwq : spaceForm Γ w w = Leech.qf G b := (hq b).symm
  -- its norm is `4m` with `m ∈ {0, 1, 2}`
  obtain ⟨t, ht⟩ := H.int H.u_mem hx₀
  obtain ⟨s, hs⟩ := H.int hx₀ hx₀
  have hnorm := norm_w x₀ ht hs
  rw [hw, hwq] at hnorm
  have hqb : Leech.qf G b = 12 + 4 * t + 4 * s := by exact_mod_cast hnorm
  have hnn : 0 ≤ Leech.qf G b := by
    by_cases hb0 : b = 0
    · rw [hb0]; simp [Leech.qf, Leech.bf]
    · exact (hpos b hb0).le
  rcases (show Leech.qf G b = 0 ∨ Leech.qf G b = 4 ∨ Leech.qf G b = 8 by omega) with h0 | h4' | h8'
  · apply H.ne_zero hx₀
    rw [hw]
    by_contra hne
    have := spaceForm_pos h _ hne
    rw [hwq, h0] at this
    norm_num at this
  · exact H.false_of_four hx₀ (by rw [hw, hwq, h4']; norm_num)
  · exact false_of_eight H hx₀ (by rw [hw, hwq, h8']; norm_num) hV hO

end Rootless

end KovalSRG69
