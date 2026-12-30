import SRG88O5O11.Enum16
import SRG88O5O11.CensusSym
import SRG88O5O11.CensusInst

/-!
# The census in `A₂ ⊕ E₇`: normal form of `m`

For `second = true` the vectors orthogonal to the standard roots are
`(0, 0, 0, 0, 0, p, q, r | y)` with `p + q + r = 0` and `y₀ + y₁ = 0` (`shape6`).  The reflections in
the roots of `A₂` (first factor) and of `E₇ = (e₀ + e₁)^⊥` (second factor) are symmetries.

`normal_m_true`: after a symmetry, `m` is one of

* `m1L`: `(0 | 3, −3, 2, 0, 0, 0, 0, 0)`,
* `m2L`: `(2 (e₅ − e₇) | 2, −2, 1, 1, 1, 1, 1, 1)`,

the two vectors of norm 22 in the chamber whose inner products with the lattice are even
(`enum16`, evaluated by the kernel).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-! ### Kernel checks of the root lists -/

theorem rootsA2_root : rootsA2.all isRootL = true := by decide +kernel
theorem rootsE7_root : rootsE7.all isRootL = true := by decide +kernel
theorem wA2_lat : isLatL wA2 = true := by decide +kernel
theorem wE7_lat : isLatL wE7 = true := by decide +kernel
theorem rootsA2_pos : (rootsA2.all fun r => decide (0 < dotI wA2 r)) = true := by decide +kernel
theorem rootsE7_pos : (rootsE7.all fun r => decide (0 < dotI wE7 r)) = true := by decide +kernel
theorem roots_std_true : rootsStdOK true rootsA2 rootsE7 = true := by decide +kernel

/-- The roots of both factors as lists of 16. -/
def roots16 : List (List ℤ) :=
  rootsA2.map (· ++ [0, 0, 0, 0, 0, 0, 0, 0]) ++ rootsE7.map ([0, 0, 0, 0, 0, 0, 0, 0] ++ ·)

theorem roots16_ok : roots16.all (testOK true) = true := by decide +kernel

/-! ### The shape of a vector orthogonal to the standard roots -/

/-- A vector orthogonal to the six roots of `E₆` has first half `(0, 0, 0, 0, 0, p, q, −p − q)`. -/
theorem shape6 (second : Bool) (F G : Fin 8 → ℤ)
    (h : ∀ s ∈ prL second, dotI (toL F ++ toL G) s = 0) :
    F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 ∧ F 3 = 0 ∧ F 4 = 0 ∧ F 5 + F 6 + F 7 = 0 := by
  have h0 := h [-1, -1, -1, -1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [prL])
  have h1 := h [0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [prL])
  have h2 := h [0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [prL])
  have h3 := h [0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [prL])
  have h4 := h [2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [prL])
  have h5 := h [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by simp [prL])
  simp only [toL, List.cons_append, List.nil_append, dotI, Int.add_def, Int.mul_def] at h0 h1 h2
  simp only [toL, List.cons_append, List.nil_append, dotI, Int.add_def, Int.mul_def] at h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Inner products of a vector given by two functions with a list. -/
theorem e8e8Form_pair (F G : Fin 8 → ℤ) (b : List ℤ) (lb : b.length = 16) :
    e8e8Form (vec16 (F, G)) (vec16 (fn16 b)) = (dotI (toL F ++ toL G) b : ℚ) / 4 := by
  have h := e8e8Form_fn16 (toL F ++ toL G) b rfl lb
  rw [fn16_append] at h
  exact h

/-- The lists of a vector orthogonal to the standard roots are orthogonal to the lists `prL`. -/
theorem orth_lists (second : Bool) (F G : Fin 8 → ℤ)
    (h : ∀ j, e8e8Form (vec16 (F, G)) (stdRoot second j) = 0) :
    ∀ s ∈ prL second, dotI (toL F ++ toL G) s = 0 := by
  have hj : ∀ j : Fin 7, dotI (toL F ++ toL G) ((prL second).getD j []) = 0 := by
    intro j
    obtain ⟨-, hl, hfn⟩ := prL_spec second j
    have h1 := h j
    rw [stdRoot_eq, ← hfn, e8e8Form_pair F G _ hl] at h1
    have h2 : (dotI (toL F ++ toL G) ((prL second).getD j []) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  intro s hs
  have hmem : ∀ s ∈ prL second, ∃ j : Fin 7, (prL second).getD j [] = s := by
    cases second <;> decide
  obtain ⟨j, rfl⟩ := hmem s hs
  exact hj j

/-! ### The normal form of `m` -/

/-- `(0 | 3, −3, 2, 0, 0, 0, 0, 0)` in doubled coordinates. -/
def m1L : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 6, -6, 4, 0, 0, 0, 0, 0]

/-- `(2 (e₅ − e₇) | 2, −2, 1, 1, 1, 1, 1, 1)` in doubled coordinates. -/
def m2L : List ℤ := [0, 0, 0, 0, 0, 4, 0, -4, 4, -4, 2, 2, 2, 2, 2, 2]

/-- The constraints "orthogonal to the standard roots". -/
def stdC (second : Bool) : List (List ℤ × List ℤ) := (prL second).map fun s => (s, [0])

/-- The congruences "the inner product with the root is divisible by 4" (8 in doubled
coordinates). -/
def cgEven (R : List (List ℤ)) : List (List ℤ × ℕ × List ℤ) := R.map fun r => (r, 8, [0])

theorem enum_m : enum16 rootsA2 rootsE7 (cgEven rootsA2) (cgEven rootsE7) (stdC true)
    (fun _ => true) 88 = [m1L, m2L] := by
  decide +kernel

theorem filter_orth_nil (R : List (List ℤ)) (g : List ℤ → List ℤ) :
    R.filter (orthAll (([] : List (List ℤ)).map g)) = R := by
  rw [List.filter_eq_self]
  intro r _
  rfl

/-- **Normal form of `m` in `A₂ ⊕ E₇`**: after a symmetry `m` is `m1L` or `m2L`; the inner
products of the configuration are unchanged. -/
theorem normal_m_true {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true m a u) :
    ∃ (mL : List ℤ) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8),
      (mL = m1L ∨ mL = m2L) ∧ IsConfig true (vec16 (fn16 mL)) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a i) (a j)) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a i) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) := by
  obtain ⟨T, -, F, G, hT, hlatF, hlatG, hnn1, hnn2⟩ := stage16 true rootsA2 rootsE7 wA2 wE7
    rootsA2_root rootsE7_root wA2_lat wE7_lat rootsA2_pos rootsE7_pos roots_std_true []
    (by simp) m h.m_mem
  rw [filter_orth_nil] at hnn1 hnn2
  have h' := h.map T
  rw [hT] at h'
  -- the lists of the new `m`
  have horth := orth_lists true F G h'.m_orth
  have h6 := shape6 true F G horth
  have hev : ∀ i, (F i).natAbs % 2 = 0 := fun i => by
    rw [((isLatL_toL F).mp hlatF).1 i, h6.1]
    rfl
  have hS : sqI (toL F ++ toL G) = 88 := by
    have h1 := h'.m_m
    have h2 := e8e8Form_pair F G (toL F ++ toL G) rfl
    rw [fn16_append, h1] at h2
    have h3 : (dotI (toL F ++ toL G) (toL F ++ toL G) : ℚ) = ((88 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h4 : dotI (toL F ++ toL G) (toL F ++ toL G) = 88 := by exact_mod_cast h3
    rw [← sqI_cast] at h4
    exact_mod_cast h4
  have hcs : ∀ c ∈ stdC true, dotI (toL F ++ toL G) c.1 ∈ c.2 := by
    intro c hc
    rw [stdC, List.mem_map] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    rw [horth s hs]
    simp
  have hev8 : ∀ b ∈ roots16, dotI (toL F ++ toL G) b % 8 = 0 := by
    intro b hb
    obtain ⟨lb, hbm, hbo⟩ := testOK_spec (List.all_eq_true.mp roots16_ok b hb)
    obtain ⟨n, hn⟩ := h'.m_even _ hbm hbo
    rw [e8e8Form_pair F G b lb] at hn
    have h1 : (dotI (toL F ++ toL G) b : ℚ) = ((8 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    have h2 : dotI (toL F ++ toL G) b = 8 * n := by exact_mod_cast h1
    rw [h2]
    omega
  have hz8 : ∀ x ∈ ([0, 0, 0, 0, 0, 0, 0, 0] : List ℤ), x = 0 := by simp
  have hcg1 : ∀ c ∈ cgEven rootsA2, Int.emod (dotI (toL F) c.1) (Int.ofNat c.2.1) ∈ c.2.2 := by
    intro c hc
    rw [cgEven, List.mem_map] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    have hlen := isRootL_length (List.all_eq_true.mp rootsA2_root r hr)
    have h1 := hev8 (r ++ [0, 0, 0, 0, 0, 0, 0, 0])
      (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    rw [dotI_left16 F G r _ hlen hz8] at h1
    change dotI (toL F) r % 8 ∈ [0]
    rw [h1]
    simp
  have hcg2 : ∀ c ∈ cgEven rootsE7, Int.emod (dotI (toL G) c.1) (Int.ofNat c.2.1) ∈ c.2.2 := by
    intro c hc
    rw [cgEven, List.mem_map] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    have h1 := hev8 ([0, 0, 0, 0, 0, 0, 0, 0] ++ r)
      (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    rw [dotI_right16 F G r _ rfl hz8] at h1
    change dotI (toL G) r % 8 ∈ [0]
    rw [h1]
    simp
  have hmem := mem_enum16 rootsA2 rootsE7 (cgEven rootsA2) (cgEven rootsE7) (stdC true)
    (fun _ => true) 88 F G h6 hev hlatG hS hnn1 hnn2 hcg1 hcg2 hcs rfl
  rw [enum_m] at hmem
  have hm' : vec16 (F, G) = vec16 (fn16 (toL F ++ toL G)) := by rw [fn16_append]
  rw [hm'] at h'
  refine ⟨toL F ++ toL G, _, _, by simpa using hmem, h', fun i j => T.iso _ _, fun i t => T.iso _ _,
    fun s t => T.iso _ _⟩

end SRG88O5O11.Census
