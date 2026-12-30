import SRG88O5O11.CensusConfigE8
import IntegralLattices.E8NormFour
import IntegralLattices.E8E8Automorphisms

/-!
# The census in `⟨6⟩ ⊕ E₈`: the shape of the vectors

For a configuration in the first sublattice (`IsConfig false m a u`; vectors orthogonal to
`(stdE6 k, 0)` and `(e₅ − e₆, 0)`):

* `first_of_orth`: the first component of every lattice vector orthogonal to the standard roots is an
  integer multiple of `v₆ = e₅ + e₆ − 2e₇` (norm 6);
* `m_shape`: `m = (±v₆, 2y)` with `y` in `E₈` of norm 4.  Indeed `⟨m, b⟩` is even for all `b`
  (`IsConfig.m_even`), so the second component is twice a vector of the unimodular lattice `E₈`, and
  `6k² + 4⟨y, y⟩ = 22` leaves `k = ±1`, `⟨y, y⟩ = 4`.

Next: `−1` on the first factor and an automorphism of the second
factor (`E8NormFour`) give `m = (v₆, 4e₀)`; then the three fixed-vertex vectors are `(0, e₀ + sᵢ)`.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (mem_one_of_int)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.E8Subsystems
  IntegralLattices.AmbientShortVectors IntegralLattices.RootOverlatticeTransport
open E6InE8

/-- `v₆ = e₅ + e₆ − 2e₇`, the generator of the orthogonal complement of `E₆ ⊕ A₁` in `E₈`. -/
def v6 : E 8 := ![0, 0, 0, 0, 0, 1, 1, -2]

theorem v6_0 : v6 0 = 0 := rfl
theorem v6_1 : v6 1 = 0 := rfl
theorem v6_2 : v6 2 = 0 := rfl
theorem v6_3 : v6 3 = 0 := rfl
theorem v6_4 : v6 4 = 0 := rfl
theorem v6_5 : v6 5 = 1 := rfl
theorem v6_6 : v6 6 = 1 := rfl
theorem v6_7 : v6 7 = -2 := rfl

theorem v6_norm : dotForm 8 v6 v6 = 6 := by
  rw [dotForm_self_eight, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5, v6_6, v6_7]
  norm_num

theorem stdRoot_false_castSucc (k : Fin 6) : stdRoot false k.castSucc = (stdE6 k, 0) := by
  simp [stdRoot]

theorem stdRoot_false_last : stdRoot false (Fin.last 6) = (e 5 - e 6, 0) := by
  rw [stdRoot, Fin.lastCases_last]
  rfl

/-- The first component of a lattice vector orthogonal to the standard roots of the first
sublattice is an integer multiple of `v₆`. -/
theorem first_of_orth (p : E 8 × E 8) (hp : p ∈ e8e8)
    (ho : ∀ j, e8e8Form p (stdRoot false j) = 0) : ∃ k : ℤ, p.1 = (k : ℚ) • v6 := by
  have hE6 : ∀ k, dotForm 8 (stdE6 k) p.1 = 0 := by
    intro k
    have h := ho k.castSucc
    rw [stdRoot_false_castSucc, e8e8Form_apply] at h
    simp only [map_zero, add_zero] at h
    rw [(dotForm_isSymm 8).eq]
    exact h
  obtain ⟨h0, h1, h2, h3, h4, hsum⟩ := orth_stdE6 p.1 hE6
  have h56 : p.1 5 = p.1 6 := by
    have h := ho (Fin.last 6)
    rw [stdRoot_false_last, e8e8Form_apply] at h
    simp only [map_zero, add_zero] at h
    rw [dotForm_e_sub_right] at h
    linarith
  obtain ⟨k, hk⟩ := int_of_coord_zero p.1 ((mem_e8e8 p).mp hp).1 0 h0 5
  refine ⟨k, ?_⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← hk]
  fin_cases i
  · change p.1 0 = p.1 5 * v6 0
    rw [h0, v6_0, mul_zero]
  · change p.1 1 = p.1 5 * v6 1
    rw [h1, v6_1, mul_zero]
  · change p.1 2 = p.1 5 * v6 2
    rw [h2, v6_2, mul_zero]
  · change p.1 3 = p.1 5 * v6 3
    rw [h3, v6_3, mul_zero]
  · change p.1 4 = p.1 5 * v6 4
    rw [h4, v6_4, mul_zero]
  · change p.1 5 = p.1 5 * v6 5
    rw [v6_5, mul_one]
  · change p.1 6 = p.1 5 * v6 6
    rw [v6_6, mul_one, h56]
  · change p.1 7 = p.1 5 * v6 7
    rw [v6_7]
    linarith

/-- A vector with zero first component is orthogonal to the standard roots of the first
sublattice. -/
theorem orth_of_first_zero (z : E 8) (j : Fin 7) :
    e8e8Form ((0, z) : E 8 × E 8) (stdRoot false j) = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [stdRoot_false_last, e8e8Form_apply]
    simp
  · rw [stdRoot_false_castSucc, e8e8Form_apply]
    simp

/-- **The shape of `m`**: `m = (±v₆, 2y)` with `y ∈ E₈` of norm 4. -/
theorem m_shape {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false m a u) :
    ∃ (ε : ℚ) (y : E 8), (ε = 1 ∨ ε = -1) ∧ y ∈ e8Lattice ∧ dotForm 8 y y = 4 ∧
      m = (ε • v6, (2 : ℚ) • y) := by
  obtain ⟨k, hk⟩ := first_of_orth m h.m_mem h.m_orth
  -- the second component is twice a lattice vector
  have hdual : (1 / 2 : ℚ) • m.2 ∈ (dotForm 8).dualSubmodule e8Lattice := by
    intro z hz
    have hb : ((0, z) : E 8 × E 8) ∈ e8e8 := (mem_e8e8 _).mpr ⟨e8Lattice.zero_mem, hz⟩
    obtain ⟨n, hn⟩ := h.m_even (0, z) hb (orth_of_first_zero z)
    rw [e8e8Form_apply] at hn
    simp only [map_zero, zero_add] at hn
    refine mem_one_of_int n ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hn]
    ring
  rw [e8_dual] at hdual
  obtain ⟨y, hy⟩ : ∃ y : E 8, y = (1 / 2 : ℚ) • m.2 := ⟨_, rfl⟩
  rw [← hy] at hdual
  obtain ⟨n, hn⟩ := e8Lattice_even y hdual
  have hm2 : m.2 = (2 : ℚ) • y := by
    rw [hy, smul_smul]
    norm_num
  -- the norm
  have hnorm := h.m_m
  rw [e8e8Form_apply, hk, hm2] at hnorm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, v6_norm, hn] at hnorm
  have hint : (3 * k ^ 2 + 4 * n : ℤ) = 11 := by
    have h1 : ((3 * k ^ 2 + 4 * n : ℤ) : ℚ) = 11 := by
      push_cast
      linarith
    exact_mod_cast h1
  have hn0 : 0 ≤ n := by
    have h1 := dotForm_self_nonneg y
    rw [hn] at h1
    have h2 : (0 : ℚ) ≤ n := by linarith
    exact_mod_cast h2
  have hk1 : -1 ≤ k ∧ k ≤ 1 := by
    constructor <;> nlinarith
  obtain ⟨hk1, hk2⟩ := hk1
  have hcases : (k = 1 ∨ k = -1) ∧ n = 2 := by
    interval_cases k <;> omega
  refine ⟨(k : ℚ), y, ?_, hdual, ?_, ?_⟩
  · rcases hcases.1 with h1 | h1 <;> rw [h1] <;> norm_num
  · rw [hn, hcases.2]
    norm_num
  · exact Prod.ext hk hm2

/-! ### Symmetries of the configuration -/

/-- A symmetry: an isometry of `ℚ⁸ × ℚ⁸` that preserves `E₈ × E₈` and the orthogonality to the
standard roots. -/
structure Sym (second : Bool) where
  map : (E 8 × E 8) ≃ₗ[ℚ] (E 8 × E 8)
  iso : ∀ x y, e8e8Form (map x) (map y) = e8e8Form x y
  mem : ∀ x, map x ∈ e8e8 ↔ x ∈ e8e8
  orth : ∀ b, (∀ j, e8e8Form (map b) (stdRoot second j) = 0) ↔
    ∀ j, e8e8Form b (stdRoot second j) = 0

/-- An automorphism of `E₈ ⊕ E₈` which preserves the orthogonality to the standard roots is a
symmetry. -/
def Sym.ofAut {second : Bool} (φ : AutProd)
    (horth : ∀ b, (∀ j, e8e8Form (φ.1 b) (stdRoot second j) = 0) ↔
      ∀ j, e8e8Form b (stdRoot second j) = 0) : Sym second where
  map := φ.1
  iso := φ.isometry
  mem := φ.mem_iff
  orth := horth

/-- The automorphism of `E₈ ⊕ E₈` underlying a symmetry. -/
def Sym.aut {second : Bool} (T : Sym second) : AutProd := ⟨T.map, T.iso, T.mem⟩

/-- A symmetry maps configurations to configurations. -/
theorem IsConfig.map {second : Bool} (T : Sym second) {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig second m a u) :
    IsConfig second (T.map m) (fun i => T.map (a i)) (fun t => T.map (u t)) := by
  have hback : ∀ b : E 8 × E 8, (∀ j, e8e8Form b (stdRoot second j) = 0) →
      ∃ b', T.map b' = b ∧ (∀ j, e8e8Form b' (stdRoot second j) = 0) := by
    intro b hb
    refine ⟨T.map.symm b, by simp, ?_⟩
    apply (T.orth _).mp
    rw [LinearEquiv.apply_symm_apply]
    exact hb
  refine
    { m_mem := (T.mem m).mpr h.m_mem
      a_mem := fun i => (T.mem _).mpr (h.a_mem i)
      u_mem := fun t => (T.mem _).mpr (h.u_mem t)
      m_orth := (T.orth m).mpr h.m_orth
      a_orth := fun i => (T.orth _).mpr (h.a_orth i)
      u_orth := fun t => (T.orth _).mpr (h.u_orth t)
      m_m := by rw [T.iso]; exact h.m_m
      m_a := fun i => by rw [T.iso]; exact h.m_a i
      m_u := fun t => by rw [T.iso]; exact h.m_u t
      m_even := ?_
      a_a := fun i j => by rw [T.iso]; exact h.a_a i j
      a_u := fun i t => by rw [T.iso]; exact h.a_u i t
      u_self := fun t => by rw [T.iso]; exact h.u_self t
      u_u := fun s t hst => by rw [T.iso]; exact h.u_u s t hst
      u_norms := by
        simp only [T.iso]
        exact h.u_norms
      sum := by rw [← map_sum, ← map_sum, ← map_add, h.sum, map_smul]
      frame := ?_ }
  · intro b hb hbo
    obtain ⟨b', rfl, hb'⟩ := hback b hbo
    rw [T.iso]
    exact h.m_even b' ((T.mem b').mp hb) hb'
  · intro b hbo
    obtain ⟨b', rfl, hb'⟩ := hback b hbo
    simp only [T.iso]
    exact h.frame b' hb'

/-- The pairing with a standard root of the first sublattice only involves the first component. -/
theorem e8e8Form_stdRoot_false (b : E 8 × E 8) (j : Fin 7) :
    e8e8Form b (stdRoot false j) = dotForm 8 b.1 (stdRoot false j).1 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [stdRoot_false_last, e8e8Form_apply]
    simp
  · rw [stdRoot_false_castSucc, e8e8Form_apply]
    simp

/-- `−1` on the first factor. -/
def negFirst : Sym false :=
  Sym.ofAut (AutProd.ofPair LatticeAut.neg LatticeAut.refl) fun b => by
    simp only [e8e8Form_stdRoot_false]
    change (∀ j, dotForm 8 (-b.1) (stdRoot false j).1 = 0) ↔ _
    simp only [map_neg, LinearMap.neg_apply, neg_eq_zero]

theorem negFirst_apply (x : E 8 × E 8) : negFirst.map x = (-x.1, x.2) := rfl

/-- An automorphism of `E₈` on the second factor. -/
def onSecond (φ : Aut8) : Sym false :=
  Sym.ofAut (AutProd.ofPair LatticeAut.refl φ) fun b => by
    simp only [e8e8Form_stdRoot_false]
    exact Iff.rfl

theorem onSecond_apply (φ : Aut8) (x : E 8 × E 8) : (onSecond φ).map x = (x.1, φ.1 x.2) := rfl

/-- **Normal form of `m`**: after a symmetry, `m = (v₆, 4e₀)`; the inner products of the
configuration are unchanged. -/
theorem normal_m {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false m a u) :
    ∃ (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8),
      IsConfig false (v6, (4 : ℚ) • e 0) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a i) (a j)) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a i) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) := by
  obtain ⟨ε, y, hε, hy, hy4, hm⟩ := m_shape h
  obtain ⟨φ, hφ⟩ := IntegralLattices.E8NormFour.exists_aut_norm_four y hy hy4
  have h1 := h.map (onSecond φ)
  have hm1 : (onSecond φ).map m = (ε • v6, (4 : ℚ) • e 0) := by
    rw [onSecond_apply, hm]
    refine Prod.ext rfl ?_
    change φ.1 ((2 : ℚ) • y) = (4 : ℚ) • e 0
    rw [map_smul, hφ, smul_smul]
    norm_num
  rw [hm1] at h1
  rcases hε with hε | hε
  · rw [hε, one_smul] at h1
    exact ⟨_, _, h1, fun i j => (onSecond φ).iso _ _, fun i t => (onSecond φ).iso _ _,
      fun s t => (onSecond φ).iso _ _⟩
  · have h2 := h1.map negFirst
    have hm2 : negFirst.map (ε • v6, (4 : ℚ) • e 0) = (v6, (4 : ℚ) • e 0) := by
      rw [negFirst_apply, hε]
      refine Prod.ext ?_ rfl
      change -((-1 : ℚ) • v6) = v6
      rw [neg_smul, one_smul, neg_neg]
    rw [hm2] at h2
    refine ⟨_, _, h2, fun i j => ?_, fun i t => ?_, fun s t => ?_⟩
    · rw [negFirst.iso, (onSecond φ).iso]
    · rw [negFirst.iso, (onSecond φ).iso]
    · rw [negFirst.iso, (onSecond φ).iso]

/-! ### The fixed-vertex vectors -/

/-- **The shape of the fixed-vertex vectors** for `m = (v₆, 4e₀)`: `a_i = (0, z)` with `z ∈ E₈` of
norm 4 and first coordinate 1 (so `z = e₀ ± e_p ± e_q ± e_r`). -/
theorem a_shape {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (i : Fin 3) :
    (a i).1 = 0 ∧ (a i).2 ∈ e8Lattice ∧ dotForm 8 (a i).2 (a i).2 = 4 ∧ (a i).2 0 = 1 := by
  obtain ⟨k, hk⟩ := first_of_orth (a i) (h.a_mem i) (h.a_orth i)
  have hz : (a i).2 ∈ e8Lattice := ((mem_e8e8 _).mp (h.a_mem i)).2
  obtain ⟨n, hn⟩ := e8Lattice_even _ hz
  have hnorm := h.a_a i i
  rw [ite_eq_left rfl, e8e8Form_apply, hk] at hnorm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, v6_norm, hn] at hnorm
  have hint : (3 * k ^ 2 + n : ℤ) = 2 := by
    have h1 : ((3 * k ^ 2 + n : ℤ) : ℚ) = 2 := by
      push_cast
      linarith
    exact_mod_cast h1
  have hn0 : 0 ≤ n := by
    have h1 := dotForm_self_nonneg (a i).2
    rw [hn] at h1
    have h2 : (0 : ℚ) ≤ n := by linarith
    exact_mod_cast h2
  have hk0 : k = 0 := by
    have hb : -1 < k ∧ k < 1 := by
      constructor <;> nlinarith
    omega
  have hn2 : n = 2 := by
    rw [hk0] at hint
    omega
  have hfirst : (a i).1 = 0 := by
    rw [hk, hk0]
    simp
  have hma := h.m_a i
  rw [e8e8Form_apply, hfirst] at hma
  simp only [map_zero, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul] at hma
  rw [dotForm_e_left] at hma
  refine ⟨hfirst, hz, ?_, ?_⟩
  · rw [hn, hn2]
    norm_num
  · linarith

/-! ### The orbit sums -/

/-- **The shape of the orbit sums** for `m = (v₆, 4e₀)`: `u_t = (k v₆, y)` with `k ∈ {0, 1, 2}`,
`y ∈ E₈`, `y₀ = (10 − 3k)/2` and `⟨y, y⟩ = ⟨u_t, u_t⟩ − 6k²`. -/
theorem u_shape {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (t : Fin 17) :
    ∃ k : ℤ, (k = 0 ∨ k = 1 ∨ k = 2) ∧ (u t).1 = (k : ℚ) • v6 ∧ (u t).2 ∈ e8Lattice ∧
      (u t).2 0 = (10 - 3 * (k : ℚ)) / 2 ∧
      dotForm 8 (u t).2 (u t).2 = e8e8Form (u t) (u t) - 6 * (k : ℚ) ^ 2 := by
  obtain ⟨k, hk⟩ := first_of_orth (u t) (h.u_mem t) (h.u_orth t)
  have hy : (u t).2 ∈ e8Lattice := ((mem_e8e8 _).mp (h.u_mem t)).2
  have hmu := h.m_u t
  rw [e8e8Form_apply, hk] at hmu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, v6_norm] at hmu
  rw [dotForm_e_left] at hmu
  have hy0 : (u t).2 0 = (10 - 3 * (k : ℚ)) / 2 := by linarith
  have hnorm : dotForm 8 (u t).2 (u t).2 = e8e8Form (u t) (u t) - 6 * (k : ℚ) ^ 2 := by
    rw [e8e8Form_apply]
    conv_rhs => rw [hk]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, v6_norm]
    ring
  -- the norm of the second component is at least the square of its first coordinate
  have hge : ((u t).2 0) ^ 2 ≤ dotForm 8 (u t).2 (u t).2 := by
    rw [dotForm_self_eight]
    nlinarith [mul_self_nonneg ((u t).2 1), mul_self_nonneg ((u t).2 2),
      mul_self_nonneg ((u t).2 3), mul_self_nonneg ((u t).2 4), mul_self_nonneg ((u t).2 5),
      mul_self_nonneg ((u t).2 6), mul_self_nonneg ((u t).2 7)]
  have hle : e8e8Form (u t) (u t) ≤ 40 := by
    rcases h.u_self t with h1 | h1 <;> rw [h1]; norm_num
  rw [hnorm, hy0] at hge
  have hq : (15 * (k : ℚ) ^ 2 - 30 * k - 60 : ℚ) ≤ 0 := by nlinarith
  have hkb : -1 < k ∧ k < 4 := by
    constructor
    · by_contra hneg
      have h1 : (k : ℚ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
    · by_contra hneg
      have h1 : (4 : ℚ) ≤ k := by exact_mod_cast (by omega : (4 : ℤ) ≤ k)
      nlinarith
  have hk3 : k ≠ 3 := by
    intro h3
    rw [h3] at hge
    norm_num at hge
    linarith
  refine ⟨k, by omega, hk, hy, hy0, hnorm⟩

end SRG88O5O11.Census
