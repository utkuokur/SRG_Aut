import SRG88O5O11.CensusNormalII

/-!
# Two fixed-vertex vectors are never congruent modulo `2 (E₈ × E₈)`

`IsConfig.not_tied`: in a census configuration, `(a i − a j)/2` is not a lattice vector for
`i ≠ j`.  Proof: put `b = a i − a j`.  Then `⟨u t, b⟩ = ⟨a i, u t⟩ − ⟨a j, u t⟩ ∈ {−5, 0, 5}`, and it
is even if `b/2` is a lattice vector, so it is 0 for all `t`.  The frame identity on `b` then reads
`16 + 16 = 9 · 8 + (5/2) · 0`.

Consequences for `⟨6⟩ ⊕ E₈`: the triples `tripleI` and `tripleII` (two vectors with the same
support) do not occur (`no_config_I`, `no_config_II`), and `normal_a_III`: after a symmetry the
fixed-vertex vectors are `(0, vec2 (tripleIII i))`, without reordering.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- **Two fixed-vertex vectors are not congruent modulo twice the lattice.** -/
theorem IsConfig.not_tied {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig second m a u) (i j : Fin 3) (hij : i ≠ j) :
    (1 / 2 : ℚ) • (a i - a j) ∉ e8e8 := by
  intro hmem
  -- the inner products with the orbit vectors vanish
  have hu : ∀ t, e8e8Form (u t) (a i - a j) = 0 := by
    intro t
    obtain ⟨n, hn⟩ := e8e8Form_int (h.u_mem t) hmem
    rw [map_smul, smul_eq_mul] at hn
    have h1 : e8e8Form (u t) (a i - a j) = 2 * (n : ℚ) := by linarith
    have h2 : e8e8Form (u t) (a i - a j) = e8e8Form (a i) (u t) - e8e8Form (a j) (u t) := by
      rw [map_sub, e8e8Form_comm (u t) (a i), e8e8Form_comm (u t) (a j)]
    rw [h2] at h1 ⊢
    rcases h.a_u i t with hi | hi <;> rcases h.a_u j t with hj | hj <;> rw [hi, hj] at h1 ⊢
    · norm_num
    · exfalso
      have h3 : ((2 * n : ℤ) : ℚ) = ((-5 : ℤ) : ℚ) := by
        push_cast
        linarith
      have h4 : 2 * n = -5 := by exact_mod_cast h3
      omega
    · exfalso
      have h3 : ((2 * n : ℤ) : ℚ) = ((5 : ℤ) : ℚ) := by
        push_cast
        linarith
      have h4 : 2 * n = 5 := by exact_mod_cast h3
      omega
    · norm_num
  -- the frame identity on `a i − a j`
  have horth : ∀ k, e8e8Form (a i - a j) (stdRoot second k) = 0 := by
    intro k
    rw [map_sub, LinearMap.sub_apply, h.a_orth i k, h.a_orth j k, sub_zero]
  have hfr := h.frame (a i - a j) horth
  have ha : ∀ k, e8e8Form (a k) (a i - a j) =
      (if k = i then 4 else 0) - (if k = j then 4 else 0) := by
    intro k
    rw [map_sub, h.a_a k i, h.a_a k j]
  have hb : e8e8Form (a i - a j) (a i - a j) = 8 := by
    rw [map_sub, e8e8Form_comm (a i - a j) (a i), e8e8Form_comm (a i - a j) (a j), ha i, ha j,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    norm_num
  have hm : e8e8Form m (a i - a j) = 0 := by
    rw [map_sub, h.m_a i, h.m_a j, sub_self]
  have hsum : ∑ k, (e8e8Form (a k) (a i - a j)) ^ 2 = 32 := by
    simp only [ha]
    have hterm : ∀ k : Fin 3, ((if k = i then (4 : ℚ) else 0) - (if k = j then 4 else 0)) ^ 2 =
        (if k = i then 16 else 0) + (if k = j then 16 else 0) := by
      intro k
      by_cases hki : k = i
      · have hkj : k ≠ j := fun hkj => hij (hki.symm.trans hkj)
        simp only [ite_eq_left hki, ite_eq_right hkj]
        norm_num
      · by_cases hkj : k = j
        · simp only [ite_eq_right hki, ite_eq_left hkj]
          norm_num
        · simp only [ite_eq_right hki, ite_eq_right hkj]
          norm_num
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
    norm_num
  simp only [hu, hsum, hb, hm] at hfr
  norm_num at hfr

/-- There is no configuration with a triple whose first two vectors are `t1` and `t2a`. -/
theorem no_config_tied {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (h0 : a 0 = (0, vec2 t1))
    (h1 : a 1 = (0, vec2 t2a)) : False := by
  apply h.not_tied 0 1 (by decide)
  rw [h0, h1, mem_e8e8]
  refine ⟨?_, ?_⟩
  · change (1 / 2 : ℚ) • ((0 : E 8) - 0) ∈ e8Lattice
    simp
  · exact tied_t1_t2a

/-- There is no configuration with the first triple. -/
theorem no_config_I {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (ha : ∀ i, a i = (0, vec2 (tripleI i))) : False :=
  no_config_tied h (ha 0) (ha 1)

/-- There is no configuration with the second triple. -/
theorem no_config_II {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (ha : ∀ i, a i = (0, vec2 (tripleII i))) : False :=
  no_config_tied h (ha 0) (ha 1)

/-- **The normal form of the fixed-vertex vectors in `⟨6⟩ ⊕ E₈`**: after a symmetry (and a
reordering of the fixed vertices) they are `(0, vec2 (tripleIII i))`. -/
theorem normal_a_III {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) :
    ∃ (π : Equiv.Perm (Fin 3)) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8),
      IsConfig false (v6, (4 : ℚ) • e 0) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a (π i)) (a (π j))) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a (π i)) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ∀ i, a' i = (0, vec2 (tripleIII i)) := by
  obtain ⟨π, a', u', h', haa, hau, huu, hcases⟩ := normal_a h
  rcases hcases with hc | hc | hc
  · exact (no_config_I h' hc).elim
  · exact (no_config_II h' hc).elim
  · exact ⟨π, a', u', h', haa, hau, huu, hc⟩

end SRG88O5O11.Census
