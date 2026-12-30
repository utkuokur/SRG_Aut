import IntegralLattices.E8Automorphisms

/-! # Transitivity of `Aut(E8)` on vectors of norm four

Every lattice vector `x` of norm `4` is moved to `2 e₀` by an automorphism.  Half-integer
`x` has a coordinate `±3/2` (the others `±1/2`): reflecting in the root `x ∓ 2 e_p` gives
`±2 e_p`.  Integer `x` is `±2 e_p`, or has four coordinates `±1`; in the latter case a
half root `r` with `x · r = ±1` exists (`half 8`, or `half 8 - (e a + e j)` with `a` in the
support and `j` outside), and reflecting in it gives a half-integer vector of norm `4`.
Finally `±2 e_p` is moved to `2 e₀` by an even signed permutation. -/

namespace IntegralLattices.E8NormFour

open LinearMap (BilinForm)
open RootLatticeD E8Lattice E8Automorphisms SignedPerm
open scoped BigOperators

/-! ### The roots `half 8 - (e a + e j)` -/

theorem dotForm_e_add_half (a j : Fin 8) : dotForm 8 (e a + e j) (half 8) = 1 := by
  rw [dotForm_half_right]
  simp [e_apply, Finset.sum_add_distrib]

/-- `half 8 - (e a + e j)` is a root for `a ≠ j`. -/
theorem flipRoot_norm (a j : Fin 8) (haj : a ≠ j) :
    dotForm 8 (half 8 - (e a + e j)) (half 8 - (e a + e j)) = 2 := by
  rw [BilinForm.sub_left, BilinForm.sub_right, BilinForm.sub_right, dotForm_half_half,
    (dotForm_isSymm 8).eq (half 8) (e a + e j), dotForm_e_add_half, e_add_norm a j haj]
  norm_num

theorem flipRoot_mem (a j : Fin 8) : half 8 - (e a + e j) ∈ e8Lattice :=
  Submodule.sub_mem _ half8_mem (e_add_mem a j)

/-! ### Moving `±2 e_p` to `2 e₀` -/

theorem exists_aut_double (p : Fin 8) (c : ℚ) (hc : c = 2 ∨ c = -2) :
    ∃ φ : Aut8, φ.1 (c • e p) = (2 : ℚ) • e 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Fin 8, q ≠ p := by
    by_cases h : p = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  obtain ⟨σ, hp, -⟩ := exists_perm_two hq.symm
  rcases hc with rfl | rfl
  · refine ⟨signedPermAut σ (pairSigns 1 1) (pairSigns_even 1 1), ?_⟩
    rw [signedPermAut_apply, signedPerm_smul_e, hp, pairSigns_zero, sgn_one, one_mul]
  · refine ⟨signedPermAut σ (pairSigns (-1) 1) (pairSigns_even (-1) 1), ?_⟩
    rw [signedPermAut_apply, signedPerm_smul_e, hp, pairSigns_zero, sgn_neg_one]
    norm_num

/-! ### The half-integer case -/

theorem int_mul_succ_nonneg (k : ℤ) : 0 ≤ k * (k + 1) := by
  rcases le_or_gt 0 k with h | h <;> nlinarith

theorem int_mul_succ_ge_two (k : ℤ) (h0 : k ≠ 0) (h1 : k ≠ -1) : 2 ≤ k * (k + 1) := by
  rcases le_or_gt 1 k with h | h
  · nlinarith
  · have : k ≤ -2 := by omega
    nlinarith

/-- A half-integer vector of norm four has a coordinate `±3/2`. -/
theorem exists_three_halves (x : E 8) (hh : ∀ i, ∃ k : ℤ, x i = k + 1 / 2)
    (h4 : dotForm 8 x x = 4) : ∃ p : Fin 8, x p = 3 / 2 ∨ x p = -3 / 2 := by
  choose k hk using hh
  have hsq : ∀ i, x i * x i = ((k i * (k i + 1) : ℤ) : ℚ) + 1 / 4 := fun i => by
    rw [hk i]; push_cast; ring
  have hsum : ∑ i, ((k i * (k i + 1) : ℤ) : ℚ) = 2 := by
    have h := h4
    rw [dotForm_apply] at h
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hsumZ : ∑ i, k i * (k i + 1) = 2 := by exact_mod_cast hsum
  by_contra hne
  push Not at hne
  have hzero : ∀ i, k i * (k i + 1) = 0 := by
    intro i
    by_contra hi
    have hge : 2 ≤ k i * (k i + 1) := by
      apply int_mul_succ_ge_two
      · intro h0; apply hi; rw [h0]; ring
      · intro h1; apply hi; rw [h1]; ring
    have hle : k i * (k i + 1) ≤ 2 := by
      rw [← hsumZ]
      exact Finset.single_le_sum (fun j _ => int_mul_succ_nonneg (k j)) (Finset.mem_univ i)
    have heq : k i * (k i + 1) = 2 := le_antisymm hle hge
    have hk' : k i = 1 ∨ k i = -2 := by
      have : (k i - 1) * (k i + 2) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hk' with h | h
    · exact (hne i).1 (by rw [hk i, h]; norm_num)
    · exact (hne i).2 (by rw [hk i, h]; norm_num)
  rw [Finset.sum_eq_zero (fun i _ => hzero i)] at hsumZ
  omega

theorem half_case (x : E 8) (hx : x ∈ e8Lattice) (hh : ∀ i, ∃ k : ℤ, x i = k + 1 / 2)
    (h4 : dotForm 8 x x = 4) : ∃ φ : Aut8, φ.1 x = (2 : ℚ) • e 0 := by
  obtain ⟨p, hp⟩ := exists_three_halves x hh h4
  obtain ⟨s, hs, hxp⟩ : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ x p = 3 / 2 * s := by
    rcases hp with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hxe : dotForm 8 x (e p) = 3 / 2 * s := by rw [dotForm_e_right, hxp]
  have hex : dotForm 8 (e p) x = 3 / 2 * s := by rw [(dotForm_isSymm 8).eq (e p) x, hxe]
  have hee : dotForm 8 (e p) (e p) = 1 := by rw [dotForm_e_right, e_apply]; simp
  have hr_mem : x - (2 * s) • e p ∈ e8Lattice := by
    apply Submodule.sub_mem _ hx
    rcases hs with rfl | rfl
    · rw [show (2 * (1 : ℚ)) = 2 by norm_num, two_smul]
      exact e_add_mem p p
    · rw [show (2 * (-1 : ℚ)) = -2 by norm_num, neg_smul, two_smul]
      exact Submodule.neg_mem _ (e_add_mem p p)
  have hxr : dotForm 8 x (x - (2 * s) • e p) = 1 := by
    rw [BilinForm.sub_right, BilinForm.smul_right, hxe, h4]
    linear_combination (-3) * hss
  have hrr : dotForm 8 (x - (2 * s) • e p) (x - (2 * s) • e p) = 2 := by
    simp only [BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left, BilinForm.smul_right,
      hxe, hex, h4, hee]
    linear_combination (-2) * hss
  have hrefl : reflect (x - (2 * s) • e p) x = (2 * s) • e p := by
    rw [reflect, hxr, one_smul, sub_sub_cancel]
  obtain ⟨ψ, hψ⟩ := exists_aut_double p (2 * s) (by rcases hs with rfl | rfl <;> norm_num)
  refine ⟨LatticeAut.comp ψ (reflectAut _ hr_mem hrr), ?_⟩
  rw [LatticeAut.comp_apply, reflectAut_apply, hrefl, hψ]

/-- Reflecting an integer vector in a half root gives a half-integer vector. -/
theorem half_of_reflect (x r : E 8) (hint : ∀ i, ∃ k : ℤ, x i = k)
    (hr : ∀ i, ∃ q : ℤ, r i = q + 1 / 2) (hε : dotForm 8 x r = 1 ∨ dotForm 8 x r = -1) :
    ∀ i, ∃ k : ℤ, reflect r x i = k + 1 / 2 := by
  intro i
  obtain ⟨k, hk⟩ := hint i
  obtain ⟨q, hq⟩ := hr i
  simp only [reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hq]
  rcases hε with h | h
  · exact ⟨k - q - 1, by rw [h]; push_cast; ring⟩
  · exact ⟨k + q, by rw [h]; push_cast; ring⟩

theorem reflect_case (x : E 8) (hx : x ∈ e8Lattice) (h4 : dotForm 8 x x = 4) (r : E 8)
    (hr : r ∈ e8Lattice) (hr2 : dotForm 8 r r = 2)
    (hhalf : ∀ i, ∃ k : ℤ, reflect r x i = k + 1 / 2) :
    ∃ φ : Aut8, φ.1 x = (2 : ℚ) • e 0 := by
  have hmem := reflect_mem r hr x hx
  have h4' : dotForm 8 (reflect r x) (reflect r x) = 4 := by rw [reflect_isometry r hr2, h4]
  obtain ⟨ψ, hψ⟩ := half_case (reflect r x) hmem hhalf h4'
  exact ⟨LatticeAut.comp ψ (reflectAut r hr hr2), by rw [LatticeAut.comp_apply, reflectAut_apply, hψ]⟩

theorem half_half (i : Fin 8) : ∃ q : ℤ, half 8 i = q + 1 / 2 := ⟨0, by simp [half_apply]⟩

theorem flipRoot_half (a j : Fin 8) (i : Fin 8) :
    ∃ q : ℤ, (half 8 - (e a + e j)) i = q + 1 / 2 := by
  refine ⟨-((if i = a then 1 else 0) + (if i = j then 1 else 0)), ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, half_apply, e_apply]
  split_ifs <;> push_cast <;> ring

/-! ### The integer case -/

theorem integer_case (x : E 8) (hx : x ∈ e8Lattice) (hint : ∀ i, ∃ k : ℤ, x i = k)
    (h4 : dotForm 8 x x = 4) : ∃ φ : Aut8, φ.1 x = (2 : ℚ) • e 0 := by
  choose k hk using hint
  have hsumZ : ∑ i, k i * k i = 4 := by
    have h := h4
    rw [dotForm_apply] at h
    simp only [hk] at h
    exact_mod_cast h
  have hbound : ∀ i, k i * k i ≤ 4 := fun i => by
    rw [← hsumZ]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (k j)) (Finset.mem_univ i)
  by_cases hbig : ∃ p, k p * k p = 4
  · obtain ⟨p, hp⟩ := hbig
    have hk2 : k p = 2 ∨ k p = -2 := by
      have : (k p - 2) * (k p + 2) = 0 := by linear_combination hp
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hothers : ∀ i, i ≠ p → k i = 0 := by
      intro i hi
      have hrest : ∑ j ∈ Finset.univ.erase p, k j * k j = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun j => k j * k j) (Finset.mem_univ p)
        simp only [hsumZ, hp] at this
        linarith
      have h0 : k i * k i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (k j))).mp hrest i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      exact mul_self_eq_zero.mp h0
    have hxeq : x = ((k p : ℤ) : ℚ) • e p := by
      funext i
      rw [Pi.smul_apply, e_apply, hk i]
      by_cases hi : i = p
      · subst hi; simp
      · simp [hi, hothers i hi]
    rw [hxeq]
    exact exists_aut_double p _ (by rcases hk2 with h | h <;> simp [h])
  · push Not at hbig
    have hle1 : ∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1 := fun i => by
      have h := lt_of_le_of_ne (hbound i) (hbig i)
      have hb : -1 ≤ k i ∧ k i ≤ 1 := by constructor <;> nlinarith
      omega
    obtain ⟨a, ha⟩ : ∃ a, k a ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero (fun i _ => by rw [hall i]; ring)] at hsumZ
      omega
    obtain ⟨j, hj⟩ : ∃ j, k j = 0 := by
      by_contra hall
      push Not at hall
      have h1 : ∀ i, 1 ≤ k i * k i := fun i => by
        rcases hle1 i with h | h | h
        · rw [h]; norm_num
        · exact absurd h (hall i)
        · rw [h]; norm_num
      have h8 : ∑ i : Fin 8, (1 : ℤ) ≤ ∑ i, k i * k i := Finset.sum_le_sum (fun i _ => h1 i)
      simp at h8
      omega
    have haj : a ≠ j := fun h => ha (h ▸ hj)
    -- the coordinate sum `S`
    obtain ⟨m, hm⟩ := hx.2
    have hS : ∑ i, x i = 2 * m := hm
    have hSk : ((∑ i, k i : ℤ) : ℚ) = ∑ i, x i := by push_cast; simp [hk]
    have hSZ : ∑ i, k i = 2 * m := by exact_mod_cast hSk.trans hS
    have hxhalf : dotForm 8 x (half 8) = m := by
      rw [dotForm_half_right, hS]; ring
    have hxflip : dotForm 8 x (half 8 - (e a + e j)) = m - k a := by
      rw [BilinForm.sub_right, BilinForm.add_right, dotForm_e_right, dotForm_e_right, hxhalf,
        hk a, hk j, hj]
      push_cast
      ring
    -- bounds on `S`: `k i ≤ k i * k i` and `-(k i * k i) ≤ k i`
    have hup : ∑ i, k i ≤ 4 := by
      rw [← hsumZ]
      exact Finset.sum_le_sum (fun i _ => by rcases hle1 i with h | h | h <;> rw [h] <;> norm_num)
    have hlow : -4 ≤ ∑ i, k i := by
      have : ∑ i, -(k i * k i) ≤ ∑ i, k i :=
        Finset.sum_le_sum (fun i _ => by rcases hle1 i with h | h | h <;> rw [h] <;> norm_num)
      rw [Finset.sum_neg_distrib, hsumZ] at this
      exact this
    by_cases hm1 : m = 1 ∨ m = -1
    · -- reflect in `half 8`
      apply reflect_case x hx h4 (half 8) half8_mem (by norm_num [dotForm_half_half])
      apply half_of_reflect x (half 8) (fun i => ⟨k i, hk i⟩) half_half
      rw [hxhalf]
      rcases hm1 with rfl | rfl <;> norm_num
    · -- `m ∈ {-2, 0, 2}`; reflect in `half 8 - (e a + e j)`
      have hm' : m = 0 ∨ m = 2 ∨ m = -2 := by omega
      apply reflect_case x hx h4 (half 8 - (e a + e j)) (flipRoot_mem a j) (flipRoot_norm a j haj)
      apply half_of_reflect x _ (fun i => ⟨k i, hk i⟩) (flipRoot_half a j)
      rw [hxflip]
      rcases hm' with rfl | rfl | rfl
      · rcases hle1 a with h | h | h
        · left; rw [h]; norm_num
        · exact absurd h ha
        · right; rw [h]; norm_num
      · -- all nonzero coordinates are `1`
        have hka : k a = 1 := by
          have hsq : ∀ i, 0 ≤ k i * k i - k i := fun i => by
            rcases hle1 i with h | h | h <;> rw [h] <;> norm_num
          have hsum0 : ∑ i, (k i * k i - k i) = 0 := by
            rw [Finset.sum_sub_distrib, hsumZ, hSZ]; ring
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hsq i)).mp hsum0 a
            (Finset.mem_univ a)
          rcases hle1 a with h | h | h
          · rw [h] at h0; norm_num at h0
          · exact absurd h ha
          · exact h
        left; rw [hka]; norm_num
      · have hka : k a = -1 := by
          have hsq : ∀ i, 0 ≤ k i * k i + k i := fun i => by
            rcases hle1 i with h | h | h <;> rw [h] <;> norm_num
          have hsum0 : ∑ i, (k i * k i + k i) = 0 := by
            rw [Finset.sum_add_distrib, hsumZ, hSZ]; ring
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hsq i)).mp hsum0 a
            (Finset.mem_univ a)
          rcases hle1 a with h | h | h
          · exact h
          · exact absurd h ha
          · rw [h] at h0; norm_num at h0
        right; rw [hka]; norm_num

/-- **Transitivity on norm-four vectors.** -/
theorem exists_aut_norm_four (x : E 8) (hx : x ∈ e8Lattice) (h4 : dotForm 8 x x = 4) :
    ∃ φ : Aut8, φ.1 x = (2 : ℚ) • e 0 := by
  rcases hx.1 with hint | hhalf
  · exact integer_case x hx hint h4
  · exact half_case x hx hhalf h4

end IntegralLattices.E8NormFour
