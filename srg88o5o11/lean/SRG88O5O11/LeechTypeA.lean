import SRG88O5O11.CoxBlocks
import SRG88O5O11.LeechBridgeLattice

/-!
# A minimal vector of type A in the Leech lattice (neighbour route, step 1)

`no_diag`: there is no `D : Fin 24 → ℤ` with `D i + D k ∈ {0, −2, −4}` for `i ≠ k` and
`D i² + 2 D i − 4 + #{k ≠ i : D i + D k = −2} = 0` for all `i`.  (Odd values: at most one `−3` and one `1`, so at
least 22 values `−1`, but a `−1` needs exactly five partners `−1`.  Even values `0, −2`: a `0` has exactly four
partners `−2` and a `−2` exactly four partners `0`, so 24 = 8.)

`exists_typeA_of_frame`: let `f₀, …, f₂₃` be vectors with `B(fᵢ, fⱼ) = 2 δᵢⱼ` and `fᵢ ± fⱼ ∈ L` (`i ≠ j`), in a lattice
of minimum 4 with `ζ` of order 5 without fixed vectors.  Then some `x = fᵢ ± fⱼ` has `B(x, ζx) = −1`.  Proof: else
`B(x, ζx) ∈ {0, −2}` (the types of a minimal vector), so `tᵢⱼ^± = dᵢ + dⱼ ± σᵢⱼ ∈ {0, −1}` with `dᵢ = B(fᵢ, ζfᵢ)/2`,
`σᵢⱼ = (B(fᵢ, ζfⱼ) + B(fⱼ, ζfᵢ))/2`; `τ = ζ + ζ⁻¹` satisfies `τ² + τ − 1 = 0`, and `B(fᵢ, (τ² + τ − 1) fᵢ) = 0` with
Parseval in the frame gives the equations of `no_diag` for `Dᵢ = 4 dᵢ`.
-/

namespace SRG88O5O11.LeechTypeA

/-! ### The finite core -/

theorem no_diag (D : Fin 24 → ℤ)
    (hpair : ∀ i k, i ≠ k → D i + D k = 0 ∨ D i + D k = -2 ∨ D i + D k = -4)
    (hdiag : ∀ i, D i ^ 2 + 2 * D i - 4 +
      ((Finset.univ.filter fun k => k ≠ i ∧ D i + D k = -2).card : ℤ) = 0) : False := by
  classical
  have hK : ∀ i, 0 ≤ ((Finset.univ.filter fun k => k ≠ i ∧ D i + D k = -2).card : ℤ) :=
    fun i => Nat.cast_nonneg _
  have hrange : ∀ i, -3 ≤ D i ∧ D i ≤ 1 := fun i => by
    have h := hdiag i; have h0 := hK i
    constructor <;> nlinarith
  have hpar : ∀ i k, i ≠ k → (D i - D k) % 2 = 0 := fun i k hik => by
    rcases hpair i k hik with h | h | h <;> omega
  by_cases hodd : D 0 % 2 = 1
  · -- odd values: −3, −1, 1
    have hall : ∀ i, D i = -3 ∨ D i = -1 ∨ D i = 1 := fun i => by
      by_cases hi : i = 0
      · subst hi; have := hrange 0; omega
      · have := hpar i 0 hi; have := hrange i; omega
    have h3 : (Finset.univ.filter fun i => D i = -3).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hab; rcases hpair a b hab with h | h | h <;> omega
    have h1 : (Finset.univ.filter fun i => D i = 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hab; rcases hpair a b hab with h | h | h <;> omega
    have hsplit : (Finset.univ : Finset (Fin 24)) ⊆ (Finset.univ.filter fun i => D i = -3) ∪
        (Finset.univ.filter fun i => D i = -1) ∪ (Finset.univ.filter fun i => D i = 1) := by
      intro i _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hall i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hc := Finset.card_le_card hsplit
    have hu1 := Finset.card_union_le ((Finset.univ.filter fun i => D i = -3) ∪
      (Finset.univ.filter fun i => D i = -1)) (Finset.univ.filter fun i => D i = 1)
    have hu2 := Finset.card_union_le (Finset.univ.filter fun i => D i = -3)
      (Finset.univ.filter fun i => D i = -1)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hm : 22 ≤ (Finset.univ.filter fun i => D i = -1).card := by omega
    obtain ⟨i, hi⟩ : (Finset.univ.filter fun i => D i = -1).Nonempty :=
      Finset.card_pos.1 (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have heq : (Finset.univ.filter fun k => k ≠ i ∧ D i + D k = -2) =
        (Finset.univ.filter fun k => D k = -1).erase i := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    have hd := hdiag i
    rw [heq, Finset.card_erase_of_mem (by simp [hi]), hi] at hd
    push_cast at hd
    omega
  · -- even values: −2, 0
    have hall : ∀ i, D i = -2 ∨ D i = 0 := fun i => by
      by_cases hi : i = 0
      · subst hi; have := hrange 0; omega
      · have := hpar i 0 hi; have := hrange i; omega
    set A0 := Finset.univ.filter fun i => D i = 0
    set A2 := Finset.univ.filter fun i => D i = -2
    have hpart : A0.card + A2.card = 24 := by
      have : A0 ∪ A2 = Finset.univ := by
        ext i; simp only [A0, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases hall i with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hdisj : Disjoint A0 A2 := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj, this, Finset.card_univ, Fintype.card_fin]
    have hz : ∀ i, D i = 0 → A2.card = 4 := fun i hi => by
      have heq : (Finset.univ.filter fun k => k ≠ i ∧ D i + D k = -2) = A2 := by
        ext k
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h2⟩; omega
        · intro h; exact ⟨fun e => by subst e; omega, by omega⟩
      have hd := hdiag i
      rw [heq, hi] at hd
      omega
    have ht : ∀ i, D i = -2 → A0.card = 4 := fun i hi => by
      have heq : (Finset.univ.filter fun k => k ≠ i ∧ D i + D k = -2) = A0 := by
        ext k
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h2⟩; omega
        · intro h; exact ⟨fun e => by subst e; omega, by omega⟩
      have hd := hdiag i
      rw [heq, hi] at hd
      omega
    rcases hall 0 with h0 | h0
    · have := ht 0 h0
      obtain ⟨j, hj⟩ : A0.Nonempty := Finset.card_pos.1 (by omega)
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have := hz j hj
      omega
    · have := hz 0 h0
      obtain ⟨j, hj⟩ : A2.Nonempty := Finset.card_pos.1 (by omega)
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have := ht j hj
      omega

/-! ### The frame argument -/

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular SRG88O5O11.ZetaComponents SRG88O5O11.CoxBlocks

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

section Frame

variable (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) (hroot : ∀ x ∈ L, B x x ≠ 2)
include h hz hroot

omit hz in
/-- Minimum 4. -/
theorem four_le {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) : 4 ≤ B y y := by
  obtain ⟨m, hm⟩ := h.2.2.2.1 y hy
  have hpos : 0 < B y y := by
    have := h.2.2.1 y hy0; rwa [LinearMap.BilinMap.toQuadraticMap_apply] at this
  have h2 := hroot y hy
  rw [hm] at hpos h2 ⊢
  have : (1 : ℚ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℚ) < m)
    exact_mod_cast this
  have : (m : ℚ) ≠ 1 := fun e => h2 (by rw [e]; norm_num)
  have : (2 : ℚ) ≤ m := by
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast ‹(1 : ℚ) ≤ m›
    have hm2 : m ≠ 1 := fun e => this (by rw [e]; norm_num)
    exact_mod_cast (by omega : (2 : ℤ) ≤ m)
  linarith

/-- **The types of a minimal vector**: `B(x, ζx) ∈ {0, −1, −2}`. -/
theorem min_types {x : E} (hx : x ∈ L) (hx4 : B x x = 4) :
    B x (ζ x) = 0 ∨ B x (ζ x) = -1 ∨ B x (ζ x) = -2 := by
  have hsym := h.2.1
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx4
  obtain ⟨a, ha⟩ := Submodule.mem_one.mp (h.integral hx _ (hz.mem _ hx))
  obtain ⟨b, hb⟩ := Submodule.mem_one.mp (h.integral hx _ (it_mem hz 2 hx))
  have ha' : B x (ζ x) = a := ha.symm
  have hb' : B x ((⇑ζ)^[2] x) = b := hb.symm
  have hs := pair_sum hz hsym x
  rw [hx4, ha', hb'] at hs
  have hζ2 : B (ζ x) (ζ x) = 4 := by rw [hz.isom, hx4]
  have hζ22 : B ((⇑ζ)^[2] x) ((⇑ζ)^[2] x) = 4 := by rw [isom_iterate hz, hx4]
  have hs1 : B (ζ x) x = a := by rw [hsym.eq, ha']
  have hs2 : B ((⇑ζ)^[2] x) x = b := by rw [hsym.eq, hb']
  have n1 := four_le h hroot (L.sub_mem hx (hz.mem _ hx))
    (fun e => hx0 (hz.nofix x (sub_eq_zero.1 e).symm))
  have n2 := four_le h hroot (L.add_mem hx (hz.mem _ hx))
    (fun e => hx0 (neg_one_zero hz (by rw [add_comm] at e; exact eq_neg_of_add_eq_zero_left e)))
  have n3 := four_le h hroot (L.sub_mem hx (it_mem hz 2 hx))
    (fun e => hx0 (two_fix_zero hz (sub_eq_zero.1 e).symm))
  have n4 := four_le h hroot (L.add_mem hx (it_mem hz 2 hx))
    (fun e => hx0 (two_neg_zero hz (by rw [add_comm] at e; exact eq_neg_of_add_eq_zero_left e)))
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hx4, hζ2, hζ22, ha', hb',
    hs1, hs2] at n1 n2 n3 n4
  have i1 : a ≤ 2 := by exact_mod_cast (by linarith : (a : ℚ) ≤ 2)
  have i2 : -2 ≤ a := by exact_mod_cast (by linarith : (-2 : ℚ) ≤ a)
  have i3 : b ≤ 2 := by exact_mod_cast (by linarith : (b : ℚ) ≤ 2)
  have i4 : -2 ≤ b := by exact_mod_cast (by linarith : (-2 : ℚ) ≤ b)
  have i5 : a + b = -2 := by exact_mod_cast (by linarith : (a : ℚ) + b = -2)
  rw [ha']
  have : a = 0 ∨ a = -1 ∨ a = -2 := by omega
  rcases this with e | e | e <;> rw [e] <;> norm_num

omit h hz hroot in
theorem three_idx : ∀ i : Fin 24, ∃ j k : Fin 24, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide

/-- **A type-A vector from an orthogonal frame.** -/
theorem exists_typeA_of_frame (f : Fin 24 → E) (hf : ∀ i j, B (f i) (f j) = if i = j then 2 else 0)
    (hfL : ∀ i j, i ≠ j → f i + f j ∈ L ∧ f i - f j ∈ L) :
    ∃ x ∈ L, B x x = 4 ∧ B x (ζ x) = -1 := by
  classical
  have hsym := h.2.1
  by_contra hno
  push Not at hno
  set P : Fin 24 → Fin 24 → ℚ := fun i k => B (f i) (ζ (f k)) with hP
  -- the frame spans
  have : FiniteDimensional ℚ E := Module.Finite.of_basis (IntegralLattices.LatticeGramBasis.qbasis h)
  have hdim : Module.finrank ℚ E = 24 := by rw [← integer_finrank L h.1, h.2.2.2.2.2]
  have hli : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun y => B y (f j)) hc
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hf,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero,
      LinearMap.zero_apply] at this
    linarith
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hdim])
  have horth : ∀ x : E, (∀ k, B x (f k) = 0) → x = 0 := by
    intro x hx
    have hle : Submodule.span ℚ (Set.range f) ≤ LinearMap.ker (B x) :=
      Submodule.span_le.2 fun y ⟨k, hk⟩ => by rw [← hk]; exact hx k
    rw [hspan] at hle
    have hxx : B x x = 0 := hle Submodule.mem_top
    exact h.2.2.1.anisotropic _ (by rw [LinearMap.BilinMap.toQuadraticMap_apply]; exact hxx)
  have hpars : ∀ y : E, B y y = ∑ k, (B y (f k)) ^ 2 / 2 := by
    intro y
    have hy : y = ∑ k, (B y (f k) / 2) • f k := by
      rw [← sub_eq_zero]; apply horth; intro k
      simp only [map_sub, LinearMap.sub_apply, map_sum, map_smul, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, hf, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    calc B y y = B (∑ k, (B y (f k) / 2) • f k) y := by rw [← hy]
      _ = ∑ k, (B y (f k)) ^ 2 / 2 := by
        simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsym.eq (f k) y]; ring
  -- the identity `Σ_k T_ik² + T_ii − 1 = 0`, `T_ik = (P i k + P k i)/2`
  have hT : ∀ i, ∑ k, ((P i k + P k i) / 2) ^ 2 + P i i - 1 = 0 := by
    intro i
    set u := f i
    set w := ζ u + (⇑ζ)^[4] u with hw
    have h4u : (⇑ζ)^[4] u = -(u + ζ u + (⇑ζ)^[2] u + (⇑ζ)^[3] u) := it_four hz u
    have hτ : ζ w + (⇑ζ)^[4] w + w - u = 0 := by
      have e1 : ζ w = (⇑ζ)^[2] u + u := by
        rw [hw, map_add, ← Function.iterate_succ_apply' (⇑ζ) 4 u, hz.pow5]
        rfl
      have e2 : (⇑ζ)^[4] w = u + (⇑ζ)^[3] u := by
        rw [hw, it_add', show ζ u = (⇑ζ)^[1] u from rfl, it_comp, it_comp, it_mod hz (4 + 1),
          it_mod hz (4 + 4)]
        rfl
      rw [e1, e2, hw, h4u]; abel
    have hB := congrArg (B u) hτ
    rw [map_zero] at hB
    simp only [map_sub, map_add] at hB
    -- `B(u, ζw) + B(u, ζ⁴w) = B(w, w)`
    have hA : B u (ζ w) + B u ((⇑ζ)^[4] w) = B w w := by
      have a1 : B u (ζ w) = B ((⇑ζ)^[4] u) w := by
        rw [B_it_left hz 4 u w, it_mod hz]; rfl
      have a2 : B u ((⇑ζ)^[4] w) = B (ζ u) w := by
        have := B_it_left hz 1 u w
        exact this.symm
      rw [a1, a2, hw]
      simp only [map_add, LinearMap.add_apply]; ring
    have huw : B u w = 2 * P i i := by
      rw [hw, map_add, pair_four hz hsym]; simp only [hP]; ring
    have hww := hpars w
    have hwk : ∀ k, B w (f k) = P i k + P k i := by
      intro k
      rw [hw, map_add, LinearMap.add_apply, hsym.eq (ζ u) (f k)]
      have : B ((⇑ζ)^[4] u) (f k) = B u (ζ (f k)) := by
        rw [B_it_left hz 4, it_mod hz]; rfl
      rw [this]; simp only [hP, u]; ring
    have huu : B u u = 2 := by rw [hf]; simp
    simp only [hwk] at hww
    have : B w w + B u w - 2 = 0 := by linarith
    rw [hww, huw] at this
    have e : ∀ k, (P i k + P k i) ^ 2 / 2 = 2 * ((P i k + P k i) / 2) ^ 2 := fun k => by ring
    simp only [e, ← Finset.mul_sum] at this
    linarith
  -- the two vectors `f i ± f k`
  have hpm : ∀ i k, i ≠ k →
      (P i i + P k k + (P i k + P k i) = 0 ∨ P i i + P k k + (P i k + P k i) = -2) ∧
      (P i i + P k k - (P i k + P k i) = 0 ∨ P i i + P k k - (P i k + P k i) = -2) := by
    intro i k hik
    have hki : k ≠ i := Ne.symm hik
    have n1 : B (f i + f k) (f i + f k) = 4 := by
      simp only [map_add, LinearMap.add_apply, hf, ite_eq_right hik, ite_eq_right hki]; norm_num
    have n2 : B (f i - f k) (f i - f k) = 4 := by
      simp only [map_sub, LinearMap.sub_apply, hf, ite_eq_right hik, ite_eq_right hki]; norm_num
    have z1 : B (f i + f k) (ζ (f i + f k)) = P i i + P k k + (P i k + P k i) := by
      simp only [map_add, LinearMap.add_apply, hP]; ring
    have z2 : B (f i - f k) (ζ (f i - f k)) = P i i + P k k - (P i k + P k i) := by
      simp only [map_sub, LinearMap.sub_apply, hP]; ring
    have t1 := min_types h hz hroot (hfL i k hik).1 n1
    have t2 := min_types h hz hroot (hfL i k hik).2 n2
    have u1 := hno _ (hfL i k hik).1 n1
    have u2 := hno _ (hfL i k hik).2 n2
    rw [z1] at t1 u1; rw [z2] at t2 u2
    constructor
    · rcases t1 with e | e | e
      · exact Or.inl e
      · exact absurd e u1
      · exact Or.inr e
    · rcases t2 with e | e | e
      · exact Or.inl e
      · exact absurd e u2
      · exact Or.inr e
  set D : Fin 24 → ℚ := fun i => 2 * P i i with hD
  have hE : ∀ i k, i ≠ k → ∃ e : ℤ, D i + D k = -2 * e ∧ (e = 0 ∨ e = 1 ∨ e = 2) := by
    intro i k hik
    obtain ⟨h1, h2⟩ := hpm i k hik
    simp only [hD]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, by push_cast; linarith, Or.inl rfl⟩
    · exact ⟨1, by push_cast; linarith, Or.inr (Or.inl rfl)⟩
    · exact ⟨1, by push_cast; linarith, Or.inr (Or.inl rfl)⟩
    · exact ⟨2, by push_cast; linarith, Or.inr (Or.inr rfl)⟩
  have hTsq : ∀ i k, i ≠ k →
      ((P i k + P k i) / 2) ^ 2 = if D i + D k = -2 then 1 / 4 else 0 := by
    intro i k hik
    obtain ⟨h1, h2⟩ := hpm i k hik
    simp only [hD]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [ite_eq_right (by intro e; linarith)]
      have : P i k + P k i = 0 := by linarith
      rw [this]; norm_num
    · rw [ite_eq_left (by linarith)]
      have : P i k + P k i = 1 := by linarith
      rw [this]; norm_num
    · rw [ite_eq_left (by linarith)]
      have : P i k + P k i = -1 := by linarith
      rw [this]; norm_num
    · rw [ite_eq_right (by intro e; linarith)]
      have : P i k + P k i = 0 := by linarith
      rw [this]; norm_num
  have hint : ∀ i, ∃ n : ℤ, D i = n := by
    intro i
    obtain ⟨j, k, hji, hki, hjk⟩ := three_idx i
    obtain ⟨e1, he1, -⟩ := hE i j hji.symm
    obtain ⟨e2, he2, -⟩ := hE i k hki.symm
    obtain ⟨e3, he3, -⟩ := hE j k hjk
    exact ⟨-(e1 + e2 - e3), by push_cast; linarith⟩
  choose n hn using hint
  apply no_diag n
  · intro i k hik
    obtain ⟨e, he, he'⟩ := hE i k hik
    rw [hn, hn] at he
    have : n i + n k = -2 * e := by exact_mod_cast he
    omega
  · intro i
    have h1 := hT i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ k ∈ Finset.univ.erase i, ((P i k + P k i) / 2) ^ 2 =
        ((Finset.univ.filter fun k => k ≠ i ∧ n i + n k = -2).card : ℚ) / 4 := by
      rw [Finset.sum_congr rfl fun k hk => hTsq i k (Finset.ne_of_mem_erase hk).symm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have : (Finset.univ.erase i).filter (fun k => D i + D k = -2) =
          Finset.univ.filter fun k => k ≠ i ∧ n i + n k = -2 := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, hn]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
      rw [this]; ring
    rw [h2] at h1
    have hii : P i i = n i / 2 := by have := hn i; simp only [hD] at this; linarith
    rw [show (P i i + P i i) / 2 = P i i by ring, hii] at h1
    have : ((n i ^ 2 + 2 * n i - 4 +
        ((Finset.univ.filter fun k => k ≠ i ∧ n i + n k = -2).card : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast; linarith
    exact_mod_cast this

end Frame

/-! ### The frame in the Leech coordinates -/

section Leech

open SpherePacking.Dim24 SRG88O5O11.LeechBridge

/-- `q_i M = 8 e_i` (`tools/srg88/leech/blocks/frame_q.py`). -/
def qL : List (List ℤ) := [
[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[5, -2, -2, -2, -2, -2, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[5, -2, -2, -2, 0, 0, 0, 0, -2, -2, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[5, -2, 0, 0, -2, -2, 0, 0, -2, -2, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[5, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-7, 4, 4, 2, 0, 2, 2, -4, 0, 2, 2, -4, -2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
[-1, 2, 0, 2, 0, 2, 2, -4, -2, -2, 0, 0, 0, 0, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0],
[5, 0, 0, -2, -2, -2, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, 4, 0, 0, 0, 0, 0],
[-1, 0, 2, 2, -2, 0, -2, 0, 0, 2, 2, -4, 0, 0, 0, 0, -2, 0, 0, 4, 0, 0, 0, 0],
[7, -2, -2, -2, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 4, 0, 0, 0],
[-7, 2, 2, 0, 4, 0, -2, 4, 4, 2, 0, 0, 2, -4, 0, 0, 2, -4, 0, 0, -4, 4, 0, 0],
[-13, 2, 4, 4, 6, 2, 2, 0, 4, 0, 2, 0, 2, 0, -4, 0, 2, 0, -4, 0, -4, 0, 4, 0],
[11, -4, -6, -4, 0, -2, 0, 0, 2, -2, -2, 4, 2, 0, 0, -4, 2, 0, 0, -4, 4, -4, -4, 8]]

def qv (i k : Fin 24) : ℤ := (qL.getD i []).getD k 0

set_option maxRecDepth 100000 in
theorem qv_M : ∀ i m : Fin 24, ∑ k, qv i k * leechGeneratorMatrixInt k m = if m = i then 8 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem qv_par : ∀ i k : Fin 24, (qv i k - qv 0 k) % 2 = 0 := by decide +kernel

/-- **The Leech lattice with `ζ` has a minimal vector of type A.** -/
theorem exists_typeA (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ)
    (hroot : ∀ x ∈ L, B x x ≠ 2) : ∃ x ∈ L, B x x = 4 ∧ B x (ζ x) = -1 := by
  classical
  obtain ⟨b, hbL, -, hgram⟩ := exists_leech_basis h hroot
  set f : Fin 24 → E := fun i => (1 / 2 : ℚ) • ∑ k, (qv i k : ℚ) • b k with hfdef
  have hBsum : ∀ c c' : Fin 24 → ℚ, B (∑ k, c k • b k) (∑ l, c' l • b l) =
      (∑ m, (∑ k, c k * (leechGeneratorMatrixInt k m : ℚ)) *
        (∑ l, c' l * (leechGeneratorMatrixInt l m : ℚ))) / 8 := by
    intro c c'
    have e1 : B (∑ k, c k • b k) (∑ l, c' l • b l) = ∑ k, ∑ l, c k * c' l * leechGram k l := by
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, hgram, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    have key : ∀ F : Fin 24 → Fin 24 → Fin 24 → ℚ,
        ∑ m, ∑ k, ∑ l, F k l m = ∑ k, ∑ l, ∑ m, F k l m := by
      intro F; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    calc B (∑ k, c k • b k) (∑ l, c' l • b l)
        = ∑ k, ∑ l, ∑ m, c k * c' l * ((leechGeneratorMatrixInt k m : ℚ) *
            (leechGeneratorMatrixInt l m : ℚ)) / 8 := by
          rw [e1]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [leechGram, Matrix.of_apply]
          push_cast
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      _ = ∑ m, ∑ k, ∑ l, c k * c' l * ((leechGeneratorMatrixInt k m : ℚ) *
            (leechGeneratorMatrixInt l m : ℚ)) / 8 := (key _).symm
      _ = _ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  have hqM : ∀ i m, (∑ k, (qv i k : ℚ) * (leechGeneratorMatrixInt k m : ℚ)) =
      if m = i then 8 else 0 := fun i m => by
    have := qv_M i m
    split_ifs at this ⊢ <;> exact_mod_cast this
  refine exists_typeA_of_frame h hz hroot f (fun i j => ?_) (fun i j hij => ?_)
  · simp only [hfdef, map_smul, LinearMap.smul_apply, smul_eq_mul, hBsum, hqM]
    rw [Finset.sum_eq_single i (fun m _ hm => by rw [ite_eq_right hm, zero_mul]) (by simp)]
    by_cases hij : i = j
    · subst hij; norm_num
    · simp [hij]
  · have hc : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → f i + (σ : ℚ) • f j ∈ L := by
      intro σ hσ
      have hev : ∀ k, ∃ n : ℤ, qv i k + σ * qv j k = 2 * n := fun k => by
        have a := qv_par i k; have b := qv_par j k
        rcases hσ with rfl | rfl
        · exact ⟨(qv i k + qv j k) / 2, by omega⟩
        · exact ⟨(qv i k - qv j k) / 2, by omega⟩
      choose n hn using hev
      have : f i + (σ : ℚ) • f j = ∑ k, ((n k : ℤ) : ℚ) • b k := by
        simp only [hfdef, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have := hn k
        have : ((qv i k : ℚ) + σ * qv j k) = 2 * n k := by exact_mod_cast this
        linarith
      rw [this]
      refine L.sum_mem fun k _ => ?_
      rw [Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (hbL k)
    constructor
    · simpa using hc 1 (Or.inl rfl)
    · have := hc (-1) (Or.inr rfl)
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at this
      rwa [← sub_eq_add_neg] at this

end Leech

end SRG88O5O11.LeechTypeA
