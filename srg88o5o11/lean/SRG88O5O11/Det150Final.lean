import SRG88O5O11.Det150Frame

/-!
# Determinant 150 is impossible: the Gauss sum argument

Generic lemmas on `F₅¹⁶` with `B₅(x, y) = 4 Σ xᵢ yᵢ` and `q₅ = 3 B₅` (`q₅(x + y) = q₅ x + q₅ y + B₅ x y`):

* `iso_reduction`: for a totally isotropic subspace `I`, `Σ_{F₅¹⁶} χ(q₅) = Σ_{I^⊥} χ(q₅)`;
* `sum_comp_hom`: for an additive map `f : P → F₅¹⁶`, `Σ_P h ∘ f = |ker f| · Σ_{range f} h`.
-/

namespace SRG88O5O11.Det150

open SRG88O5O11.FivePlane

abbrev V5 := Fin 16 → ZMod 5

theorem B5_comm (x y : V5) : B5 x y = B5 y x := by
  simp only [B5, mul_comm (x _) (y _)]

theorem B5_add_left (x y z : V5) : B5 (x + y) z = B5 x z + B5 y z := by
  simp only [B5, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem B5_add_right (x y z : V5) : B5 x (y + z) = B5 x y + B5 x z := by
  simp only [B5, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem B5_smul_left (c : ZMod 5) (x y : V5) : B5 (c • x) y = c * B5 x y := by
  unfold B5
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem B5_smul_right (c : ZMod 5) (x y : V5) : B5 x (c • y) = c * B5 x y := by
  rw [B5_comm, B5_smul_left, B5_comm]

theorem B5_zero_left (y : V5) : B5 0 y = 0 := by simp [B5]

theorem B5_zero_right (x : V5) : B5 x 0 = 0 := by simp [B5]

theorem B5_sum_left {ι : Type*} (s : Finset ι) (f : ι → V5) (y : V5) :
    B5 (∑ i ∈ s, f i) y = ∑ i ∈ s, B5 (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B5_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, B5_add_left, ih]

theorem q5_add (x y : V5) : q5 (x + y) = q5 x + q5 y + B5 x y := by
  unfold q5
  rw [B5_add_left, B5_add_right, B5_add_right, B5_comm y x]
  have h6 : (6 : ZMod 5) = 1 := by decide
  linear_combination (B5 x y) * h6

/-- Orthogonality extends from generators to spans. -/
theorem B5_span {S T : Set V5} (h : ∀ g ∈ S, ∀ k ∈ T, B5 g k = 0) :
    ∀ y ∈ Submodule.span (ZMod 5) S, ∀ z ∈ Submodule.span (ZMod 5) T, B5 y z = 0 := by
  intro y hy z hz
  induction hz using Submodule.span_induction with
  | mem k hk =>
    induction hy using Submodule.span_induction with
    | mem g hg => exact h g hg k hk
    | zero => exact B5_zero_left k
    | add y₁ y₂ _ _ h₁ h₂ => rw [B5_add_left, h₁, h₂, add_zero]
    | smul c y _ h₁ => rw [B5_smul_left, h₁, mul_zero]
  | zero => exact B5_zero_right y
  | add z₁ z₂ _ _ h₁ h₂ => rw [B5_add_right, h₁, h₂, add_zero]
  | smul c z _ h₁ => rw [B5_smul_right, h₁, mul_zero]

theorem exists_inv5 : ∀ k : ZMod 5, k ≠ 0 → ∃ j, j * k = 1 := by decide

theorem chi_eq_one_iff (k : ZMod 5) : FivePlane.chi k = 1 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    apply chi_ne_one
    ext c
    rw [one_apply]
    obtain ⟨j, hj⟩ := exists_inv5 k hk
    have hc : c = (c * j) * k := by rw [mul_assoc, hj, mul_one]
    have hk' : FivePlane.chi ((c * j).val • k) = 1 := by
      rw [AddChar.map_nsmul_eq_pow, h, one_pow]
    rw [hc, ← hk']
    congr 1
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  · rintro rfl
    exact AddChar.map_zero_eq_one _

open Classical in
/-- **Isotropic reduction of the Gauss sum.** -/
theorem iso_reduction (I : Submodule (ZMod 5) V5) (hI : ∀ y ∈ I, ∀ z ∈ I, B5 y z = 0) :
    ∑ x, FivePlane.chi (q5 x) =
      ∑ x ∈ Finset.univ.filter (fun x : V5 => ∀ y ∈ I, B5 x y = 0), FivePlane.chi (q5 x) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hq : ∀ i : I, q5 (i : V5) = 0 := by
    intro i
    unfold q5
    rw [hI i i.2 i i.2, mul_zero]
  -- the character sum over `I`
  have hchar : ∀ x : V5, ∑ i : I, FivePlane.chi (B5 x i) =
      if (∀ y ∈ I, B5 x y = 0) then (Fintype.card I : ℂ) else 0 := by
    intro x
    split_ifs with hx
    · rw [Finset.sum_congr rfl (fun i _ => by rw [hx i i.2, AddChar.map_zero_eq_one]),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · push Not at hx
      obtain ⟨y, hy, hxy⟩ := hx
      let f : I →+ ZMod 5 :=
        { toFun := fun i => B5 x i
          map_zero' := B5_zero_right x
          map_add' := fun i j => B5_add_right x i j }
      let ψ : AddChar I ℂ := FivePlane.chi.compAddMonoidHom f
      have hψ : ψ ≠ 1 := by
        intro h
        have h1 : ψ ⟨y, hy⟩ = 1 := by rw [h, one_apply]
        exact hxy ((chi_eq_one_iff _).mp h1)
      exact AddChar.sum_eq_zero_of_ne_one hψ
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by
    have : 0 < Fintype.card I := Fintype.card_pos
    exact_mod_cast this.ne'
  have key : (Fintype.card I : ℂ) * ∑ x, FivePlane.chi (q5 x) =
      (Fintype.card I : ℂ) * ∑ x ∈ Finset.univ.filter (fun x : V5 => ∀ y ∈ I, B5 x y = 0),
        FivePlane.chi (q5 x) := by
    calc (Fintype.card I : ℂ) * ∑ x, FivePlane.chi (q5 x)
        = ∑ i : I, ∑ x, FivePlane.chi (q5 (x + i)) := by
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro i _
          exact (Fintype.sum_equiv (Equiv.addRight (i : V5)) _ _ (fun x => rfl)).symm
      _ = ∑ x, FivePlane.chi (q5 x) * ∑ i : I, FivePlane.chi (B5 x i) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [q5_add, hq i, add_zero, AddChar.map_add_eq_mul]
      _ = ∑ x, (if (∀ y ∈ I, B5 x y = 0) then (Fintype.card I : ℂ) * FivePlane.chi (q5 x)
            else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hchar x]
          split_ifs <;> ring
      _ = _ := by
          rw [← Finset.sum_filter, Finset.mul_sum]
  exact mul_left_cancel₀ hcard key

open Classical in
/-- **A sum over a finite group through an additive map**: `|ker f|` times the sum over the range. -/
theorem sum_comp_hom {P : Type*} [AddCommGroup P] [Fintype P] (f : P →+ V5) (h : V5 → ℂ) :
    ∑ p, h (f p) = ((Finset.univ.filter fun p => f p = 0).card : ℂ) *
      ∑ y ∈ Finset.univ.filter (fun y => y ∈ Set.range f), h y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun p => f p) (fun p => h (f p))]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_congr rfl (g := fun _ => h y) (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
    Finset.sum_const, nsmul_eq_mul]
  split_ifs with hy
  · rw [AddMonoidHom.card_fiber_eq_of_mem_range f hy ⟨0, map_zero f⟩]
  · have h0 : (Finset.univ.filter fun p => f p = y) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ hp
      exact hy ⟨p, hp⟩
    rw [h0, Finset.card_empty]
    simp

section Assembly

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (bilin_zsmul_right)
open IntegralLattices SRG88O5O11.Census

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} (hB : B.IsSymm)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x) {Λ₀ : Submodule ℤ V} {s : Fin 7 → V} {m : V}
  {a : Fin 3 → V} {u : Fin 17 → V} (hc : IsConfig150 B Λ₀ s m a u)
  (hs : ∀ j, s j ∈ Λ₀) (hsG : ∀ j k, B (s j) (s k) = ComplementA4A2.gram j k)
  (hint : ∀ x ∈ Λ₀, ∀ y ∈ Λ₀, ∃ n : ℤ, B x y = n)
  (red : Λ₀ →+ (Fin 16 → ZMod 5))
  (hred : ∀ x y : Λ₀, ∀ n : ℤ, B x y = n → B5 (red x) (red y) = n)

include hred in
theorem B5_red_zero (x y : Λ₀) (n : ℤ) (h : B x y = 5 * n) : B5 (red x) (red y) = 0 := by
  rw [hred x y (5 * n) (by rw [h]; push_cast; ring)]
  push_cast
  have : (5 : ZMod 5) = 0 := by decide
  rw [this, zero_mul]

set_option maxHeartbeats 4000000 in
include hB hpos hc hs hsG hint hred in
/-- **No census configuration of determinant 150** (given a reduction map onto `F₅¹⁶`). -/
theorem no_config150 (hsurj : Function.Surjective red) : False := by
  classical
  set I := Isp hc hs red with hIdef
  -- notation for the reduced vectors
  set r : Fin 7 → V5 := fun j => red (sL hs j) with hr
  set ra : Fin 3 → V5 := fun k => red (aL hc k) with hra
  set ru : Fin 17 → V5 := fun t => red (uL hc t) with hru
  set rz : V5 := red (zL hs) with hrz
  have hsv : ∀ (j k : Fin 7) (n : ℤ), ComplementA4A2.gram j k = n → B5 (r j) (r k) = n :=
    fun j k n h => hred _ _ n ((hsG j k).trans h)
  -- inner products in the lattice that vanish modulo 5
  have hBsu : ∀ j t, B (s j) (u t) = 0 := fun j t => by rw [hB.eq, hc.u_orth]
  have hBsa : ∀ j k, B (s j) (a k) = 0 := fun j k => by rw [hB.eq, hc.a_orth]
  have hBuz : ∀ t, B (u t) (zL hs : V) = 0 := by
    intro t
    simp only [zL, sL, Submodule.coe_add, Submodule.coe_smul, map_add, bilin_zsmul_right,
      hc.u_orth]
    norm_num
  have hBaz : ∀ k, B (a k) (zL hs : V) = 0 := by
    intro k
    simp only [zL, sL, Submodule.coe_add, Submodule.coe_smul, map_add, bilin_zsmul_right,
      hc.a_orth]
    norm_num
  have hz_eq : (zL hs : V) = s 0 + (2 : ℤ) • s 1 + (3 : ℤ) • s 2 + (4 : ℤ) • s 3 := by
    simp only [zL, sL, Submodule.coe_add, Submodule.coe_smul]
  have hBzs : ∀ j, B (zL hs : V) (s j) = ComplementA4A2.gram 0 j + 2 * ComplementA4A2.gram 1 j +
      3 * ComplementA4A2.gram 2 j + 4 * ComplementA4A2.gram 3 j := B_z_s hs hsG
  have hBzz : B (zL hs : V) (zL hs : V) = 5 * 4 := by
    calc B (zL hs : V) (zL hs : V) =
        B (zL hs : V) (s 0 + (2 : ℤ) • s 1 + (3 : ℤ) • s 2 + (4 : ℤ) • s 3) := by rw [← hz_eq]
      _ = 5 * 4 := by
        simp only [map_add, bilin_zsmul_right, hBzs, gram_0_0, gram_0_1, gram_0_2, gram_0_3,
          gram_1_0, gram_1_1, gram_1_2, gram_1_3, gram_2_0, gram_2_1, gram_2_2, gram_2_3, gram_3_0,
          gram_3_1, gram_3_2, gram_3_3]
        norm_num
  have hBz6 : B (zL hs : V) (s 6) = 0 := by
    rw [hBzs, gram_0_6, gram_1_6, gram_2_6, gram_3_6]
    norm_num
  have h5 : ∀ (x y : Λ₀) (n : ℤ), B (x : V) (y : V) = 5 * n → B5 (red x) (red y) = 0 :=
    fun x y n h => B5_red_zero red hred x y n h
  have cu : ∀ t, ((uL hc t : Λ₀) : V) = u t := fun t => rfl
  have cs : ∀ j, ((sL hs j : Λ₀) : V) = s j := fun j => rfl
  have ca : ∀ k, ((aL hc k : Λ₀) : V) = a k := fun k => rfl
  -- the generators of `I` are pairwise orthogonal
  set gens : Set V5 := Set.range ru ∪ {rz, r 6} with hgens
  have huu : ∀ t t', B5 (ru t) (ru t') = 0 := by
    intro t t'
    by_cases htt : t = t'
    · subst htt
      rcases hc.u_self t with h | h
      · exact h5 _ _ 8 (by rw [cu, h]; norm_num)
      · exact h5 _ _ 6 (by rw [cu, h]; norm_num)
    · obtain ⟨k, -, hk⟩ := hc.u_u t t' htt
      exact h5 _ _ k (by rw [cu, cu, hk]; push_cast; ring)
  have huz : ∀ t, B5 (ru t) rz = 0 := fun t => h5 _ _ 0 (by rw [cu, hBuz]; norm_num)
  have hu6 : ∀ t, B5 (ru t) (r 6) = 0 := fun t => h5 _ _ 0 (by rw [cu, cs, hc.u_orth]; norm_num)
  have hzz : B5 rz rz = 0 := h5 _ _ 4 (by rw [hBzz]; norm_num)
  have hz6 : B5 rz (r 6) = 0 := h5 _ _ 0 (by rw [cs, hBz6]; norm_num)
  have h66 : B5 (r 6) (r 6) = 0 := h5 _ _ 2 (by rw [cs, hsG, gram_6_6]; norm_num)
  have hgens_orth : ∀ g ∈ gens, ∀ k ∈ gens, B5 g k = 0 := by
    rintro g (⟨t, rfl⟩ | hg) k (⟨t', rfl⟩ | hk)
    · exact huu t t'
    · rcases hk with rfl | hk
      · exact huz t
      · rw [Set.mem_singleton_iff] at hk; rw [hk]; exact hu6 t
    · rcases hg with rfl | hg
      · rw [B5_comm]; exact huz t'
      · rw [Set.mem_singleton_iff] at hg; rw [hg, B5_comm]; exact hu6 t'
    · rcases hg with rfl | hg <;> rcases hk with rfl | hk
      · exact hzz
      · rw [Set.mem_singleton_iff] at hk; rw [hk]; exact hz6
      · rw [Set.mem_singleton_iff] at hg; rw [hg, B5_comm]; exact hz6
      · rw [Set.mem_singleton_iff] at hg hk; rw [hg, hk]; exact h66
  have hIiso : ∀ y ∈ I, ∀ z ∈ I, B5 y z = 0 := B5_span hgens_orth
  -- the vectors `r 0, r 1, r 2, r 4, r 5` and `ra k` are orthogonal to `I`
  have horthI : ∀ v : V5, (∀ g ∈ gens, B5 v g = 0) → ∀ y ∈ I, B5 v y = 0 := by
    intro v hv y hy
    exact B5_span (S := {v}) (T := gens) (fun g hg k hk => by
      rw [Set.mem_singleton_iff] at hg; rw [hg]; exact hv k hk) v
      (Submodule.subset_span (Set.mem_singleton v)) y hy
  have hrz0 : B (s 0) (zL hs : V) = 0 := by
    rw [hB.eq, hBzs, gram_0_0, gram_1_0, gram_2_0, gram_3_0]; norm_num
  have hrz1 : B (s 1) (zL hs : V) = 0 := by
    rw [hB.eq, hBzs, gram_0_1, gram_1_1, gram_2_1, gram_3_1]; norm_num
  have hrz2 : B (s 2) (zL hs : V) = 0 := by
    rw [hB.eq, hBzs, gram_0_2, gram_1_2, gram_2_2, gram_3_2]; norm_num
  have hrz4 : B (s 4) (zL hs : V) = 0 := by
    rw [hB.eq, hBzs, gram_0_4, gram_1_4, gram_2_4, gram_3_4]; norm_num
  have hrz5 : B (s 5) (zL hs : V) = 0 := by
    rw [hB.eq, hBzs, gram_0_5, gram_1_5, gram_2_5, gram_3_5]; norm_num
  have hrI : ∀ j : Fin 7, B (s j) (zL hs : V) = 0 → ComplementA4A2.gram j 6 = 0 →
      ∀ y ∈ I, B5 (r j) y = 0 := by
    intro j hjz hj6
    apply horthI
    rintro g (⟨t, rfl⟩ | hg)
    · exact h5 _ _ 0 (by rw [cs, cu, hBsu]; norm_num)
    · rcases hg with rfl | hg
      · exact h5 _ _ 0 (by rw [cs, hjz]; norm_num)
      · rw [Set.mem_singleton_iff] at hg
        rw [hg]
        exact h5 _ _ 0 (by rw [cs, cs, hsG, hj6]; norm_num)
  have hr0I := hrI 0 hrz0 (by rw [gram_0_6])
  have hr1I := hrI 1 hrz1 (by rw [gram_1_6])
  have hr2I := hrI 2 hrz2 (by rw [gram_2_6])
  have hr4I := hrI 4 hrz4 (by rw [gram_4_6])
  have hr5I := hrI 5 hrz5 (by rw [gram_5_6])
  have hraI : ∀ k, ∀ y ∈ I, B5 (ra k) y = 0 := by
    intro k
    apply horthI
    rintro g (⟨t, rfl⟩ | hg)
    · rcases hc.a_u k t with h | h
      · exact h5 _ _ 0 (by rw [ca, cu, h]; norm_num)
      · exact h5 _ _ 1 (by rw [ca, cu, h]; norm_num)
    · rcases hg with rfl | hg
      · exact h5 _ _ 0 (by rw [ca, hBaz]; norm_num)
      · rw [Set.mem_singleton_iff] at hg
        rw [hg]
        exact h5 _ _ 0 (by rw [ca, cs, hc.a_orth]; norm_num)
  -- values of `B₅` on the reduced vectors
  have hra0 : ∀ j k, B5 (r j) (ra k) = 0 := fun j k => h5 _ _ 0 (by rw [cs, ca, hBsa]; norm_num)
  have haa : ∀ k l, B5 (ra k) (ra l) = if k = l then 4 else 0 := by
    intro k l
    by_cases hkl : k = l
    · rw [ite_eq_left hkl]
      have := hred (aL hc k) (aL hc l) 4 (by rw [ca, ca, hc.a_a, ite_eq_left hkl]; norm_num)
      rw [this]; push_cast; rfl
    · rw [ite_eq_right hkl]
      have := hred (aL hc k) (aL hc l) 0 (by rw [ca, ca, hc.a_a, ite_eq_right hkl]; norm_num)
      rw [this]; push_cast; rfl
  have hrr : ∀ (j k : Fin 7) (n : ℤ), ComplementA4A2.gram j k = n → B5 (r j) (r k) = n := hsv
  have r00 : B5 (r 0) (r 0) = 2 := by rw [hrr 0 0 2 (by rw [gram_0_0]; norm_num)]; rfl
  have r11 : B5 (r 1) (r 1) = 2 := by rw [hrr 1 1 2 (by rw [gram_1_1]; norm_num)]; rfl
  have r22 : B5 (r 2) (r 2) = 2 := by rw [hrr 2 2 2 (by rw [gram_2_2]; norm_num)]; rfl
  have r44 : B5 (r 4) (r 4) = 2 := by rw [hrr 4 4 2 (by rw [gram_4_4]; norm_num)]; rfl
  have r55 : B5 (r 5) (r 5) = 2 := by rw [hrr 5 5 2 (by rw [gram_5_5]; norm_num)]; rfl
  have r01 : B5 (r 0) (r 1) = -1 := by rw [hrr 0 1 (-1) (by rw [gram_0_1]; norm_num)]; push_cast; rfl
  have r12 : B5 (r 1) (r 2) = -1 := by rw [hrr 1 2 (-1) (by rw [gram_1_2]; norm_num)]; push_cast; rfl
  have r45 : B5 (r 4) (r 5) = -1 := by rw [hrr 4 5 (-1) (by rw [gram_4_5]; norm_num)]; push_cast; rfl
  have r02 : B5 (r 0) (r 2) = 0 := by rw [hrr 0 2 0 (by rw [gram_0_2]; norm_num)]; rfl
  have r04 : B5 (r 0) (r 4) = 0 := by rw [hrr 0 4 0 (by rw [gram_0_4]; norm_num)]; rfl
  have r05 : B5 (r 0) (r 5) = 0 := by rw [hrr 0 5 0 (by rw [gram_0_5]; norm_num)]; rfl
  have r14 : B5 (r 1) (r 4) = 0 := by rw [hrr 1 4 0 (by rw [gram_1_4]; norm_num)]; rfl
  have r15 : B5 (r 1) (r 5) = 0 := by rw [hrr 1 5 0 (by rw [gram_1_5]; norm_num)]; rfl
  have r24 : B5 (r 2) (r 4) = 0 := by rw [hrr 2 4 0 (by rw [gram_2_4]; norm_num)]; rfl
  have r25 : B5 (r 2) (r 5) = 0 := by rw [hrr 2 5 0 (by rw [gram_2_5]; norm_num)]; rfl
  -- the parametrisation of `I^⊥`
  let : Fintype I := Fintype.ofFinite I
  let fP : I × (Fin 3 → ZMod 5) × (Fin 2 → ZMod 5) × (Fin 3 → ZMod 5) → V5 := fun p =>
    (p.1 : V5) + (p.2.1 0 • r 0 + p.2.1 1 • r 1 + p.2.1 2 • r 2) +
      (p.2.2.1 0 • r 4 + p.2.2.1 1 • r 5) + ∑ k, p.2.2.2 k • ra k
  have hfP_add : ∀ p q, fP (p + q) = fP p + fP q := by
    intro p q
    simp only [fP, Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul,
      Finset.sum_add_distrib]
    abel
  let Φ5 := AddMonoidHom.mk' fP hfP_add
  have hΦ5 : ∀ p, Φ5 p = fP p := fun p => rfl
  -- the range of the parametrisation is `I^⊥`
  have hrange : ∀ y : V5, y ∈ Set.range Φ5 ↔ ∀ z ∈ I, B5 y z = 0 := by
    intro y
    constructor
    · rintro ⟨p, rfl⟩ z hz
      rw [hΦ5]
      simp only [fP, B5_add_left, B5_smul_left, B5_sum_left, hIiso p.1 p.1.2 z hz, hr0I z hz,
        hr1I z hz, hr2I z hz, hr4I z hz, hr5I z hz, hraI _ z hz, mul_zero, add_zero,
        Finset.sum_const_zero]
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      have hu : ∀ t, B5 (red x) (red (uL hc t)) = 0 := fun t =>
        hy _ (Submodule.subset_span (Set.mem_union_left _ (Set.mem_range_self t)))
      have hz : B5 (red x) (red (zL hs)) = 0 :=
        hy _ (Submodule.subset_span (Set.mem_union_right _ (by simp)))
      have hv : B5 (red x) (red (sL hs 6)) = 0 :=
        hy _ (Submodule.subset_span (Set.mem_union_right _ (by simp)))
      obtain ⟨i, hi, e0, e1, e2, e4, e5, d, heq⟩ :=
        decomp hB hpos hc hs hsG hint red hred x hu hz hv
      refine ⟨(⟨i, hi⟩, ![e0, e1, e2], ![e4, e5], d), ?_⟩
      rw [hΦ5, heq]
      simp only [fP, hr, hra, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      abel
  -- symmetric entries
  have r10 : B5 (r 1) (r 0) = -1 := by rw [B5_comm]; exact r01
  have r21 : B5 (r 2) (r 1) = -1 := by rw [B5_comm]; exact r12
  have r54 : B5 (r 5) (r 4) = -1 := by rw [B5_comm]; exact r45
  have r20 : B5 (r 2) (r 0) = 0 := by rw [B5_comm]; exact r02
  -- the quadratic form on the parametrisation
  have hq : ∀ p, q5 (Φ5 p) = qA3 p.2.1 + qA2 p.2.2.1 + qA p.2.2.2 := by
    rintro ⟨⟨i, hi⟩, c, c', d⟩
    rw [hΦ5]
    have hiI : ∀ v : V5, (∀ y ∈ I, B5 v y = 0) → B5 i v = 0 := fun v hv => by
      rw [B5_comm]; exact hv i hi
    have hi0 := hiI _ hr0I
    have hi1 := hiI _ hr1I
    have hi2 := hiI _ hr2I
    have hi4 := hiI _ hr4I
    have hi5 := hiI _ hr5I
    have hia : ∀ k, B5 i (ra k) = 0 := fun k => hiI _ (hraI k)
    have hii : B5 i i = 0 := hIiso i hi i hi
    have har : ∀ k j, B5 (ra k) (r j) = 0 := fun k j => by rw [B5_comm]; exact hra0 j k
    simp only [fP, Fin.sum_univ_three]
    simp only [q5, B5_add_left, B5_add_right, B5_smul_left, B5_smul_right, hi0, hi1, hi2,
      hi4, hi5, hia, hii, har, hra0, haa, r00, r11, r22, r44, r55, r01, r12, r45, r10, r21, r54, r02,
      r20, r04, r05, r14, r15, r24, r25, B5_comm (r 4) (r 0), B5_comm (r 4) (r 1),
      B5_comm (r 4) (r 2), B5_comm (r 5) (r 0), B5_comm (r 5) (r 1), B5_comm (r 5) (r 2),
      B5_comm (r 4) i, B5_comm (r 5) i, B5_comm (r 0) i, B5_comm (r 1) i, B5_comm (r 2) i,
      B5_comm (ra 0) i, B5_comm (ra 1) i, B5_comm (ra 2) i]
    simp only [qA3, qA2, qA]
    simp
    ring
  -- the Gauss sum over the parametrisation
  have hsum : ∑ p, FivePlane.chi (q5 (Φ5 p)) = (Fintype.card I : ℂ) *
      ((∑ c, FivePlane.chi (qA3 c)) * (∑ c', FivePlane.chi (qA2 c')) *
        (∑ d, FivePlane.chi (qA d))) := by
    simp only [hq, AddChar.map_add_eq_mul]
    rw [Fintype.sum_prod_type]
    have hinner : ∑ x : (Fin 3 → ZMod 5) × (Fin 2 → ZMod 5) × (Fin 3 → ZMod 5),
        FivePlane.chi (qA3 x.1) * FivePlane.chi (qA2 x.2.1) * FivePlane.chi (qA x.2.2) =
        (∑ c, FivePlane.chi (qA3 c)) * (∑ c', FivePlane.chi (qA2 c')) *
          (∑ d, FivePlane.chi (qA d)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro c _
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c' _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ => hinner), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := sum_comp_hom Φ5 (fun y => FivePlane.chi (q5 y))
  have hfilter : (Finset.univ.filter fun y => y ∈ Set.range Φ5) =
      Finset.univ.filter (fun y : V5 => ∀ z ∈ I, B5 y z = 0) :=
    Finset.filter_congr (fun y _ => hrange y)
  rw [hfilter, ← iso_reduction I hIiso, gammaV, hsum, gammaA3, gammaA2, gammaA] at h1
  set K := (Finset.univ.filter fun p => Φ5 p = 0).card with hK
  have h2 : ((Fintype.card I : ℤ) * (-625) : ℤ) = ((K * 390625 : ℕ) : ℤ) := by
    have h3 : ((Fintype.card I : ℂ) * (-625)) = ((K : ℂ) * 390625) := by
      linear_combination h1 + 125 * (Fintype.card I : ℂ) * g_sq
    exact_mod_cast h3
  have hpos : 0 < Fintype.card I := Fintype.card_pos
  omega

end Assembly

end SRG88O5O11.Det150
