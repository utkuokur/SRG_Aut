import SRG88O5O11.Det150Gauss

/-!
# Determinant 150: the frame identity as a vector identity, and the reduction modulo 5

For a census configuration of determinant 150 (`IsConfig150`) in a positive definite space:

`frame_vec`: for every `b` orthogonal to the `s j`,
  `9 b = Σ ⟨aᵢ, b⟩ aᵢ + (1/5) Σ ⟨u_t, b⟩ u_t − (5/2) ⟨m, b⟩ m`
(polarise the frame identity; the difference is orthogonal to itself).
-/

namespace SRG88O5O11.Det150

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (bilin_zsmul_left bilin_zsmul_right)
open IntegralLattices SRG88O5O11.Census

section Frame

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} (hB : B.IsSymm)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x) {Λ₀ : Submodule ℤ V} {s : Fin 7 → V} {m : V}
  {a : Fin 3 → V} {u : Fin 17 → V} (hc : IsConfig150 B Λ₀ s m a u)

include hB hc in
/-- The polarised frame identity. -/
theorem frame_pol (b c : V) (hb : ∀ j, B b (s j) = 0) (hcs : ∀ j, B c (s j) = 0) :
    ∑ i, B (a i) b * B (a i) c + 1 / 5 * ∑ t, B (u t) b * B (u t) c =
      9 * B b c + 5 / 2 * (B m b * B m c) := by
  have hbc : ∀ j, B (b + c) (s j) = 0 := fun j => by rw [map_add, LinearMap.add_apply, hb, hcs, add_zero]
  have h1 := hc.frame (b + c) hbc
  have h2 := hc.frame b hb
  have h3 := hc.frame c hcs
  have e1 : ∀ i, (B (a i) (b + c)) ^ 2 = (B (a i) b) ^ 2 + 2 * (B (a i) b * B (a i) c) +
      (B (a i) c) ^ 2 := fun i => by rw [map_add]; ring
  have e2 : ∀ t, (B (u t) (b + c)) ^ 2 = (B (u t) b) ^ 2 + 2 * (B (u t) b * B (u t) c) +
      (B (u t) c) ^ 2 := fun t => by rw [map_add]; ring
  have e3 : B (b + c) (b + c) = B b b + 2 * B b c + B c c := by
    have hl : B (b + c) = B b + B c := map_add B b c
    rw [map_add (B (b + c)), hl, LinearMap.add_apply, LinearMap.add_apply, hB.eq c b]
    ring
  have e4 : (B m (b + c)) ^ 2 = (B m b) ^ 2 + 2 * (B m b * B m c) + (B m c) ^ 2 := by
    rw [map_add]; ring
  simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [e3, e4] at h1
  linarith

include hB hpos hc in
/-- **The frame identity as a vector identity.** -/
theorem frame_vec (b : V) (hb : ∀ j, B b (s j) = 0) :
    (9 : ℚ) • b = ∑ i, B (a i) b • a i + (1 / 5 : ℚ) • ∑ t, B (u t) b • u t -
      (5 / 2 : ℚ) • (B m b • m) := by
  set F := ∑ i, B (a i) b • a i + (1 / 5 : ℚ) • ∑ t, B (u t) b • u t -
      (5 / 2 : ℚ) • (B m b • m) - (9 : ℚ) • b with hF
  have hFs : ∀ j, B F (s j) = 0 := by
    intro j
    rw [hF]
    simp only [map_sub, map_add, map_smul, map_sum, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul, hc.a_orth,
      hc.u_orth, hc.m_orth, hb, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  have hFF : B F F = 0 := by
    have h := frame_pol hB hc b F hb hFs
    have hexp : B F F = ∑ i, B (a i) b * B (a i) F + 1 / 5 * ∑ t, B (u t) b * B (u t) F -
        5 / 2 * (B m b * B m F) - 9 * B b F := by
      show B (∑ i, B (a i) b • a i + (1 / 5 : ℚ) • ∑ t, B (u t) b • u t -
        (5 / 2 : ℚ) • (B m b • m) - (9 : ℚ) • b) F = _
      simp only [map_sub, map_add, map_smul, map_sum, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [hexp, h]
    ring
  have hF0 : F = 0 := by
    by_contra hne
    exact (ne_of_gt (hpos F hne)) hFF
  rw [hF, sub_eq_zero] at hF0
  exact hF0.symm

end Frame

/-! ### Entries of the Gram matrix of `A₄ ⊕ A₂ ⊕ ⟨10⟩` -/

theorem gram_0_0 : ComplementA4A2.gram 0 0 = 2 := by rfl
theorem gram_0_1 : ComplementA4A2.gram 0 1 = -1 := by rfl
theorem gram_0_2 : ComplementA4A2.gram 0 2 = 0 := by rfl
theorem gram_0_3 : ComplementA4A2.gram 0 3 = 0 := by rfl
theorem gram_0_4 : ComplementA4A2.gram 0 4 = 0 := by rfl
theorem gram_0_5 : ComplementA4A2.gram 0 5 = 0 := by rfl
theorem gram_0_6 : ComplementA4A2.gram 0 6 = 0 := by rfl
theorem gram_1_0 : ComplementA4A2.gram 1 0 = -1 := by rfl
theorem gram_1_1 : ComplementA4A2.gram 1 1 = 2 := by rfl
theorem gram_1_2 : ComplementA4A2.gram 1 2 = -1 := by rfl
theorem gram_1_3 : ComplementA4A2.gram 1 3 = 0 := by rfl
theorem gram_1_4 : ComplementA4A2.gram 1 4 = 0 := by rfl
theorem gram_1_5 : ComplementA4A2.gram 1 5 = 0 := by rfl
theorem gram_1_6 : ComplementA4A2.gram 1 6 = 0 := by rfl
theorem gram_2_0 : ComplementA4A2.gram 2 0 = 0 := by rfl
theorem gram_2_1 : ComplementA4A2.gram 2 1 = -1 := by rfl
theorem gram_2_2 : ComplementA4A2.gram 2 2 = 2 := by rfl
theorem gram_2_3 : ComplementA4A2.gram 2 3 = -1 := by rfl
theorem gram_2_4 : ComplementA4A2.gram 2 4 = 0 := by rfl
theorem gram_2_5 : ComplementA4A2.gram 2 5 = 0 := by rfl
theorem gram_2_6 : ComplementA4A2.gram 2 6 = 0 := by rfl
theorem gram_3_0 : ComplementA4A2.gram 3 0 = 0 := by rfl
theorem gram_3_1 : ComplementA4A2.gram 3 1 = 0 := by rfl
theorem gram_3_2 : ComplementA4A2.gram 3 2 = -1 := by rfl
theorem gram_3_3 : ComplementA4A2.gram 3 3 = 2 := by rfl
theorem gram_3_4 : ComplementA4A2.gram 3 4 = 0 := by rfl
theorem gram_3_5 : ComplementA4A2.gram 3 5 = 0 := by rfl
theorem gram_3_6 : ComplementA4A2.gram 3 6 = 0 := by rfl
theorem gram_4_0 : ComplementA4A2.gram 4 0 = 0 := by rfl
theorem gram_4_1 : ComplementA4A2.gram 4 1 = 0 := by rfl
theorem gram_4_2 : ComplementA4A2.gram 4 2 = 0 := by rfl
theorem gram_4_3 : ComplementA4A2.gram 4 3 = 0 := by rfl
theorem gram_4_4 : ComplementA4A2.gram 4 4 = 2 := by rfl
theorem gram_4_5 : ComplementA4A2.gram 4 5 = -1 := by rfl
theorem gram_4_6 : ComplementA4A2.gram 4 6 = 0 := by rfl
theorem gram_5_0 : ComplementA4A2.gram 5 0 = 0 := by rfl
theorem gram_5_1 : ComplementA4A2.gram 5 1 = 0 := by rfl
theorem gram_5_2 : ComplementA4A2.gram 5 2 = 0 := by rfl
theorem gram_5_3 : ComplementA4A2.gram 5 3 = 0 := by rfl
theorem gram_5_4 : ComplementA4A2.gram 5 4 = -1 := by rfl
theorem gram_5_5 : ComplementA4A2.gram 5 5 = 2 := by rfl
theorem gram_5_6 : ComplementA4A2.gram 5 6 = 0 := by rfl
theorem gram_6_0 : ComplementA4A2.gram 6 0 = 0 := by rfl
theorem gram_6_1 : ComplementA4A2.gram 6 1 = 0 := by rfl
theorem gram_6_2 : ComplementA4A2.gram 6 2 = 0 := by rfl
theorem gram_6_3 : ComplementA4A2.gram 6 3 = 0 := by rfl
theorem gram_6_4 : ComplementA4A2.gram 6 4 = 0 := by rfl
theorem gram_6_5 : ComplementA4A2.gram 6 5 = 0 := by rfl
theorem gram_6_6 : ComplementA4A2.gram 6 6 = 10 := by rfl

/-! ### The reduction modulo 5 -/

section Red

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} (hB : B.IsSymm)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x) {Λ₀ : Submodule ℤ V} {s : Fin 7 → V} {m : V}
  {a : Fin 3 → V} {u : Fin 17 → V} (hc : IsConfig150 B Λ₀ s m a u)
  (hs : ∀ j, s j ∈ Λ₀) (hsG : ∀ j k, B (s j) (s k) = ComplementA4A2.gram j k)

/-- The basis vectors as lattice elements. -/
def sL (j : Fin 7) : Λ₀ := ⟨s j, hs j⟩

/-- The `A₄` radical `z = s₀ + 2s₁ + 3s₂ + 4s₃`. -/
def zL : Λ₀ := sL hs 0 + (2 : ℤ) • sL hs 1 + (3 : ℤ) • sL hs 2 + (4 : ℤ) • sL hs 3

include hsG in
theorem B_z_s (j : Fin 7) : B (zL hs : V) (s j) =
    ComplementA4A2.gram 0 j + 2 * ComplementA4A2.gram 1 j + 3 * ComplementA4A2.gram 2 j +
      4 * ComplementA4A2.gram 3 j := by
  simp only [zL, sL, Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
    bilin_zsmul_left, hsG]
  push_cast
  ring

end Red

section Main

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} (hB : B.IsSymm)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x) {Λ₀ : Submodule ℤ V} {s : Fin 7 → V} {m : V}
  {a : Fin 3 → V} {u : Fin 17 → V} (hc : IsConfig150 B Λ₀ s m a u)
  (hs : ∀ j, s j ∈ Λ₀) (hsG : ∀ j k, B (s j) (s k) = ComplementA4A2.gram j k)
  (hint : ∀ x ∈ Λ₀, ∀ y ∈ Λ₀, ∃ n : ℤ, B x y = n)
  (red : Λ₀ →+ (Fin 16 → ZMod 5))
  (hred : ∀ x y : Λ₀, ∀ n : ℤ, B x y = n → B5 (red x) (red y) = n)

def aL (i : Fin 3) : Λ₀ := ⟨a i, hc.a_mem i⟩
def uL (t : Fin 17) : Λ₀ := ⟨u t, hc.u_mem t⟩
def mL : Λ₀ := ⟨m, hc.m_mem⟩

/-- The totally isotropic subspace `I = span(ū_t, z̄, v̄)`. -/
def Isp : Submodule (ZMod 5) (Fin 16 → ZMod 5) :=
  Submodule.span (ZMod 5) (Set.range (fun t => red (uL hc t)) ∪ {red (zL hs), red (sL hs 6)})

theorem zsmul_eq_cast (n : ℤ) (v : Fin 16 → ZMod 5) : n • v = (n : ZMod 5) • v :=
  (Int.cast_smul_eq_zsmul (ZMod 5) n v).symm

set_option maxHeartbeats 2000000 in
include hB hpos hsG hint hred in
/-- **The frame identity modulo 5**: a vector orthogonal to `I` lies in
`I + span(s̄₀, s̄₁, s̄₂, s̄₄, s̄₅, ā₀, ā₁, ā₂)`. -/
theorem decomp (x : Λ₀) (hu : ∀ t, B5 (red x) (red (uL hc t)) = 0)
    (hz : B5 (red x) (red (zL hs)) = 0) (hv : B5 (red x) (red (sL hs 6)) = 0) :
    ∃ i ∈ Isp hc hs red, ∃ (e0 e1 e2 e4 e5 : ZMod 5) (d : Fin 3 → ZMod 5),
      red x = i + (e0 • red (sL hs 0) + e1 • red (sL hs 1) + e2 • red (sL hs 2) +
        e4 • red (sL hs 4) + e5 • red (sL hs 5)) + ∑ k, d k • red (aL hc k) := by
  classical
  -- integer pairings
  obtain ⟨w, hw⟩ : ∃ w : Fin 7 → ℤ, ∀ j, B x (s j) = w j :=
    ⟨fun j => (hint x x.2 (s j) (hs j)).choose, fun j => (hint x x.2 (s j) (hs j)).choose_spec⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin 3 → ℤ, ∀ k, B x (a k) = α k :=
    ⟨fun k => (hint x x.2 (a k) (hc.a_mem k)).choose,
      fun k => (hint x x.2 (a k) (hc.a_mem k)).choose_spec⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 17 → ℤ, ∀ t, B x (u t) = τ t :=
    ⟨fun t => (hint x x.2 (u t) (hc.u_mem t)).choose,
      fun t => (hint x x.2 (u t) (hc.u_mem t)).choose_spec⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℤ, B x m = μ₀ := hint x x.2 m hc.m_mem
  -- divisibility by 5
  have hxz : B x (zL hs) = ((w 0 + 2 * w 1 + 3 * w 2 + 4 * w 3 : ℤ) : ℚ) := by
    simp only [zL, sL, Submodule.coe_add, Submodule.coe_smul, map_add, bilin_zsmul_right, hw]
    push_cast
    ring
  obtain ⟨ζ, hζ⟩ : (5 : ℤ) ∣ w 0 + 2 * w 1 + 3 * w 2 + 4 * w 3 := by
    have h := hred x (zL hs) _ hxz
    rw [hz] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h.symm
  obtain ⟨ν, hν⟩ : (5 : ℤ) ∣ w 6 := by
    have h := hred x (sL hs 6) _ (hw 6)
    rw [hv] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h.symm
  have hτ5 : ∀ t, (5 : ℤ) ∣ τ t := by
    intro t
    have h := hred x (uL hc t) _ (hτ t)
    rw [hu t] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h.symm
  choose τ' hτ' using hτ5
  have hau : ∀ k t, ∃ e : ℤ, B (a k) (u t) = 5 * e := by
    intro k t
    rcases hc.a_u k t with h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
  choose e he using hau
  -- the corrected vector `x'` and the projected vector `b₆ = 6 b`
  set c0 : ℤ := -w 1 - 2 * w 2 - 3 * w 3 with hc0
  set c1 : ℤ := -w 2 - 2 * w 3 with hc1
  set c2 : ℤ := -w 3 with hc2
  set c4 : ℤ := 4 * w 4 + 2 * w 5 with hc4
  set c5 : ℤ := 2 * w 4 + 4 * w 5 with hc5
  set x' : Λ₀ := x - c0 • sL hs 0 - c1 • sL hs 1 - c2 • sL hs 2 - c4 • sL hs 4 - c5 • sL hs 5 -
    ∑ k, (4 * α k) • aL hc k with hx'
  set b6 : Λ₀ := (6 : ℤ) • x' - (24 * ζ) • sL hs 0 - (18 * ζ) • sL hs 1 - (12 * ζ) • sL hs 2 -
    (6 * ζ) • sL hs 3 + (10 * (2 * w 4 + w 5)) • sL hs 4 + (10 * (w 4 + 2 * w 5)) • sL hs 5 -
    (3 * ν) • sL hs 6 with hb6
  have hsum0 : ∀ j, B (∑ k, (4 * α k) • (a k)) (s j) = 0 := by
    intro j
    simp [map_sum, hc.a_orth]
  have hx's : ∀ j, B (x' : V) (s j) = w j - c0 * ComplementA4A2.gram 0 j -
      c1 * ComplementA4A2.gram 1 j - c2 * ComplementA4A2.gram 2 j - c4 * ComplementA4A2.gram 4 j -
      c5 * ComplementA4A2.gram 5 j := by
    intro j
    have hsum : B (↑(∑ k, (4 * α k) • aL hc k)) (s j) = 0 := by
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, aL]
      exact hsum0 j
    simp only [hx', Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
      bilin_zsmul_left, sL, hsG, hw]
    rw [hsum, sub_zero]
  have hb6s : ∀ j, B (b6 : V) (s j) = 0 := by
    intro j
    have h : B (b6 : V) (s j) = 6 * B (x' : V) (s j) - 24 * ζ * ComplementA4A2.gram 0 j -
        18 * ζ * ComplementA4A2.gram 1 j - 12 * ζ * ComplementA4A2.gram 2 j -
        6 * ζ * ComplementA4A2.gram 3 j + 10 * (2 * w 4 + w 5) * ComplementA4A2.gram 4 j +
        10 * (w 4 + 2 * w 5) * ComplementA4A2.gram 5 j - 3 * ν * ComplementA4A2.gram 6 j := by
      simp only [hb6, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, map_sub, map_add,
        LinearMap.sub_apply, LinearMap.add_apply, bilin_zsmul_left, sL, hsG]
      push_cast
      ring
    rw [h, hx's]
    have hζq : ((w 0 : ℚ) + 2 * w 1 + 3 * w 2 + 4 * w 3) = 5 * ζ := by exact_mod_cast hζ
    have hνq : (w 6 : ℚ) = 5 * ν := by exact_mod_cast hν
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gram_0_0, gram_0_1,
      gram_0_2, gram_0_3, gram_0_4, gram_0_5, gram_0_6, gram_1_0, gram_1_1, gram_1_2, gram_1_3,
      gram_1_4, gram_1_5, gram_1_6, gram_2_0, gram_2_1, gram_2_2, gram_2_3, gram_2_4, gram_2_5,
      gram_2_6, gram_3_0, gram_3_1, gram_3_2, gram_3_3, gram_3_4, gram_3_5, gram_3_6, gram_4_0,
      gram_4_1, gram_4_2, gram_4_3, gram_4_4, gram_4_5, gram_4_6, gram_5_0, gram_5_1, gram_5_2,
      gram_5_3, gram_5_4, gram_5_5, gram_5_6, gram_6_0, gram_6_1, gram_6_2, gram_6_3, gram_6_4,
      gram_6_5, gram_6_6] <;> simp only [hc0, hc1, hc2, hc4, hc5] <;> push_cast <;> linarith
  -- pairings of `x'` with `a`, `u`, `m`
  have hBa : ∀ k l, B (a k) (a l) = if k = l then 4 else 0 := hc.a_a
  have hx'a : ∀ k, B (a k) (x' : V) = -15 * α k := by
    intro k
    have hsumA : B (a k) (↑(∑ l, (4 * α l) • aL hc l)) = 16 * α k := by
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, aL, map_sum, bilin_zsmul_right, hBa]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      push_cast
      ring
    have hsa : ∀ j, B (a k) (s j) = 0 := fun j => hc.a_orth k j
    simp only [hx', Submodule.coe_sub, Submodule.coe_smul, map_sub, bilin_zsmul_right, sL, hsa]
    rw [hsumA, hB.eq (a k) x, hα]
    ring
  have hx'u : ∀ t, B (u t) (x' : V) = 5 * ((τ' t : ℚ) - ∑ l, 4 * α l * e l t) := by
    intro t
    have hsumU : B (u t) (↑(∑ l, (4 * α l) • aL hc l)) =
        ∑ l, 4 * (α l : ℚ) * (5 * (e l t : ℚ)) := by
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, aL, map_sum, bilin_zsmul_right]
      apply Finset.sum_congr rfl
      intro l _
      rw [hB.eq (u t) (a l), he]
      push_cast
      ring
    have hsu : ∀ j, B (u t) (s j) = 0 := fun j => hc.u_orth t j
    simp only [hx', Submodule.coe_sub, Submodule.coe_smul, map_sub, bilin_zsmul_right, sL, hsu]
    rw [hsumU, hB.eq (u t) x, hτ, hτ']
    have hs5 : ∑ l, 4 * (α l : ℚ) * (5 * (e l t : ℚ)) = 5 * ∑ l, 4 * (α l : ℚ) * (e l t : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    push_cast
    rw [hs5]
    ring
  have hx'm : B m (x' : V) = (μ₀ : ℚ) - ∑ l, 16 * (α l : ℚ) := by
    have hsumM : B m (↑(∑ l, (4 * α l) • aL hc l)) = ∑ l, 16 * (α l : ℚ) := by
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, aL, map_sum, bilin_zsmul_right, hc.m_a]
      push_cast
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hsm : ∀ j, B m (s j) = 0 := fun j => hc.m_orth j
    simp only [hx', Submodule.coe_sub, Submodule.coe_smul, map_sub, bilin_zsmul_right, sL, hsm]
    rw [hsumM, hB.eq m x, hμ₀]
    ring
  -- pairings of `b₆`
  have hb6x : ∀ y : V, (∀ j, B y (s j) = 0) → B y (b6 : V) = 6 * B y (x' : V) := by
    intro y hy
    have hy' : ∀ j, B y (s j) = 0 := hy
    simp only [hb6, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, map_sub, map_add,
      bilin_zsmul_right, sL, hy']
    push_cast
    ring
  set β : Fin 17 → ℤ := fun t => τ' t - ∑ l, 4 * α l * e l t with hβ
  set μ : ℤ := μ₀ - ∑ l, 16 * α l with hμ
  have hb6a : ∀ k, B (a k) (b6 : V) = ((-90 * α k : ℤ) : ℚ) := by
    intro k
    rw [hb6x _ (hc.a_orth k), hx'a]
    push_cast
    ring
  have hb6u : ∀ t, B (u t) (b6 : V) = 5 * ((6 * β t : ℤ) : ℚ) := by
    intro t
    rw [hb6x _ (hc.u_orth t), hx'u, hβ]
    push_cast
    ring
  have hb6m : B m (b6 : V) = (2 / 5 : ℚ) * ((15 * μ : ℤ) : ℚ) := by
    rw [hb6x _ hc.m_orth, hx'm, hμ]
    push_cast
    ring
  -- the frame identity at `b₆`, as an identity in the lattice
  have hfr := frame_vec hB hpos hc (b6 : V) hb6s
  clear_value b6 x'
  have hΛ : (9 : ℤ) • b6 = ∑ k, (-90 * α k) • aL hc k + ∑ t, (6 * β t) • uL hc t -
      (15 * μ) • mL hc := by
    apply Subtype.ext
    have hR : ((∑ k, (-90 * α k) • aL hc k + ∑ t, (6 * β t) • uL hc t - (15 * μ) • mL hc : Λ₀) : V) =
        ∑ k, ((-90 * α k : ℤ) : ℚ) • a k + ∑ t, ((6 * β t : ℤ) : ℚ) • u t -
          ((15 * μ : ℤ) : ℚ) • m := by
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, aL, uL,
        mL, Int.cast_smul_eq_zsmul]
    have h9 : (((9 : ℤ) • b6 : Λ₀) : V) = (9 : ℚ) • (b6 : V) := by
      rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    rw [hR, h9, hfr]
    simp only [hb6a, hb6u, hb6m, Finset.smul_sum, smul_smul]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      ring
    · congr 1
      ring
  -- reduction modulo 5
  have hcast0 : ∀ n : ℤ, (5 : ℤ) ∣ n → ∀ v : Fin 16 → ZMod 5, n • v = 0 := by
    intro n hn v
    rw [zsmul_eq_cast, (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mpr hn, zero_smul]
  have hredΛ := congrArg red hΛ
  rw [map_zsmul, map_sub, map_add, map_sum, map_sum, map_zsmul] at hredΛ
  simp only [map_zsmul] at hredΛ
  rw [Finset.sum_eq_zero (fun k _ => hcast0 (-90 * α k) ⟨-18 * α k, by ring⟩ (red (aL hc k))),
    zero_add, hcast0 (15 * μ) ⟨3 * μ, by ring⟩ (red (mL hc)), sub_zero] at hredΛ
  have h6 : ∀ t, (6 * β t) • red (uL hc t) = (β t : ZMod 5) • red (uL hc t) := by
    intro t
    rw [zsmul_eq_cast]
    congr 1
    push_cast
    have : (6 : ZMod 5) = 1 := by decide
    rw [this, one_mul]
  simp only [h6] at hredΛ
  rw [zsmul_eq_cast] at hredΛ
  have h9 : ((9 : ℤ) : ZMod 5) = 4 := by decide
  rw [h9] at hredΛ
  have hb6I : red b6 ∈ Isp hc hs red := by
    have hb6eq : red b6 = (4 : ZMod 5) • ∑ t, (β t : ZMod 5) • red (uL hc t) := by
      rw [← hredΛ, smul_smul]
      have : (4 : ZMod 5) * 4 = 1 := by decide
      rw [this, one_smul]
    rw [hb6eq]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro t _
    apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_range_self t))
  have hdiff : b6 = x' + ζ • zL hs + (2 * ν) • sL hs 6 + (5 : ℤ) • (x' - (5 * ζ) • sL hs 0 -
      (4 * ζ) • sL hs 1 - (3 * ζ) • sL hs 2 - (2 * ζ) • sL hs 3 + (2 * (2 * w 4 + w 5)) • sL hs 4 +
      (2 * (w 4 + 2 * w 5)) • sL hs 5 - ν • sL hs 6) := by
    rw [hb6, zL]
    module
  have hx'I : red x' ∈ Isp hc hs red := by
    have h := congrArg red hdiff
    rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hcast0 5 (dvd_refl 5),
      add_zero] at h
    have hx'eq : red x' = red b6 - ζ • red (zL hs) - (2 * ν) • red (sL hs 6) := by
      rw [h]
      abel
    rw [hx'eq]
    apply Submodule.sub_mem
    apply Submodule.sub_mem
    · exact hb6I
    · exact zsmul_mem (Submodule.subset_span (Set.mem_union_right _ (by simp))) _
    · exact zsmul_mem (Submodule.subset_span (Set.mem_union_right _ (by simp))) _
  have hxx : x = x' + c0 • sL hs 0 + c1 • sL hs 1 + c2 • sL hs 2 + c4 • sL hs 4 + c5 • sL hs 5 +
      ∑ k, (4 * α k) • aL hc k := by
    rw [hx']
    abel
  refine ⟨red x', hx'I, (c0 : ZMod 5), (c1 : ZMod 5), (c2 : ZMod 5), (c4 : ZMod 5), (c5 : ZMod 5),
    fun k => ((4 * α k : ℤ) : ZMod 5), ?_⟩
  conv_lhs => rw [hxx]
  simp only [map_add, map_sum, map_zsmul, zsmul_eq_cast]
  abel

end Main

end SRG88O5O11.Det150
