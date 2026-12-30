import SRG88O5O11.LeechTypeA
import SRG88O5O11.BlockGlue

/-!
# The 5-neighbour of the Leech lattice through a vector of type A (neighbour route, step 2)

Let `L` be even unimodular of rank 24 without roots, `ζ` of order 5 without fixed vectors, and `x ∈ L` of
type A (`B(x, x) = 4`, `B(x, ζx) = −1`, `LeechTypeA.exists_typeA`).  Put
`v = (1 − ζ)⁻¹ x = (4x + 3ζx + 2ζ²x + ζ³x)/5`.  Then `B(v, ζᵈ v) = (2, 0, −1, −1, 0)`, `v − ζv = x`, `5v ∈ L`.
With `Λ = {y ∈ L : B(v, y) ∈ ℤ}` the lattice `N = Λ + ℤv` (`nb`) is **even unimodular, `ζ`-stable, and contains
the root `v`** (`nb_spec`).
-/

namespace SRG88O5O11.LeechNeighbor

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- `v = (1 − ζ)⁻¹ x`. -/
def vA (ζ : E ≃ₗ[ℚ] E) (x : E) : E :=
  (1 / 5 : ℚ) • ((4 : ℚ) • (⇑ζ)^[0] x + (3 : ℚ) • (⇑ζ)^[1] x + (2 : ℚ) • (⇑ζ)^[2] x + (⇑ζ)^[3] x)

section TypeA

variable (hz : IsZeta B L ζ) (hsym : B.IsSymm) {x : E} (hx4 : B x x = 4) (hxA : B x (ζ x) = -1)
include hz hsym hx4 hxA

/-- The Gram matrix of `x, ζx, …`: `4` on the diagonal, `−1` elsewhere. -/
theorem gA (i j : ℕ) : B ((⇑ζ)^[i] x) ((⇑ζ)^[j] x) = if i % 5 = j % 5 then 4 else -1 := by
  have h2 : B x ((⇑ζ)^[2] x) = -1 := by have := pair_sum hz hsym x; rw [hx4, hxA] at this; linarith
  have hval : ∀ d : ℕ, B x ((⇑ζ)^[d] x) = if d % 5 = 0 then 4 else -1 := by
    intro d
    rw [it_mod hz]
    have h5 : d % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases (d % 5)
    · simp [hx4]
    · simp [hxA]
    · simp only [h2]; norm_num
    · rw [pair_three hz hsym, h2]; norm_num
    · rw [pair_four hz hsym, hxA]; norm_num
  rcases le_total i j with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [B_it_both hz, hval]
    congr 1; apply propext; constructor <;> intro e <;> omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [hsym.eq, B_it_both hz, hval]
    congr 1; apply propext; constructor <;> intro e <;> omega

end TypeA

section V

variable (hz : IsZeta B L ζ) (hsym : B.IsSymm) {x : E} (hx4 : B x x = 4) (hxA : B x (ζ x) = -1)

include hz in
/-- `v − ζ v = x`. -/
theorem sub_zeta (x : E) : vA ζ x - ζ (vA ζ x) = x := by
  have h4 : (⇑ζ)^[4] x = -((⇑ζ)^[0] x + (⇑ζ)^[1] x + (⇑ζ)^[2] x + (⇑ζ)^[3] x) := by
    rw [it_four hz]; rfl
  have e : ∀ k, ζ ((⇑ζ)^[k] x) = (⇑ζ)^[k + 1] x := fun k => (Function.iterate_succ_apply' _ _ _).symm
  simp only [vA, map_smul, map_add, e]
  rw [show (0 + 1 : ℕ) = 1 by rfl, show (1 + 1 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl,
    show (3 + 1 : ℕ) = 4 by rfl, h4]
  have e0 : (⇑ζ)^[0] x = x := rfl
  rw [e0]
  module

include hz in
theorem zeta_v (x : E) : ζ (vA ζ x) = vA ζ x - x := by
  calc ζ (vA ζ x) = vA ζ x - (vA ζ x - ζ (vA ζ x)) := by abel
    _ = vA ζ x - x := by rw [sub_zeta hz x]

include hz in
theorem five_v_mem {x : E} (hx : x ∈ L) : (5 : ℚ) • vA ζ x ∈ L := by
  have e : (5 : ℚ) • vA ζ x = (4 : ℤ) • (⇑ζ)^[0] x + (3 : ℤ) • (⇑ζ)^[1] x + (2 : ℤ) • (⇑ζ)^[2] x +
      (⇑ζ)^[3] x := by
    simp only [vA, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    norm_num
  rw [e]
  exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem _ (it_mem hz 0 hx)) (L.smul_mem _ (it_mem hz 1 hx)))
    (L.smul_mem _ (it_mem hz 2 hx))) (it_mem hz 3 hx)

include hz hsym hx4 hxA in
theorem v_norm : B (vA ζ x) (vA ζ x) = 2 := by
  have g := gA hz hsym hx4 hxA
  simp only [vA, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, g]
  norm_num

include hz hsym hx4 hxA in
theorem v_x0 : B (vA ζ x) ((⇑ζ)^[0] x) = 2 := by
  have g := gA hz hsym hx4 hxA
  simp only [vA, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, g]
  norm_num

include hz hsym hx4 hxA in
theorem v_x : B (vA ζ x) x = 2 := v_x0 hz hsym hx4 hxA

end V

/-! ### The neighbour -/

/-- `Λ = {y ∈ L : B(v, y) ∈ ℤ}`. -/
def lam (B : BilinForm ℚ E) (L : Submodule ℤ E) (v : E) : Submodule ℤ E where
  carrier := {y | y ∈ L ∧ ∃ n : ℤ, B v y = n}
  add_mem' := by
    rintro a b ⟨ha, m, hm⟩ ⟨hb, n, hn⟩
    exact ⟨L.add_mem ha hb, m + n, by rw [map_add, hm, hn]; push_cast; ring⟩
  zero_mem' := ⟨L.zero_mem, 0, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, m, hm⟩
    refine ⟨L.smul_mem c ha, c * m, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, hm, smul_eq_mul]; push_cast; ring

/-- `N = Λ + ℤ v`. -/
def nb (B : BilinForm ℚ E) (L : Submodule ℤ E) (v : E) : Submodule ℤ E :=
  lam B L v ⊔ Submodule.span ℤ {v}

theorem mem_nb {v y : E} : y ∈ nb B L v ↔ ∃ l ∈ lam B L v, ∃ k : ℤ, y = l + k • v := by
  unfold nb
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨l, hl, w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨l, hl, k, rfl⟩
  · rintro ⟨l, hl, k, rfl⟩
    exact ⟨l, hl, k • v, Submodule.mem_span_singleton.2 ⟨k, rfl⟩, rfl⟩

section Nb

variable (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) (hroot : ∀ y ∈ L, B y y ≠ 2)
  {x : E} (hxL : x ∈ L) (hx4 : B x x = 4) (hxA : B x (ζ x) = -1)
include h hz hroot hxL hx4 hxA

omit hroot hx4 hxA in
/-- `5 B(v, y) ∈ ℤ` for `y ∈ L`. -/
theorem five_int {y : E} (hy : y ∈ L) : ∃ n : ℤ, 5 * B (vA ζ x) y = n := by
  obtain ⟨n, hn⟩ := h.int_of_mem (five_v_mem hz hxL) hy
  exact ⟨n, by rw [← hn, map_smul, LinearMap.smul_apply, smul_eq_mul]⟩

omit hroot in
theorem x_lam : x ∈ lam B L (vA ζ x) := ⟨hxL, 2, by rw [v_x hz h.2.1 hx4 hxA]; norm_num⟩

omit h hroot hx4 hxA in
/-- `ζᵏ v − v ∈ L`. -/
theorem it_v_sub (k : ℕ) : (⇑ζ)^[k] (vA ζ x) - vA ζ x ∈ L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have : ζ ((⇑ζ)^[k] (vA ζ x)) - vA ζ x = ζ ((⇑ζ)^[k] (vA ζ x) - vA ζ x) - x := by
      rw [map_sub, zeta_v hz]; abel
    rw [this]
    exact L.sub_mem (hz.mem _ ih) hxL

omit hroot hx4 hxA in
theorem zeta_lam {l : E} (hl : l ∈ lam B L (vA ζ x)) : ζ l ∈ lam B L (vA ζ x) := by
  obtain ⟨hlL, n, hn⟩ := hl
  refine ⟨hz.mem _ hlL, ?_⟩
  have e : B (vA ζ x) (ζ l) = B ((⇑ζ)^[4] (vA ζ x)) l := by
    rw [B_it_left hz 4, it_mod hz]; rfl
  obtain ⟨m, hm⟩ := h.int_of_mem (it_v_sub hz hxL 4) hlL
  refine ⟨m + n, ?_⟩
  rw [e, show (⇑ζ)^[4] (vA ζ x) = ((⇑ζ)^[4] (vA ζ x) - vA ζ x) + vA ζ x by abel, map_add,
    LinearMap.add_apply, hm, hn]
  push_cast; ring

/-- **The neighbour `N = Λ + ℤv` is even unimodular, `ζ`-stable, with the root `v`.** -/
theorem nb_spec :
    PositiveEvenUnimodular B (nb B L (vA ζ x)) 24 ∧ IsZeta B (nb B L (vA ζ x)) ζ ∧
      vA ζ x ∈ nb B L (vA ζ x) ∧ B (vA ζ x) (vA ζ x) = 2 := by
  classical
  set v := vA ζ x with hvdef
  have hsym := h.2.1
  have hv2 : B v v = 2 := v_norm hz hsym hx4 hxA
  have hvN : v ∈ nb B L v := mem_nb.2 ⟨0, (lam B L v).zero_mem, 1, by simp⟩
  have hlamN : lam B L v ≤ nb B L v := le_sup_left
  -- `B(v, λ) ∈ ℤ` and integrality of `N`
  have hint : ∀ a ∈ nb B L v, ∀ b ∈ nb B L v, ∃ n : ℤ, B a b = n := by
    intro a ha b hb
    obtain ⟨l, ⟨hlL, n1, hn1⟩, k, rfl⟩ := mem_nb.1 ha
    obtain ⟨l', ⟨hlL', n2, hn2⟩, k', rfl⟩ := mem_nb.1 hb
    obtain ⟨m, hm⟩ := h.int_of_mem hlL hlL'
    refine ⟨m + k' * n1 + k * n2 + 2 * k * k', ?_⟩
    simp only [map_add, LinearMap.add_apply, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hm, hv2]
    rw [hsym.eq l v, hn1, hn2]
    push_cast; ring
  -- `v ∉ L`
  have hvL : v ∉ L := fun hv => hroot v hv hv2
  -- a vector `u ∈ L` with `B(v, u) ≡ 1/5`
  obtain ⟨u, huL, n0, hn0⟩ : ∃ u ∈ L, ∃ n0 : ℤ, B v u = 1 / 5 + n0 := by
    by_contra hcon
    push Not at hcon
    apply hvL
    rw [← h.2.2.2.2.1]
    intro y hy
    obtain ⟨m, hm⟩ := five_int h hz hxL hy
    -- if `5 ∤ m` then `m³ y` has `B(v, m³ y) ≡ 1/5`
    by_cases h5 : (5 : ℤ) ∣ m
    · obtain ⟨q, rfl⟩ := h5
      refine Submodule.mem_one.mpr ⟨q, ?_⟩
      simp only [algebraMap_int_eq, eq_intCast]; push_cast at hm; linarith
    · exfalso
      have hm4 : (5 : ℤ) ∣ m ^ 4 - 1 := by
        have key : ∀ r : ZMod 5, r ≠ 0 → r ^ 4 - 1 = 0 := by decide
        have hm0 : ((m : ℤ) : ZMod 5) ≠ 0 := fun e =>
          h5 (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).1 e)
        have h0 : ((m ^ 4 - 1 : ℤ) : ZMod 5) = 0 := by push_cast; exact key _ hm0
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h0
      obtain ⟨q, hq⟩ := hm4
      apply hcon (m ^ 3 • y) (L.smul_mem _ hy) q
      rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]
      have : (m : ℚ) ^ 4 - 1 = 5 * q := by exact_mod_cast hq
      push_cast
      have hBy : B v y = m / 5 := by linarith
      rw [hBy]; field_simp; linarith
  have hu5 : (5 : ℤ) • u ∈ lam B L v := ⟨L.smul_mem _ huL, 1 + 5 * n0, by
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, hn0, smul_eq_mul]; push_cast; ring⟩
  -- self-duality
  have hself : B.dualSubmodule (nb B L v) = nb B L v := by
    apply le_antisymm
    · intro z hz'
      have hzint : ∀ y ∈ nb B L v, ∃ n : ℤ, B z y = n := fun y hy => by
        obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hz' y hy); exact ⟨n, hn.symm⟩
      obtain ⟨t, ht⟩ := hzint _ (hlamN hu5)
      rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul] at ht
      set z' := z - t • v with hz'def
      have hz'L : z' ∈ L := by
        rw [← h.2.2.2.2.1]
        intro y hy
        obtain ⟨s, hs⟩ := five_int h hz hxL hy
        have hys : y - s • u ∈ lam B L v := by
          refine ⟨L.sub_mem hy (L.smul_mem _ huL), -(s * n0), ?_⟩
          rw [map_sub, ← Int.cast_smul_eq_zsmul ℚ, map_smul, hn0, smul_eq_mul]; push_cast
          have : B v y = s / 5 := by linarith
          rw [this]; ring
        obtain ⟨a1, ha1⟩ := hzint _ (hlamN hys)
        obtain ⟨a2, ha2⟩ := hys.2
        refine Submodule.mem_one.mpr ⟨a1 - t * a2 + s * (-(t * n0)), ?_⟩
        have e1 : B z' y = B z (y - s • u) - t * B v (y - s • u) + s * (B z u - t * B v u) := by
          have hy' : y = (y - s • u) + s • u := by abel
          conv_lhs => rw [hy']
          rw [hz'def]
          simp only [map_add, map_sub, LinearMap.sub_apply,
            ← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
        simp only [algebraMap_int_eq, eq_intCast]
        rw [e1, ha1, ha2, hn0]
        push_cast at ht ⊢
        have hzu : B z u = t / 5 := by linarith
        rw [hzu]; ring
      have hz'lam : z' ∈ lam B L v := by
        refine ⟨hz'L, ?_⟩
        obtain ⟨a, ha⟩ := hzint v hvN
        refine ⟨a - 2 * t, ?_⟩
        rw [hz'def, map_sub, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul, hv2, hsym.eq v z, ha]
        push_cast; ring
      exact mem_nb.2 ⟨z', hz'lam, t, by rw [hz'def]; abel⟩
    · intro a ha b hb
      obtain ⟨n, hn⟩ := hint a ha b hb
      exact Submodule.mem_one.mpr ⟨n, hn.symm⟩
  -- `Λ` is a lattice: inside `L`, containing `5 L`
  have : IsNoetherian ℤ L := isNoetherian_of_fg_of_noetherian L h.1.fg
  have hlamfg : (lam B L v).FG := Submodule.FG.of_le_of_isNoetherian (T := L) (fun y hy => hy.1)
  have h5L : ∀ y ∈ L, (5 : ℤ) • y ∈ lam B L v := fun y hy => by
    obtain ⟨n, hn⟩ := five_int h hz hxL hy
    refine ⟨L.smul_mem _ hy, n, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]; push_cast; exact hn
  have hlamspan : Submodule.span ℚ (lam B L v : Set E) = ⊤ := by
    rw [eq_top_iff, ← h.1.span_eq_top]
    refine Submodule.span_le.2 fun y hy => ?_
    have h1 : (5 : ℚ) • y ∈ Submodule.span ℚ (lam B L v : Set E) := by
      rw [show (5 : ℚ) • y = (5 : ℤ) • y by rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num]
      exact Submodule.subset_span (h5L y hy)
    have := Submodule.smul_mem _ (1 / 5 : ℚ) h1
    rwa [smul_smul, show (1 / 5 : ℚ) * 5 = 1 by norm_num, one_smul] at this
  have hlamlat : Submodule.IsFullLattice ℚ (lam B L v) :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hlamfg,
      span_eq_top := hlamspan }
  have hnd : B.Nondegenerate := by
    constructor
    · intro y hy; by_contra hn; exact (ne_of_gt (h.2.2.1 y hn)) (hy y)
    · intro y hy; by_contra hn; exact (ne_of_gt (h.2.2.1 y hn)) (hy y)
  have hlat := selfDual_isLattice B hnd (lam B L v) (nb B L v) hlamlat hlamN hself
  have hdim : Module.finrank ℚ E = 24 := by rw [← integer_finrank L h.1, h.2.2.2.2.2]
  refine ⟨⟨hlat, hsym, h.2.2.1, ?_, hself, (integer_finrank _ hlat).trans hdim⟩, ?_, hvN, hv2⟩
  · intro y hy
    obtain ⟨l, ⟨hlL, n1, hn1⟩, k, rfl⟩ := mem_nb.1 hy
    obtain ⟨m, hm⟩ := h.2.2.2.1 l hlL
    refine ⟨m + k * n1 + k * k, ?_⟩
    simp only [map_add, LinearMap.add_apply, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hm, hv2]
    rw [hsym.eq l v, hn1]
    push_cast; ring
  · refine ⟨hz.isom, fun y hy => ?_, hz.pow5, hz.nofix⟩
    obtain ⟨l, hl, k, rfl⟩ := mem_nb.1 hy
    refine mem_nb.2 ⟨ζ l - k • x, (lam B L v).sub_mem (zeta_lam h hz hxL hl)
      ((lam B L v).smul_mem _ (x_lam h hz hxL hx4 hxA)), k, ?_⟩
    rw [map_add, ← Int.cast_smul_eq_zsmul ℚ, map_smul, zeta_v hz]
    simp only [← Int.cast_smul_eq_zsmul ℚ]
    rw [← hvdef]
    module

end Nb

end SRG88O5O11.LeechNeighbor
