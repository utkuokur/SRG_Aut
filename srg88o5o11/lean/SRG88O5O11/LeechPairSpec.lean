import SRG88O5O11.NeighborPair

/-!
# The Leech lattice and its neighbour as a `Pair`

`pair_spec`: with `v = (1 − ζ)⁻¹ x` (`x` of type A), `N = nb`, `Λ = lam`, there is `u ∈ L` with
`Pair B N L Λ v u`, and moreover
* `B(u, ζh − h) ∈ ℤ` for `h ∈ N` (`(1 − ζ⁻¹) u ∈ Λ`);
* `g ∈ N`, `B(u, g) ∈ ℤ` ⇒ `g ∈ L`.
-/

namespace SRG88O5O11.LeechNeighbor

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (bilin_zsmul_right)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.NeighborPair

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

variable (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) (hroot : ∀ y ∈ L, B y y ≠ 2)
  {x : E} (hxL : x ∈ L) (hx4 : B x x = 4) (hxA : B x (ζ x) = -1)
include h hz hroot hxL hx4 hxA

theorem exists_u : ∃ u ∈ L, ∃ n0 : ℤ, B (vA ζ x) u = 1 / 5 + n0 := by
  set v := vA ζ x
  have hv2 : B v v = 2 := v_norm hz h.2.1 hx4 hxA
  have hvL : v ∉ L := fun hv => hroot v hv hv2
  by_contra hcon
  push Not at hcon
  apply hvL
  rw [← h.2.2.2.2.1]
  intro y hy
  obtain ⟨m, hm⟩ := five_int h hz hxL hy
  by_cases h5 : (5 : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := h5
    refine Submodule.mem_one.mpr ⟨q, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast]; push_cast at hm; linarith
  · exfalso
    obtain ⟨q, hq⟩ := fourth_pow m h5
    apply hcon (m ^ 3 • y) (L.smul_mem _ hy) q
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]
    have : (m : ℚ) ^ 4 - 1 = 5 * q := by exact_mod_cast hq
    push_cast
    have hBy : B v y = m / 5 := by linarith
    rw [hBy]; field_simp; linarith

/-- **The pair.** -/
theorem pair_spec : ∃ u, Pair B (nb B L (vA ζ x)) L (lam B L (vA ζ x)) (vA ζ x) u ∧
    (∀ g ∈ nb B L (vA ζ x), ∃ n : ℤ, B u (ζ g - g) = n) ∧
    (∀ g ∈ nb B L (vA ζ x), (∃ n : ℤ, B u g = n) → g ∈ L) := by
  classical
  set v := vA ζ x with hvdef
  have hsym := h.2.1
  have hv2 : B v v = 2 := v_norm hz hsym hx4 hxA
  obtain ⟨hN, hzN, hvN, -⟩ := nb_spec h hz hroot hxL hx4 hxA
  obtain ⟨u, huL, n0, hn0⟩ := exists_u h hz hroot hxL hx4 hxA
  have hlamN : lam B L v ≤ nb B L v := le_sup_left
  have hlamL : lam B L v ≤ L := fun y hy => hy.1
  have hu5 : (5 : ℤ) • u ∈ lam B L v := ⟨L.smul_mem _ huL, 1 + 5 * n0, by
    rw [bilin_zsmul_right, hn0]; push_cast; ring⟩
  have hv5 : (5 : ℤ) • v ∈ lam B L v := by
    refine ⟨?_, 10, by rw [bilin_zsmul_right, hv2]; norm_num⟩
    have := five_v_mem hz hxL; rwa [show (5 : ℚ) • vA ζ x = (5 : ℤ) • vA ζ x by
      rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num] at this
  have hgenL : ∀ g ∈ L, ∃ k : ℤ, g - k • u ∈ lam B L v := by
    intro g hg
    obtain ⟨s, hs⟩ := five_int h hz hxL hg
    refine ⟨s, L.sub_mem hg (L.smul_mem _ huL), -(s * n0), ?_⟩
    rw [map_sub, bilin_zsmul_right, hn0]
    have : B v g = s / 5 := by linarith
    rw [this]; push_cast; ring
  have hgenN : ∀ g ∈ nb B L v, ∃ k : ℤ, g - k • v ∈ lam B L v := by
    intro g hg
    obtain ⟨l, hl, k, rfl⟩ := mem_nb.1 hg
    exact ⟨k, by simpa using hl⟩
  refine ⟨u, ⟨hN, h, hlamN, hlamL, hvN, huL, hgenN, hgenL, hv5, hu5, 1, n0, by norm_num, by
    rw [hn0]; push_cast; ring⟩, ?_, ?_⟩
  · -- `B(u, ζg − g) = B((ζ⁴ − 1) u, g)` and `(ζ⁴ − 1) u ∈ Λ`
    intro g hg
    have e : B u (ζ g - g) = B ((⇑ζ)^[4] u - u) g := by
      rw [map_sub, map_sub, LinearMap.sub_apply, B_it_left hz 4, it_mod hz]; rfl
    have hmem : (⇑ζ)^[4] u - u ∈ lam B L v := by
      refine ⟨L.sub_mem (it_mem hz 4 huL) huL, ?_⟩
      -- `B(v, ζ⁴u − u) = B(ζv − v, u)`, and `ζv − v = −x`
      have e2 : B v ((⇑ζ)^[4] u - u) = -B x u := by
        rw [map_sub, show B v ((⇑ζ)^[4] u) = B (ζ v) u by
          rw [show ζ v = (⇑ζ)^[1] v from rfl, B_it_left hz 1], zeta_v hz]
        simp only [map_sub, LinearMap.sub_apply]; ring
      obtain ⟨n, hn⟩ := h.int_of_mem hxL huL
      exact ⟨-n, by rw [e2, hn]; push_cast; ring⟩
    obtain ⟨n, hn⟩ := hN.int_of_mem (hlamN hmem) hg
    exact ⟨n, by rw [e, hn]⟩
  · intro g hg ⟨n, hn⟩
    obtain ⟨l, hl, k, rfl⟩ := mem_nb.1 hg
    -- `B(u, l + k v) ∈ ℤ` forces `5 ∣ k`
    obtain ⟨m, hm⟩ := h.int_of_mem huL (hlamL hl)
    have hk : (5 : ℤ) ∣ k := by
      have e : B u (l + k • v) = m + k * (1 / 5 + n0) := by
        rw [map_add, bilin_zsmul_right, hm, hsym.eq u v, hn0]
      rw [e] at hn
      have : (k : ℚ) = 5 * (n - m - k * n0) := by linarith
      exact ⟨n - m - k * n0, by exact_mod_cast this⟩
    obtain ⟨c, rfl⟩ := hk
    rw [mul_comm, mul_smul]
    exact L.add_mem (hlamL hl) (L.smul_mem _ (hlamL hv5))

end SRG88O5O11.LeechNeighbor
