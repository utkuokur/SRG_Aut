import SRG88O5O11.LeechNeighbor
import Mathlib.Tactic.LinearCombination

/-!
# Two even unimodular 5-neighbours (neighbour route)

`Pair B N L Λ v w`: `N`, `L` even unimodular of rank 24, `Λ ≤ N ⊓ L`, `N = Λ + ℤv`, `L = Λ + ℤw`, `5v, 5w ∈ Λ`, and
`B(v, w) ≡ t/5 (mod ℤ)` with `5 ∤ t`.

* `Pair.even_mem`: **an even vector `z` with `B(z, Λ) ⊆ ℤ` lies in `N` or in `L`.**  (Write `z = z₁ + a w` with
  `z₁ ∈ N`; evenness forces `5 ∣ a` or `z₁ ∈ Λ`.)
* `Pair.gen_any`: `L = Λ + ℤw'` for every `w' ∈ L \ Λ`.
-/

namespace SRG88O5O11.NeighborPair

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (bilin_zsmul_left bilin_zsmul_right)
open IntegralLattices.EvenUnimodular

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}

/-- Two even unimodular lattices through a common sublattice of index 5. -/
structure Pair (B : BilinForm ℚ E) (N L Λ : Submodule ℤ E) (v w : E) : Prop where
  hN : PositiveEvenUnimodular B N 24
  hL : PositiveEvenUnimodular B L 24
  lamN : Λ ≤ N
  lamL : Λ ≤ L
  vN : v ∈ N
  wL : w ∈ L
  genN : ∀ g ∈ N, ∃ k : ℤ, g - k • v ∈ Λ
  genL : ∀ g ∈ L, ∃ k : ℤ, g - k • w ∈ Λ
  v5 : (5 : ℤ) • v ∈ Λ
  w5 : (5 : ℤ) • w ∈ Λ
  vw : ∃ t m : ℤ, ¬ (5 : ℤ) ∣ t ∧ B v w = t / 5 + m

variable {N L Λ : Submodule ℤ E} {v w : E}

theorem fourth_pow (t : ℤ) (ht : ¬ (5 : ℤ) ∣ t) : (5 : ℤ) ∣ t ^ 4 - 1 := by
  have key : ∀ r : ZMod 5, r ≠ 0 → r ^ 4 - 1 = 0 := by decide
  have ht0 : ((t : ℤ) : ZMod 5) ≠ 0 := fun e =>
    ht (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).1 e)
  have h0 : ((t ^ 4 - 1 : ℤ) : ZMod 5) = 0 := by push_cast; exact key _ ht0
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h0

/-- **An even vector of `Λ#` lies in `N` or in `L`.** -/
theorem Pair.even_mem (P : Pair B N L Λ v w) (z : E) (hz : ∀ y ∈ Λ, ∃ n : ℤ, B z y = n)
    (he : ∃ n : ℤ, B z z = 2 * n) : z ∈ N ∨ z ∈ L := by
  have hsym := P.hN.2.1
  obtain ⟨t, m, ht, htm⟩ := P.vw
  obtain ⟨s, hs⟩ := hz _ P.v5
  rw [bilin_zsmul_right] at hs
  -- `a = s t³`: `B(z − a w, v) ∈ ℤ`
  set a : ℤ := s * t ^ 3 with ha
  obtain ⟨q, hq⟩ := fourth_pow t ht
  set z₁ := z - a • w with hz₁
  have hz₁v : ∃ n : ℤ, B z₁ v = n := by
    refine ⟨-(s * q) - a * m, ?_⟩
    rw [hz₁, map_sub, LinearMap.sub_apply, bilin_zsmul_left, hsym.eq w v, htm]
    have hzv : B z v = s / 5 := by push_cast at hs; linarith
    rw [hzv, ha]
    have : (t : ℚ) ^ 4 = 1 + 5 * q := by
      have := congrArg (fun r : ℤ => (r : ℚ)) hq; push_cast at this; linarith
    push_cast
    linear_combination (-(s : ℚ) / 5) * this
  -- `z₁ ∈ N`
  have hz₁N : z₁ ∈ N := by
    rw [← P.hN.2.2.2.2.1]
    intro g hg
    obtain ⟨k, hk⟩ := P.genN g hg
    obtain ⟨n1, hn1⟩ := hz _ hk
    obtain ⟨n2, hn2⟩ := P.hL.int_of_mem P.wL (P.lamL hk)
    obtain ⟨n3, hn3⟩ := hz₁v
    refine Submodule.mem_one.mpr ⟨n1 - a * n2 + k * n3, ?_⟩
    have e1 : B z₁ g = B z₁ (g - k • v) + k * B z₁ v := by
      conv_lhs => rw [show g = (g - k • v) + k • v by abel]
      rw [map_add, bilin_zsmul_right]
    have e2 : B z₁ (g - k • v) = B z (g - k • v) - a * B w (g - k • v) := by
      rw [hz₁]
      simp only [map_sub, LinearMap.sub_apply, bilin_zsmul_left, bilin_zsmul_right]
      ring
    simp only [algebraMap_int_eq, eq_intCast]
    rw [e1, e2, hn1, hn2, hn3]
    push_cast; ring
  -- evenness
  obtain ⟨n, hn⟩ := he
  have hzz : z = z₁ + a • w := by rw [hz₁]; abel
  obtain ⟨k, hk⟩ := P.genN z₁ hz₁N
  obtain ⟨e1, he1⟩ := P.hN.2.2.2.1 z₁ hz₁N
  obtain ⟨e2, he2⟩ := P.hL.2.2.2.1 w P.wL
  obtain ⟨e3, he3⟩ := P.hL.int_of_mem P.wL (P.lamL hk)
  -- `B(z₁, w) = B(z₁ − k v, w) + k B(v, w)`
  have hz₁w : B z₁ w = e3 + k * (t / 5 + m) := by
    have : z₁ = (z₁ - k • v) + k • v := by abel
    rw [this, map_add, LinearMap.add_apply, bilin_zsmul_left, hsym.eq _ w, he3, htm]
  have hnorm : B z z = 2 * e1 + 2 * a * (e3 + k * (t / 5 + m)) + a ^ 2 * (2 * e2) := by
    rw [hzz]
    simp only [map_add, LinearMap.add_apply, bilin_zsmul_left, bilin_zsmul_right, he1, he2, hsym.eq w z₁, hz₁w]
    ring
  -- so `5 ∣ a k t`
  have hdiv : (5 : ℤ) ∣ a * k * t := by
    have h1 : (2 * a * k * t : ℚ) / 5 = 2 * n - 2 * e1 - 2 * a * e3 - 2 * a * k * m - a ^ 2 * 2 * e2 := by
      rw [hn] at hnorm; linarith
    have h2 : ((2 * a * k * t : ℤ) : ℚ) = 5 * ((2 * n - 2 * e1 - 2 * a * e3 - 2 * a * k * m -
        a ^ 2 * 2 * e2 : ℤ) : ℚ) := by push_cast; linarith
    have h3 : 2 * a * k * t = 5 * (2 * n - 2 * e1 - 2 * a * e3 - 2 * a * k * m - a ^ 2 * 2 * e2) := by
      exact_mod_cast h2
    have : (5 : ℤ) ∣ 2 * (a * k * t) := ⟨_, by rw [← h3]; ring⟩
    exact (Int.Prime.dvd_mul' (by norm_num) this).resolve_left (by norm_num)
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  rcases hp.dvd_or_dvd hdiv with hak | h5t
  · rcases hp.dvd_or_dvd hak with h5a | h5k
    · -- `5 ∣ a`: `z ∈ N`
      left
      obtain ⟨c, hc⟩ := h5a
      rw [hzz, hc, mul_comm, mul_smul]
      exact N.add_mem hz₁N (N.smul_mem _ (P.lamN P.w5))
    · -- `5 ∣ k`: `z₁ ∈ Λ`, `z ∈ L`
      right
      obtain ⟨c, hc⟩ := h5k
      have : z₁ = (z₁ - k • v) + c • ((5 : ℤ) • v) := by rw [hc, mul_comm, mul_smul]; abel
      rw [hzz, this]
      exact L.add_mem (L.add_mem (P.lamL hk) (L.smul_mem _ (P.lamL P.v5))) (L.smul_mem _ P.wL)
  · exact absurd h5t ht

/-- `L = Λ + ℤw'` for any `w' ∈ L \ Λ`. -/
theorem Pair.gen_any (P : Pair B N L Λ v w) {w' : E} (hw' : w' ∈ L) (hw'Λ : w' ∉ Λ) :
    ∀ g ∈ L, ∃ k : ℤ, g - k • w' ∈ Λ := by
  obtain ⟨j, hj⟩ := P.genL w' hw'
  have hj5 : ¬ (5 : ℤ) ∣ j := by
    rintro ⟨c, rfl⟩
    apply hw'Λ
    have : w' = (w' - (5 * c) • w) + c • ((5 : ℤ) • w) := by rw [mul_comm, mul_smul]; abel
    rw [this]; exact Λ.add_mem hj (Λ.smul_mem _ P.w5)
  obtain ⟨q, hq⟩ := fourth_pow j hj5
  intro g hg
  obtain ⟨k, hk⟩ := P.genL g hg
  refine ⟨k * j ^ 3, ?_⟩
  have hc : k * j ^ 3 * j = k + k * q * 5 := by linear_combination k * hq
  have e : g - (k * j ^ 3) • w' =
      (g - k • w) - (k * j ^ 3) • (w' - j • w) - (k * q) • ((5 : ℤ) • w) := by
    rw [smul_sub, smul_smul, smul_smul, hc, add_smul]
    abel
  rw [e]
  exact Λ.sub_mem (Λ.sub_mem hk (Λ.smul_mem _ hj)) (Λ.smul_mem _ P.w5)

end SRG88O5O11.NeighborPair
