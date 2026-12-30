import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# No root system `E₆` among the integer vectors of norm 2

The integer vectors of norm 2 are the vectors `±eᵢ ± eⱼ`, the roots of `D_n`.  They contain no six
vectors with the inner products of the simple roots of `E₆` (`no_E6`): the root lattice `E₆` does not
embed into `ℤⁿ`, so not into `D₁₆⁺`, whose roots are those of `D₁₆`.

Proof.  Let `r₂` be the branch node and `r₁, r₃, r₅` its neighbours (pairwise orthogonal, inner
product `−1` with `r₂`).  Each neighbour has a coordinate where `r₂` is non-zero and the neighbour
has the opposite sign (`exists_coord_neg`).  `r₂` has only two non-zero coordinates, so two of the
neighbours, `x` and `z`, do this at the same coordinate `c`: `x c = z c ≠ 0`.  Then `x + z` has norm 4
and the coordinate `±2` at `c`, so `x = −z` at all other coordinates, and `x − z` has even
coordinates (`sub_even`).  But in `E₆` some root `w` is adjacent to exactly one of `x`, `z`
(the end of an arm of length 2), so `⟨w, x − z⟩ = ±1` is odd.
-/

namespace SRG88O5O11.NoE6

open Finset

variable {n : ℕ}

theorem coord_bound (u : Fin n → ℤ) (h : ∑ c, u c ^ 2 = 2) (c : Fin n) : -1 ≤ u c ∧ u c ≤ 1 := by
  have h1 : u c ^ 2 ≤ ∑ c, u c ^ 2 :=
    Finset.single_le_sum (f := fun c => u c ^ 2) (fun i _ => sq_nonneg (u i)) (Finset.mem_univ c)
  rw [h] at h1
  constructor <;> nlinarith

theorem mul_nonneg_of (a b : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hb0 : b ≠ 0)
    (hab : a ≠ -b) : 0 ≤ a * b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all

/-- Two integer vectors of norm 2 with inner product `−1` have opposite non-zero entries at some
coordinate. -/
theorem exists_coord_neg (u v : Fin n → ℤ) (hu : ∑ c, u c ^ 2 = 2) (hv : ∑ c, v c ^ 2 = 2)
    (h : ∑ c, u c * v c = -1) : ∃ c, v c ≠ 0 ∧ u c = -v c := by
  by_contra hno
  have hterm : ∀ c, 0 ≤ u c * v c := by
    intro c
    by_cases hv0 : v c = 0
    · rw [hv0, mul_zero]
    · exact mul_nonneg_of (u c) (v c) (coord_bound u hu c) (coord_bound v hv c) hv0
        (fun hc => hno ⟨c, hv0, hc⟩)
  have hsum : 0 ≤ ∑ c, u c * v c := Finset.sum_nonneg fun c _ => hterm c
  omega

/-- Two orthogonal integer vectors of norm 2 with the same non-zero entry at some coordinate
differ by a vector with even coordinates. -/
theorem sub_even (x z : Fin n → ℤ) (hx : ∑ c, x c ^ 2 = 2) (hz : ∑ c, z c ^ 2 = 2)
    (hxz : ∑ c, x c * z c = 0) (c : Fin n) (hc : x c = z c) (hc0 : z c ≠ 0) :
    ∀ l, (2 : ℤ) ∣ x l - z l := by
  have hsum : ∑ l, (x l + z l) ^ 2 = 4 := by
    have e : ∀ l, (x l + z l) ^ 2 = x l ^ 2 + 2 * (x l * z l) + z l ^ 2 := fun l => by ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hz, hxz]
    norm_num
  have hzc : z c ^ 2 = 1 := by
    obtain ⟨h1, h2⟩ := coord_bound z hz c
    have h3 : z c = -1 ∨ z c = 1 := by omega
    rcases h3 with h3 | h3 <;> rw [h3] <;> norm_num
  have hsplit := Finset.add_sum_erase Finset.univ (fun l => (x l + z l) ^ 2) (Finset.mem_univ c)
  have hrest : ∑ l ∈ Finset.univ.erase c, (x l + z l) ^ 2 = 0 := by
    have h4 : (x c + z c) ^ 2 = 4 := by
      rw [hc]
      nlinarith
    rw [hsum, h4] at hsplit
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (x l + z l))).mp hrest
  intro l
  by_cases hl : l = c
  · rw [hl, hc, sub_self]
    exact dvd_zero 2
  · have h5 : (x l + z l) ^ 2 = 0 := hzero l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
    have h6 : x l + z l = 0 := by
      have := sq_eq_zero_iff.mp h5
      exact this
    exact ⟨-z l, by omega⟩

/-- The parity contradiction: `⟨w, x⟩ − ⟨w, z⟩ = −1` although `x − z` has even coordinates. -/
theorem odd_pairing (w x z : Fin n → ℤ) (hev : ∀ l, (2 : ℤ) ∣ x l - z l)
    (hwx : ∑ c, w c * x c = -1) (hwz : ∑ c, w c * z c = 0) : False := by
  have h1 : ∑ c, w c * (x c - z c) = -1 := by
    have e : ∀ c, w c * (x c - z c) = w c * x c - w c * z c := fun c => by ring
    simp only [e]
    rw [Finset.sum_sub_distrib, hwx, hwz]
    norm_num
  have h2 : (2 : ℤ) ∣ ∑ c, w c * (x c - z c) :=
    Finset.dvd_sum fun c _ => Dvd.dvd.mul_left (hev c) (w c)
  rw [h1] at h2
  omega

/-- **No `E₆` among the integer vectors of norm 2.**  `r₂` is the branch node, `r₁, r₃, r₅` its
neighbours, `r₀` is adjacent to `r₁` and `r₄` to `r₃`. -/
theorem no_E6 (r0 r1 r2 r3 r4 r5 : Fin n → ℤ)
    (n1 : ∑ c, r1 c ^ 2 = 2) (n2 : ∑ c, r2 c ^ 2 = 2) (n3 : ∑ c, r3 c ^ 2 = 2)
    (n5 : ∑ c, r5 c ^ 2 = 2)
    (h12 : ∑ c, r1 c * r2 c = -1) (h32 : ∑ c, r3 c * r2 c = -1) (h52 : ∑ c, r5 c * r2 c = -1)
    (h13 : ∑ c, r1 c * r3 c = 0) (h15 : ∑ c, r1 c * r5 c = 0) (h35 : ∑ c, r3 c * r5 c = 0)
    (h01 : ∑ c, r0 c * r1 c = -1) (h03 : ∑ c, r0 c * r3 c = 0) (h05 : ∑ c, r0 c * r5 c = 0)
    (h43 : ∑ c, r4 c * r3 c = -1) (h45 : ∑ c, r4 c * r5 c = 0) : False := by
  obtain ⟨c1, hc1, e1⟩ := exists_coord_neg r1 r2 n1 n2 h12
  obtain ⟨c3, hc3, e3⟩ := exists_coord_neg r3 r2 n3 n2 h32
  obtain ⟨c5, hc5, e5⟩ := exists_coord_neg r5 r2 n5 n2 h52
  by_cases h13c : c1 = c3
  · -- `r₁` and `r₃` share a coordinate; `r₀` is adjacent to `r₁` only
    have hc : r1 c3 = r3 c3 := by rw [← h13c, e1, h13c, e3]
    have hne : r3 c3 ≠ 0 := by rw [e3]; exact neg_ne_zero.mpr hc3
    exact odd_pairing r0 r1 r3 (sub_even r1 r3 n1 n3 h13 c3 hc hne) h01 h03
  by_cases h15c : c1 = c5
  · have hc : r1 c5 = r5 c5 := by rw [← h15c, e1, h15c, e5]
    have hne : r5 c5 ≠ 0 := by rw [e5]; exact neg_ne_zero.mpr hc5
    exact odd_pairing r0 r1 r5 (sub_even r1 r5 n1 n5 h15 c5 hc hne) h01 h05
  by_cases h35c : c3 = c5
  · have hc : r3 c5 = r5 c5 := by rw [← h35c, e3, h35c, e5]
    have hne : r5 c5 ≠ 0 := by rw [e5]; exact neg_ne_zero.mpr hc5
    exact odd_pairing r4 r3 r5 (sub_even r3 r5 n3 n5 h35 c5 hc hne) h43 h45
  · -- three different non-zero coordinates of `r₂`: its norm would be at least 3
    have hsq : ∀ c, r2 c ≠ 0 → 1 ≤ r2 c ^ 2 := by
      intro c hc
      have := sq_pos_of_ne_zero hc
      omega
    have hsub : ({c1, c3, c5} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun c => r2 c ^ 2) (fun i _ _ => sq_nonneg (r2 i))
    rw [n2, Finset.sum_insert (by simp [h13c, h15c]), Finset.sum_insert (by simp [h35c]),
      Finset.sum_singleton] at hle
    have := hsq c1 hc1
    have := hsq c3 hc3
    have := hsq c5 hc5
    omega

end SRG88O5O11.NoE6
