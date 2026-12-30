import KovalSRG69.Catalogue.Scan
import KovalSRG69.Catalogue.Digits
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# One level of the enumeration

The certificate of a positive definite form (`Setup`): the rows `L k` of the fraction-free Cholesky factor, the
minors `d`, the weights `w` with `w k * d k * d (k+1) = Λ`, the scales `sc k * d k = Λ`; the form is
`T 0 x / Λ` with `T k x = ∑_{i ≥ k} w i (ℓ_i · x)²`.  `mkLevel` gives the packed data of the level of coordinate
`k`, and `Pof_eq`, `Bof_eq` show that the product in `Pof`, `Bof` computes `ℓ_k · x`:
`D v + P - B = ℓ_k · (x with x_k = v - OFF)` (`center_eq`).
-/

namespace KovalSRG69.Catalogue

open Finset

/-- A certificate for the enumeration of the vectors `x` with `T 0 x ≤ c Λ`. -/
structure Setup where
  n : ℕ
  F : ℕ
  OFF : ℕ
  c : ℕ
  Λ : ℕ
  L : ℕ → ℕ → ℤ
  d : ℕ → ℕ
  w : ℕ → ℕ
  sc : ℕ → ℕ
  /-- a bound for the entries of `L` -/
  Lmax : ℕ

namespace Setup

variable (S : Setup)

/-- `ℓ_k · x`. -/
def ldot (k : ℕ) (x : ℕ → ℤ) : ℤ := ∑ j ∈ range S.n, S.L k j * x j

/-- `T k x = ∑_{k ≤ i < n} w i (ℓ_i · x)²`. -/
def T (k : ℕ) (x : ℕ → ℤ) : ℤ := ∑ i ∈ Ico k S.n, (S.w i : ℤ) * S.ldot i x ^ 2

/-- The packed coordinates `x_j` for `k ≤ j < n`. -/
def packFrom (k : ℕ) (x : ℕ → ℤ) : ℕ := ∑ j ∈ Ico k S.n, (x j + S.OFF).toNat * 2 ^ (S.F * j)

/-- The level of coordinate `k`. -/
def mkLevel (k : ℕ) : Level where
  dk := S.d k
  D := S.d (k + 1)
  Lp := ∑ j ∈ Ioo k S.n, (S.L k j).toNat * 2 ^ (S.F * (S.n - 1 - j))
  Lm := ∑ j ∈ Ioo k S.n, (-S.L k j).toNat * 2 ^ (S.F * (S.n - 1 - j))
  cP := S.OFF * ∑ j ∈ Ioo k S.n, (-S.L k j).toNat
  cB := S.OFF * ∑ j ∈ Ioo k S.n, (S.L k j).toNat + S.d (k + 1) * S.OFF
  w := 2 ^ (S.F * k)

/-- The coordinates `k ≤ j < n` of `x` are in range. -/
def InRange (k : ℕ) (x : ℕ → ℤ) : Prop := ∀ j ∈ Ico k S.n, 0 < x j + S.OFF ∧ x j + S.OFF < 2 * S.OFF

/-- The levels of the coordinates `k-1, …, 0`. -/
def levelsBelow (k : ℕ) : List Level := ((List.range k).reverse).map S.mkLevel

/-- The constants of the kernel computation. -/
def consts (fuel : ℕ) : Consts := ⟨2 ^ (S.F * (S.n - 1)), 2 ^ S.F, 2 * S.OFF, S.OFF, S.c, fuel⟩

/-- The conditions of a certificate. -/
structure Valid : Prop where
  upper : ∀ k < S.n, ∀ j < k, S.L k j = 0
  diag : ∀ k < S.n, S.L k k = S.d (k + 1)
  dpos : ∀ k ≤ S.n, 0 < S.d k
  wd : ∀ k < S.n, S.w k * S.d k * S.d (k + 1) = S.Λ
  scd : ∀ k ≤ S.n, S.sc k * S.d k = S.Λ
  d0 : S.d 0 = 1
  Lbound : ∀ k < S.n, ∀ j < S.n, |S.L k j| ≤ S.Lmax
  noCarry : S.n * (2 * S.OFF) * S.Lmax < 2 ^ S.F
  npos : 0 < S.n
  Λpos : 0 < S.Λ

variable {S}

theorem Valid.sc_eq (hv : S.Valid) {k : ℕ} (hk : k < S.n) : S.sc k = S.w k * S.d (k + 1) := by
  have h1 := hv.scd k hk.le
  have h2 := hv.wd k hk
  have hd := hv.dpos k hk.le
  have : S.sc k * S.d k = S.w k * S.d (k + 1) * S.d k := by rw [h1, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right hd this

theorem Valid.sc_succ_eq (hv : S.Valid) {k : ℕ} (hk : k < S.n) : S.sc (k + 1) = S.w k * S.d k := by
  have h1 := hv.scd (k + 1) hk
  have h2 := hv.wd k hk
  have hd := hv.dpos (k + 1) hk
  have : S.sc (k + 1) * S.d (k + 1) = S.w k * S.d k * S.d (k + 1) := by rw [h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hd this

/-- The digit `(X * Lrev) / 2^(F (n-1)) % 2^F` of a packed partial vector and a packed reversed row. -/
theorem digit_dot (hv : S.Valid) (k : ℕ) (x : ℕ → ℤ) (hx : S.InRange (k + 1) x)
    (a : ℕ → ℕ) (ha : ∀ j < S.n, a j ≤ S.Lmax) :
    S.packFrom (k + 1) x * (∑ j ∈ Ioo k S.n, a j * 2 ^ (S.F * (S.n - 1 - j))) / 2 ^ (S.F * (S.n - 1)) %
        2 ^ S.F = ∑ j ∈ Ioo k S.n, (x j + S.OFF).toNat * a j := by
  classical
  unfold packFrom
  rw [mul_sum_pow]
  have hcarry : ∀ m, ∑ p ∈ (Ico (k + 1) S.n ×ˢ Ioo k S.n) with (p.1 + (S.n - 1 - p.2)) = m,
      (x p.1 + S.OFF).toNat * a p.2 < 2 ^ S.F := by
    intro m
    calc _ ≤ (∑ j ∈ Ico (k + 1) S.n, (x j + S.OFF).toNat) * S.Lmax :=
          digit_product_le _ _ _ _ (fun j => j) (fun j => S.n - 1 - j)
            (fun j1 h1 j2 h2 h => by simp only [coe_Ioo, Set.mem_Ioo] at h1 h2; simp only at h; omega)
            S.Lmax (fun j hj => ha j (mem_Ioo.1 hj).2) m
      _ ≤ (S.n * (2 * S.OFF)) * S.Lmax := by
          apply Nat.mul_le_mul_right
          calc ∑ j ∈ Ico (k + 1) S.n, (x j + S.OFF).toNat ≤ ∑ j ∈ Ico (k + 1) S.n, 2 * S.OFF :=
                sum_le_sum fun j hj => by have := hx j hj; omega
            _ = (S.n - (k + 1)) * (2 * S.OFF) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
            _ ≤ S.n * (2 * S.OFF) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < 2 ^ S.F := hv.noCarry
  have hd := div_mod_digit S.F _ (fun p : ℕ × ℕ => p.1 + (S.n - 1 - p.2))
    (fun p => (x p.1 + S.OFF).toNat * a p.2) hcarry (S.n - 1)
  rw [hd, sum_filter]
  rw [sum_product]
  have hIoo : Ioo k S.n = Ico (k + 1) S.n := by ext j; simp only [mem_Ioo, mem_Ico]; omega
  rw [hIoo]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single j]
  · simp only [mem_Ico] at hj; rw [ite_eq_left (by omega)]
  · intro j' hj' hne
    simp only [mem_Ico] at hj hj'
    exact ite_eq_right (by omega)
  · intro h; exact absurd hj h

theorem Pof_eq (K : Consts) (hd : Level) (X : ℕ) : Pof K hd X = X * hd.Lp / K.SH % K.MOD + hd.cP := rfl

theorem Bof_eq (K : Consts) (hd : Level) (X : ℕ) : Bof K hd X = X * hd.Lm / K.SH % K.MOD + hd.cB := rfl

/-- `x` with the coordinate `k` replaced by `a`. -/
def upd (x : ℕ → ℤ) (k : ℕ) (a : ℤ) : ℕ → ℤ := fun j => if j = k then a else x j

/-- `ℓ_k · x` only depends on the coordinates `j ≥ k`. -/
theorem Valid.ldot_congr (hv : S.Valid) (k : ℕ) (hk : k < S.n) (x y : ℕ → ℤ) (h : ∀ j ∈ Ico k S.n, x j = y j) :
    S.ldot k x = S.ldot k y := by
  unfold ldot
  refine sum_congr rfl fun j hj => ?_
  by_cases hjk : j < k
  · rw [hv.upper k hk j hjk, zero_mul, zero_mul]
  · rw [h j (mem_Ico.2 ⟨by omega, mem_range.1 hj⟩)]

/-- `T k x` only depends on the coordinates `j ≥ k`. -/
theorem Valid.T_congr (hv : S.Valid) (k : ℕ) (x y : ℕ → ℤ) (h : ∀ j ∈ Ico k S.n, x j = y j) :
    S.T k x = S.T k y := by
  unfold T
  refine sum_congr rfl fun i hi => ?_
  rw [hv.ldot_congr i (mem_Ico.1 hi).2 x y fun j hj => h j (mem_Ico.2 ⟨(mem_Ico.1 hi).1.trans (mem_Ico.1 hj).1, (mem_Ico.1 hj).2⟩)]

theorem T_nonneg (k : ℕ) (x : ℕ → ℤ) : 0 ≤ S.T k x :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)

theorem T_succ (k : ℕ) (hk : k < S.n) (x : ℕ → ℤ) : S.T k x = S.w k * S.ldot k x ^ 2 + S.T (k + 1) x := by
  unfold T
  rw [Finset.sum_eq_sum_Ico_succ_bot hk]

theorem Ioo_eq_Ico (k n : ℕ) : Ioo k n = Ico (k + 1) n := by
  ext j; simp only [mem_Ioo, mem_Ico]; omega

/-- `ℓ_k · x = d_{k+1} x_k + ∑_{j>k} L k j x_j`. -/
theorem Valid.ldot_split (hv : S.Valid) (k : ℕ) (hk : k < S.n) (x : ℕ → ℤ) :
    S.ldot k x = S.d (k + 1) * x k + ∑ j ∈ Ioo k S.n, S.L k j * x j := by
  unfold ldot
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) hk.le, sum_eq_sum_Ico_succ_bot hk,
    sum_eq_zero (fun j hj => by rw [hv.upper k hk j (mem_Ico.1 hj).2, zero_mul]), hv.diag k hk, Ioo_eq_Ico]
  ring

theorem toNat_cast_of_pos {a : ℤ} (h : 0 < a) : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h.le

/-- The centre: `d_{k+1} v + P - B = ℓ_k · (x with x_k = v - OFF)`. -/
theorem Valid.center_eq (hv : S.Valid) (fuel k : ℕ) (hk : k < S.n) (y : ℕ → ℤ) (hy : S.InRange (k + 1) y)
    (v : ℕ) :
    ((S.d (k + 1) * v + Pof (S.consts fuel) (S.mkLevel k) (S.packFrom (k + 1) y) : ℕ) : ℤ)
      - (Bof (S.consts fuel) (S.mkLevel k) (S.packFrom (k + 1) y) : ℤ)
      = S.ldot k (upd y k (v - S.OFF)) := by
  have hLp : ∀ j < S.n, (S.L k j).toNat ≤ S.Lmax := fun j hj => by
    have := hv.Lbound k hk j hj; rw [abs_le] at this; omega
  have hLm : ∀ j < S.n, (-S.L k j).toNat ≤ S.Lmax := fun j hj => by
    have := hv.Lbound k hk j hj; rw [abs_le] at this; omega
  rw [Pof_eq, Bof_eq]
  simp only [consts, mkLevel]
  rw [digit_dot hv k y hy _ hLp, digit_dot hv k y hy _ hLm, hv.ldot_split k hk]
  have hpos : ∀ j ∈ Ioo k S.n, (((y j + S.OFF).toNat : ℕ) : ℤ) = y j + S.OFF := fun j hj =>
    toNat_cast_of_pos (hy j (by rw [← Ioo_eq_Ico]; exact hj)).1
  have e1 : ∑ j ∈ Ioo k S.n, (((y j + S.OFF).toNat : ℕ) : ℤ) * ((S.L k j).toNat : ℤ) =
      ∑ j ∈ Ioo k S.n, (y j + S.OFF) * ((S.L k j).toNat : ℤ) :=
    sum_congr rfl fun j hj => by rw [hpos j hj]
  have e2 : ∑ j ∈ Ioo k S.n, (((y j + S.OFF).toNat : ℕ) : ℤ) * ((-S.L k j).toNat : ℤ) =
      ∑ j ∈ Ioo k S.n, (y j + S.OFF) * ((-S.L k j).toNat : ℤ) :=
    sum_congr rfl fun j hj => by rw [hpos j hj]
  have e3 : ∑ j ∈ Ioo k S.n, S.L k j * upd y k (v - S.OFF) j = ∑ j ∈ Ioo k S.n, S.L k j * y j :=
    sum_congr rfl fun j hj => by
      simp only [upd]; rw [ite_eq_right (by have := (mem_Ioo.1 hj).1; omega)]
  have e4 : upd y k (v - S.OFF) k = v - S.OFF := by simp [upd]
  have e5 : ∑ j ∈ Ioo k S.n, (y j + S.OFF) * ((S.L k j).toNat : ℤ) -
      ∑ j ∈ Ioo k S.n, (y j + S.OFF) * ((-S.L k j).toNat : ℤ) =
      ∑ j ∈ Ioo k S.n, S.L k j * y j +
        S.OFF * (∑ j ∈ Ioo k S.n, ((S.L k j).toNat : ℤ) - ∑ j ∈ Ioo k S.n, ((-S.L k j).toNat : ℤ)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := Int.toNat_sub_toNat_neg (S.L k j)
    linear_combination (y j + S.OFF) * this - S.OFF * this
  have e6 : ∑ j ∈ Ioo k S.n, ((S.L k j).toNat : ℤ) - ∑ j ∈ Ioo k S.n, ((-S.L k j).toNat : ℤ) =
      ∑ j ∈ Ioo k S.n, S.L k j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => Int.toNat_sub_toNat_neg _
  rw [e3, e4]
  push_cast
  rw [e1, e2]
  linear_combination e5

end Setup

end KovalSRG69.Catalogue
