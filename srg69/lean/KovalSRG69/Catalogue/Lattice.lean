import KovalSRG69.Catalogue.Front
import Mathlib.Data.Matrix.Mul

/-!
# From the enumeration to the lattice

`Q G v = v ⬝ᵥ G *ᵥ v` and `Bf G v w = v ⬝ᵥ G *ᵥ w` for an integer Gram matrix `G` of size `n`.  A certificate `S`
belongs to `G` when `Λ G a b = ∑_k w_k L k a L k b` (`Setup.Represents`); then `Λ Q G v = T 0 (ext v)`
(`Represents.T_eq`).  Packed records are read back with `unpack` (`unpack_packFrom`), negated with `negPack`
(`negPack_packFrom`), and paired with a packed reversed vector by one product (`dot_packFrom`).
-/

namespace KovalSRG69.Catalogue

open Finset Matrix

variable {n : ℕ}

/-- The norm `vᵀ G v`. -/
def Q (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ := v ⬝ᵥ G *ᵥ v

/-- The inner product `vᵀ G w`. -/
def Bf (G : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) : ℤ := v ⬝ᵥ G *ᵥ w

/-- A vector indexed by `Fin n` as a vector indexed by `ℕ` (zero from `n` on). -/
def ext (v : Fin n → ℤ) : ℕ → ℤ := fun j => if h : j < n then v ⟨j, h⟩ else 0

theorem sum_range_ext (f : ℕ → ℤ) : ∑ j ∈ range n, f j = ∑ j : Fin n, f j :=
  (Fin.sum_univ_eq_sum_range f n).symm

namespace Setup

variable (S : Setup)

/-- The certificate belongs to the Gram matrix `G`. -/
def Represents (G : Matrix (Fin S.n) (Fin S.n) ℤ) : Prop :=
  ∀ a b : Fin S.n, (S.Λ : ℤ) * G a b = ∑ k ∈ range S.n, (S.w k : ℤ) * S.L k a * S.L k b

variable {S}

theorem Represents.T_eq {G : Matrix (Fin S.n) (Fin S.n) ℤ} (h : S.Represents G) (v : Fin S.n → ℤ) :
    (S.Λ : ℤ) * Q G v = S.T 0 (ext v) := by
  have L1 : (S.Λ : ℤ) * Q G v = ∑ a : Fin S.n, ∑ b : Fin S.n, v a * v b * ((S.Λ : ℤ) * G a b) := by
    unfold Q; simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hx : ∀ k, ∑ j ∈ range S.n, S.L k j * ext v j = ∑ a : Fin S.n, S.L k a * v a := fun k => by
    rw [sum_range_ext]; exact sum_congr rfl fun a _ => by simp [ext]
  have hk : ∀ k, (S.w k : ℤ) * (∑ a : Fin S.n, S.L k a * v a) ^ 2 =
      ∑ a : Fin S.n, ∑ b : Fin S.n, v a * v b * ((S.w k : ℤ) * S.L k a * S.L k b) := fun k => by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  have L2 : S.T 0 (ext v) = ∑ a : Fin S.n, ∑ b : Fin S.n, v a * v b *
      ∑ k ∈ range S.n, (S.w k : ℤ) * S.L k a * S.L k b := by
    unfold T ldot
    rw [Nat.Ico_zero_eq_range]
    simp only [hx, hk]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => by rw [mul_sum]
  rw [L1, L2]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h a b]

/-- The coordinate `j` of a packed vector. -/
def unpack (S : Setup) (X : ℕ) (j : ℕ) : ℤ := ((X / 2 ^ (S.F * j) % 2 ^ S.F : ℕ) : ℤ) - S.OFF

theorem unpack_packFrom (hdig : 2 * S.OFF ≤ 2 ^ S.F) (x : ℕ → ℤ) (hx : S.InRange 0 x) (j : ℕ) (hj : j < S.n) :
    S.unpack (S.packFrom 0 x) j = x j := by
  unfold unpack packFrom
  have h := div_mod_digit S.F (Ico 0 S.n) (fun i => i) (fun i => (x i + S.OFF).toNat) (fun k => ?_) j
  · rw [h, sum_filter, sum_eq_single j (fun i _ hij => ite_eq_right hij) (by simp [hj])]
    simp only [ite_true]
    rw [Int.toNat_of_nonneg (hx j (by simp [hj])).1.le]; ring
  · rw [sum_filter]
    by_cases hk : k < S.n
    · rw [sum_eq_single k (fun i _ hik => ite_eq_right hik) (by simp [hk])]
      simp only [ite_true]
      have := hx k (by simp [hk]); omega
    · rw [sum_eq_zero fun i hi => ite_eq_right (by simp at hi; omega)]; exact Nat.two_pow_pos _

/-- The packed zero vector. -/
def zeroPack (S : Setup) : ℕ := ∑ j ∈ Ico 0 S.n, S.OFF * 2 ^ (S.F * j)

/-- The packed negative `2 zeroPack - X`. -/
def negPack (S : Setup) (X : ℕ) : ℕ := 2 * S.zeroPack - X

theorem negPack_packFrom (x : ℕ → ℤ) (hx : S.InRange 0 x) :
    S.negPack (S.packFrom 0 x) = S.packFrom 0 (fun j => -x j) ∧ S.InRange 0 (fun j => -x j) := by
  have hin : S.InRange 0 (fun j => -x j) := fun j hj => by
    have := hx j hj; show 0 < -x j + S.OFF ∧ -x j + S.OFF < 2 * S.OFF; constructor <;> omega
  refine ⟨?_, hin⟩
  unfold negPack zeroPack packFrom
  show _ = ∑ j ∈ Ico 0 S.n, (-x j + S.OFF).toNat * 2 ^ (S.F * j)
  have hsum : ∑ j ∈ Ico 0 S.n, (x j + S.OFF).toNat * 2 ^ (S.F * j) +
      ∑ j ∈ Ico 0 S.n, (-x j + S.OFF).toNat * 2 ^ (S.F * j) = 2 * ∑ j ∈ Ico 0 S.n, S.OFF * 2 ^ (S.F * j) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := hx j hj
    rw [← add_mul, ← mul_assoc]; congr 1; omega
  omega

/-- A packed reversed vector: `∑_a a_a 2^(F (n-1-a))`. -/
def packRev (S : Setup) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Ico 0 S.n, a i * 2 ^ (S.F * (S.n - 1 - i))

/-- The digit of a product of a packed vector and a packed reversed vector: the dot product. -/
theorem dot_packFrom (x : ℕ → ℤ) (hx : S.InRange 0 x) (a : ℕ → ℕ) (Amax : ℕ) (ha : ∀ i < S.n, a i ≤ Amax)
    (hcarry : S.n * (2 * S.OFF) * Amax < 2 ^ S.F) :
    S.packFrom 0 x * S.packRev a / 2 ^ (S.F * (S.n - 1)) % 2 ^ S.F =
      ∑ i ∈ Ico 0 S.n, (x i + S.OFF).toNat * a i := by
  classical
  unfold packFrom packRev
  rw [mul_sum_pow]
  have hc : ∀ m, ∑ p ∈ (Ico 0 S.n ×ˢ Ico 0 S.n) with (p.1 + (S.n - 1 - p.2)) = m,
      (x p.1 + S.OFF).toNat * a p.2 < 2 ^ S.F := by
    intro m
    calc _ ≤ (∑ j ∈ Ico 0 S.n, (x j + S.OFF).toNat) * Amax :=
          digit_product_le _ _ _ _ (fun j => j) (fun j => S.n - 1 - j)
            (fun j1 h1 j2 h2 h => by simp only [coe_Ico, Set.mem_Ico] at h1 h2; simp only at h; omega)
            Amax (fun j hj => ha j (mem_Ico.1 hj).2) m
      _ ≤ (S.n * (2 * S.OFF)) * Amax := by
          apply Nat.mul_le_mul_right
          calc ∑ j ∈ Ico 0 S.n, (x j + S.OFF).toNat ≤ ∑ j ∈ Ico 0 S.n, 2 * S.OFF :=
                sum_le_sum fun j hj => by have := hx j hj; omega
            _ = S.n * (2 * S.OFF) := by rw [sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]
      _ < 2 ^ S.F := hcarry
  have hd := div_mod_digit S.F _ (fun p : ℕ × ℕ => p.1 + (S.n - 1 - p.2))
    (fun p => (x p.1 + S.OFF).toNat * a p.2) hc (S.n - 1)
  rw [hd, sum_filter, sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single j]
  · simp only [mem_Ico] at hj; rw [ite_eq_left (by omega)]
  · intro j' hj' hne
    simp only [mem_Ico] at hj hj'
    exact ite_eq_right (by omega)
  · intro h; exact absurd hj h

end Setup

end KovalSRG69.Catalogue
