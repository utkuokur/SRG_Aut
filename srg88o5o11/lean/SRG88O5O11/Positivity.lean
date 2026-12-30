import SRG88O5O11.SearchSound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Order

/-!
# Positivity over the complex numbers

For a complex 11th root of unity `ζ ≠ 1` and `k ≠ 0` the matrix `M = 3 − B` of a graph in standard
form (`Mmat H (chiZ ζ k)`) is Hermitian and satisfies `M² = 9 M`.  Hence `M` and `9 − M` are
positive semidefinite, and every principal minor of both is a non-negative real number
(`det_submatrix_Mmat_nonneg`, `det_submatrix_Nmat_nonneg`).  The search uses this for three orbits
at a time: it discards about 95 % of the triples before any search.
-/

namespace SRG88O5O11

open Finset Matrix

open scoped ComplexOrder

/-! ### Characters from an 11th root of unity in any field -/

section GenericChar

variable {K : Type*} [Field K] (z : K)

/-- The character `chiZ z k a = z ^ (k a)`. -/
def chiZ (k a : ZMod 11) : K := z ^ (k.val * a.val)

theorem chiZ_zero (k : ZMod 11) : chiZ z k 0 = 1 := by simp [chiZ]

theorem chiZ_comm (k a : ZMod 11) : chiZ z k a = chiZ z a k := by simp [chiZ, mul_comm]

variable {z}

theorem chiZ_add (hz : z ^ 11 = 1) (k a b : ZMod 11) :
    chiZ z k (a + b) = chiZ z k a * chiZ z k b := by
  have hk11 : (z ^ k.val) ^ 11 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  simp only [chiZ]
  rw [ZMod.val_add, pow_mul, pow_mul, pow_mul, ← pow_add, ← pow_eq_pow_mod _ hk11]

theorem sum_chiZ (hz : z ^ 11 = 1) (hz1 : z ≠ 1) {k : ZMod 11} (hk : k ≠ 0) :
    ∑ a, chiZ z k a = 0 := by
  have hne : z ^ k.val ≠ 1 := by
    intro h
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hord : orderOf z = 11 := orderOf_eq_prime hz hz1
    have hdvd : orderOf z ∣ k.val := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hdvd
    have hpos : 0 < k.val := ZMod.val_pos.2 hk
    have hlt : k.val < 11 := ZMod.val_lt k
    have := Nat.le_of_dvd hpos hdvd
    omega
  have hsum : ∑ a : ZMod 11, chiZ z k a = ∑ i ∈ Finset.range 11, (z ^ k.val) ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (z ^ k.val) ^ i) 11]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [chiZ, pow_mul]
    rfl
  have hgeom := mul_geom_sum (z ^ k.val) 11
  have hk11 : (z ^ k.val) ^ 11 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  rw [hk11, sub_self] at hgeom
  rw [hsum]
  exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hne)

theorem chiZ_nontrivial (hz : z ^ 11 = 1) (hz1 : z ≠ 1) {k : ZMod 11} (hk : k ≠ 0) :
    NontrivialChar (chiZ z k) :=
  ⟨chiZ_add hz k, chiZ_zero z k, sum_chiZ hz hz1 hk⟩

theorem chiZ_neg_mul (hz : z ^ 11 = 1) (k a : ZMod 11) : chiZ z k (-a) * chiZ z k a = 1 := by
  rw [← chiZ_add hz, neg_add_cancel, chiZ_zero]

end GenericChar

/-! ### The complex matrices -/

section Complex

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] {ζ : ℂ}

theorem conj_chiZ (hζ : ζ ^ 11 = 1) (k a : ZMod 11) :
    (starRingEnd ℂ) (chiZ ζ k a) = chiZ ζ k (-a) := by
  have hn : ‖chiZ ζ k a‖ = 1 := by
    unfold chiZ
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ (by norm_num), one_pow]
  rw [← Complex.inv_eq_conj hn]
  exact (eq_inv_of_mul_eq_one_left (chiZ_neg_mul hζ k a)).symm

theorem Mmat_conjTranspose (hH : ShiftInvariant H) (hζ : ζ ^ 11 = 1) (k : ZMod 11) :
    (Mmat H (chiZ ζ k))ᴴ = Mmat H (chiZ ζ k) := by
  ext i j
  have h1 : (starRingEnd ℂ) (if j = i then (3 : ℂ) else 0) = if i = j then 3 else 0 := by
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl]
      exact map_ofNat (starRingEnd ℂ) 3
    · simp [h, Ne.symm h]
  rw [Matrix.conjTranspose_apply, Mmat_apply ℂ, Mmat_apply ℂ, blockHat_eq_sum, blockHat_eq_sum,
    Complex.star_def, map_sub, map_sum, h1, Finset.sum_congr rfl fun d _ => conj_chiZ hζ k d,
    sum_blk_swap hH (fun d => chiZ ζ k (-d)) i j]
  simp only [neg_neg]

/-- **`M = 3 − B` is positive semidefinite.** -/
theorem Mmat_posSemidef (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) (hζ : ζ ^ 11 = 1)
    (hζ1 : ζ ≠ 1) {k : ZMod 11} (hk : k ≠ 0) : (Mmat H (chiZ ζ k)).PosSemidef := by
  have hsq := Mmat_sq ℂ hH hsrg (chiZ_nontrivial hζ hζ1 hk)
  have hherm := Mmat_conjTranspose hH hζ k
  have h : Mmat H (chiZ ζ k) =
      ((1 / 3 : ℂ) • Mmat H (chiZ ζ k))ᴴ * ((1 / 3 : ℂ) • Mmat H (chiZ ζ k)) := by
    rw [Matrix.conjTranspose_smul, hherm, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h3 : star (1 / 3 : ℂ) * (1 / 3) * ((9 : ℕ) : ℂ) = 1 := by
      simp
      norm_num
    rw [h3, one_smul]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `N = 9 − M`. -/
def Nmat (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] {K : Type*} [CommRing K]
    (χ : ZMod 11 → K) : Matrix (Fin 8) (Fin 8) K :=
  9 • (1 : Matrix (Fin 8) (Fin 8) K) - Mmat H χ

/-- **`9 − M` is positive semidefinite.** -/
theorem Nmat_posSemidef (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) (hζ : ζ ^ 11 = 1)
    (hζ1 : ζ ≠ 1) {k : ZMod 11} (hk : k ≠ 0) : (Nmat H (chiZ ζ k)).PosSemidef := by
  have hsq := Mmat_sq ℂ hH hsrg (chiZ_nontrivial hζ hζ1 hk)
  have hherm := Mmat_conjTranspose hH hζ k
  have hNherm : (Nmat H (chiZ ζ k))ᴴ = Nmat H (chiZ ζ k) := by
    unfold Nmat
    rw [Matrix.conjTranspose_sub, hherm, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hNsq : Nmat H (chiZ ζ k) * Nmat H (chiZ ζ k) = 9 • Nmat H (chiZ ζ k) := by
    unfold Nmat
    rw [sub_mul, mul_sub, mul_sub, hsq]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    module
  have h : Nmat H (chiZ ζ k) =
      ((1 / 3 : ℂ) • Nmat H (chiZ ζ k))ᴴ * ((1 / 3 : ℂ) • Nmat H (chiZ ζ k)) := by
    rw [Matrix.conjTranspose_smul, hNherm, Matrix.smul_mul, Matrix.mul_smul, hNsq, smul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h3 : star (1 / 3 : ℂ) * (1 / 3) * ((9 : ℕ) : ℂ) = 1 := by
      simp
      norm_num
    rw [h3, one_smul]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Every principal minor of `M` is non-negative.** -/
theorem det_submatrix_Mmat_nonneg (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9)
    (hζ : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) {k : ZMod 11} (hk : k ≠ 0) {t : ℕ} (e : Fin t → Fin 8) :
    0 ≤ ((Mmat H (chiZ ζ k)).submatrix e e).det :=
  ((Mmat_posSemidef hH hsrg hζ hζ1 hk).submatrix e).det_nonneg

/-- **Every principal minor of `9 − M` is non-negative.** -/
theorem det_submatrix_Nmat_nonneg (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9)
    (hζ : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) {k : ZMod 11} (hk : k ≠ 0) {t : ℕ} (e : Fin t → Fin 8) :
    0 ≤ ((Nmat H (chiZ ζ k)).submatrix e e).det :=
  ((Nmat_posSemidef hH hsrg hζ hζ1 hk).submatrix e).det_nonneg

end Complex

end SRG88O5O11
