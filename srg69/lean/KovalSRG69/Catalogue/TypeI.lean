import KovalSRG69.Catalogue.Check
import SMSFormula.Statements
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Positive definiteness and determinant of a row from its certificate

The certificate of the enumeration (`Setup.Represents`, `Setup.Valid`: `Λ G = Lᵀ diag(w) L` with `L` upper
triangular, `L_kk = d_{k+1} > 0`, `w_k d_k d_{k+1} = Λ`, `d_0 = 1`) also gives:

* `Represents.isPosDefGram`: `G` is symmetric and positive definite over `ℝ` (`Λ xᵀ G x = ∑_k w_k (L x)_k²`, and
  `L x = 0` only for `x = 0`), the condition `IsPosDefGram` of the SMS library;
* `Represents.det_eq`: `det G = d_n` (`Λⁿ det G = ∏_k w_k d_{k+1}² = Λⁿ d_n`).

So a row with `d_n = 1` and an odd diagonal entry is an odd unimodular lattice (`RowData.isTypeI`): the norm of a
vector is `∑_a x_a² G_aa` modulo 2, and the norm of the unit vector `e_i` is `G_ii`.
-/

namespace KovalSRG69.Catalogue

open Finset Matrix

namespace Setup

variable {S : Setup}

/-- The real form of the certificate: `Λ xᵀ G x = ∑_k w_k (L x)_k²`. -/
theorem Represents.quad_real {G : Matrix (Fin S.n) (Fin S.n) ℤ} (h : S.Represents G) (x : Fin S.n → ℝ) :
    (S.Λ : ℝ) * (x ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ x) =
      ∑ k ∈ range S.n, (S.w k : ℝ) * (∑ a : Fin S.n, (S.L k a : ℝ) * x a) ^ 2 := by
  have hG : ∀ a b : Fin S.n,
      (S.Λ : ℝ) * (G a b : ℝ) = ∑ k ∈ range S.n, (S.w k : ℝ) * (S.L k a : ℝ) * (S.L k b : ℝ) :=
    fun a b => by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (h a b)
  have L1 : (S.Λ : ℝ) * (x ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ x) =
      ∑ a : Fin S.n, ∑ b : Fin S.n, x a * x b * ((S.Λ : ℝ) * (G a b : ℝ)) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hk : ∀ k, (S.w k : ℝ) * (∑ a : Fin S.n, (S.L k a : ℝ) * x a) ^ 2 =
      ∑ a : Fin S.n, ∑ b : Fin S.n, x a * x b * ((S.w k : ℝ) * (S.L k a : ℝ) * (S.L k b : ℝ)) := fun k => by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  have L2 : ∑ k ∈ range S.n, (S.w k : ℝ) * (∑ a : Fin S.n, (S.L k a : ℝ) * x a) ^ 2 =
      ∑ a : Fin S.n, ∑ b : Fin S.n,
        x a * x b * ∑ k ∈ range S.n, (S.w k : ℝ) * (S.L k a : ℝ) * (S.L k b : ℝ) := by
    simp only [hk]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => by rw [mul_sum]
  rw [L1, L2]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hG a b]

/-- `L x = 0` only for `x = 0`: `L` is upper triangular with nonzero diagonal (at the last `a` with `x_a ≠ 0`,
`(L x)_a = L_aa x_a`). -/
theorem Valid.eq_zero_of_L (hv : S.Valid) {x : Fin S.n → ℝ}
    (h : ∀ k : Fin S.n, ∑ a : Fin S.n, (S.L k a : ℝ) * x a = 0) : x = 0 := by
  classical
  by_contra hx
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hx
  have hne : (univ.filter fun a => x a ≠ 0).Nonempty := ⟨a₀, mem_filter.2 ⟨mem_univ _, ha₀⟩⟩
  set a := (univ.filter fun a => x a ≠ 0).max' hne
  have ha : x a ≠ 0 := (mem_filter.1 (max'_mem _ hne)).2
  have hgt : ∀ b, a < b → x b = 0 := fun b hb => by
    by_contra hb'
    exact absurd (le_max' _ b (mem_filter.2 ⟨mem_univ _, hb'⟩)) (not_le.2 hb)
  have hrow := h a
  rw [sum_eq_single a (fun b _ hba => ?_) (fun h => absurd (mem_univ a) h)] at hrow
  · have hd : (S.L a a : ℝ) ≠ 0 := by
      rw [hv.diag a a.2]; exact_mod_cast (hv.dpos (a + 1) a.2).ne'
    exact ha ((mul_eq_zero.1 hrow).resolve_left hd)
  · rcases lt_or_gt_of_ne hba with hlt | hlt
    · rw [hv.upper a a.2 b hlt, Int.cast_zero, zero_mul]
    · rw [hgt b hlt, mul_zero]

/-- The certificate shows that `G` is positive definite (`IsPosDefGram` of the SMS library). -/
theorem Represents.isPosDefGram {G : Matrix (Fin S.n) (Fin S.n) ℤ} (h : S.Represents G) (hv : S.Valid) :
    SMSFormula.Statements.IsPosDefGram G := by
  have hΛ : (0 : ℤ) < S.Λ := by exact_mod_cast hv.Λpos
  have hsymm : G.IsSymm := IsSymm.ext fun a b => by
    have h1 := h a b
    have h2 := h b a
    have : (S.Λ : ℤ) * G b a = (S.Λ : ℤ) * G a b := by
      rw [h1, h2]; exact sum_congr rfl fun k _ => by ring
    exact mul_left_cancel₀ hΛ.ne' this
  refine ⟨hsymm, Matrix.PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun a b => ?_) fun x hx => ?_⟩
  · simp only [Matrix.map_apply, star_trivial]
    exact_mod_cast hsymm.apply a b
  · rw [star_trivial]
    have hq := h.quad_real x
    have hw : ∀ k < S.n, (0 : ℝ) < S.w k := fun k hk => by
      have := hv.wd k hk
      have hw0 : S.w k ≠ 0 := fun h0 => by rw [h0] at this; simp at this; exact hv.Λpos.ne' this.symm
      exact_mod_cast Nat.pos_of_ne_zero hw0
    have hpos : 0 < ∑ k ∈ range S.n, (S.w k : ℝ) * (∑ a : Fin S.n, (S.L k a : ℝ) * x a) ^ 2 := by
      by_contra hle
      have hz : ∀ k ∈ range S.n, (S.w k : ℝ) * (∑ a : Fin S.n, (S.L k a : ℝ) * x a) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun k hk => mul_nonneg (hw k (mem_range.1 hk)).le (sq_nonneg _)).1
          (le_antisymm (not_lt.1 hle) (sum_nonneg fun k hk => mul_nonneg (hw k (mem_range.1 hk)).le (sq_nonneg _)))
      exact hx (hv.eq_zero_of_L fun k => by
        have := hz k (mem_range.2 k.2)
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (hw k k.2).ne'))
    have hΛr : (0 : ℝ) < S.Λ := by exact_mod_cast hv.Λpos
    rw [← hq] at hpos
    exact pos_of_mul_pos_right hpos hΛr.le

/-- `∏_{k<m} w_k d_{k+1}² = Λᵐ d_m` (from `w_k d_k d_{k+1} = Λ` and `d_0 = 1`). -/
theorem Valid.prod_wd (hv : S.Valid) : ∀ m ≤ S.n, ∏ k ∈ range m, S.w k * S.d (k + 1) ^ 2 = S.Λ ^ m * S.d m
  | 0, _ => by simp [hv.d0]
  | m + 1, hm => by
    rw [prod_range_succ, hv.prod_wd m (by omega), pow_succ]
    have := hv.wd m (by omega)
    calc S.Λ ^ m * S.d m * (S.w m * S.d (m + 1) ^ 2) = S.Λ ^ m * (S.w m * S.d m * S.d (m + 1)) * S.d (m + 1) := by
          ring
      _ = S.Λ ^ m * S.Λ * S.d (m + 1) := by rw [this]

/-- The certificate gives the determinant: `det G = d_n`. -/
theorem Represents.det_eq {G : Matrix (Fin S.n) (Fin S.n) ℤ} (h : S.Represents G) (hv : S.Valid) :
    G.det = S.d S.n := by
  classical
  let Lm : Matrix (Fin S.n) (Fin S.n) ℤ := Matrix.of fun k a => S.L k a
  have hmat : (S.Λ : ℤ) • G = Lmᵀ * diagonal (fun k : Fin S.n => (S.w k : ℤ)) * Lm := by
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul, h a b, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_diagonal, transpose_apply, Lm, of_apply]
    ring
  have hup : Lm.IsUpperTriangular := fun k a hak => hv.upper k k.2 a hak
  have hdet : (S.Λ : ℤ) ^ S.n * G.det = ∏ k : Fin S.n, ((S.w k * S.d (k + 1) ^ 2 : ℕ) : ℤ) := by
    have := congrArg det hmat
    rw [det_smul, Fintype.card_fin, det_mul, det_mul, det_transpose, det_diagonal,
      det_of_isUpperTriangular hup] at this
    rw [this, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    simp only [Lm, of_apply, hv.diag k k.2]
    push_cast; ring
  rw [Fin.prod_univ_eq_prod_range (fun k => ((S.w k * S.d (k + 1) ^ 2 : ℕ) : ℤ)), ← Nat.cast_prod,
    hv.prod_wd S.n le_rfl] at hdet
  push_cast at hdet
  have hΛ : (S.Λ : ℤ) ^ S.n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hv.Λpos.ne')
  exact mul_left_cancel₀ hΛ hdet

end Setup

/-- An odd unimodular Gram matrix: determinant 1 and an odd diagonal entry (the norm of a unit vector). -/
theorem isTypeI_of_diag {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det = 1) (i : Fin n)
    (hi : G i i % 2 = 1) : SMSFormula.Statements.IsTypeI G := by
  classical
  refine ⟨hdet, Pi.single i 1, ?_⟩
  have : Pi.single i (1 : ℤ) ⬝ᵥ G *ᵥ Pi.single i 1 = G i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [this]
  exact Int.odd_iff.2 hi

namespace RowData

variable {R : RowData}

/-- The Gram matrix of a row with a valid certificate is positive definite. -/
theorem isPosDefGram (hs : R.StaticOK) : SMSFormula.Statements.IsPosDefGram R.G :=
  hs.represents.isPosDefGram hs.valid

/-- The determinant of the Gram matrix of a row is the last entry `d_n` of its certificate. -/
theorem det_G (hs : R.StaticOK) : R.G.det = nget R.d R.n :=
  hs.represents.det_eq hs.valid

/-- A row with `d_n = 1` and an odd diagonal entry `G_ii` is an odd unimodular lattice (both hypotheses by
`decide +kernel`). -/
theorem isTypeI (hs : R.StaticOK) (hd : nget R.d R.n = 1) (hodd : ∃ i < R.n, lget R.gram i i % 2 = 1) :
    SMSFormula.Statements.IsTypeI R.G :=
  let ⟨i, hi, hodd⟩ := hodd
  isTypeI_of_diag (by rw [det_G hs, hd, Nat.cast_one]) ⟨i, hi⟩ hodd

end RowData

end KovalSRG69.Catalogue
