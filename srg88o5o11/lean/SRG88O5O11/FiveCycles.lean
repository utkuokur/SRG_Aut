import SRG88O5O11.CensusRealization
import SRG88O5O11.FiveRow
import SRG88O5O11.Idempotent
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Real.Irrational

/-!
# Order 5: fifteen vertices are adjacent to their image

For an automorphism `σ` of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)`,
exactly 15 vertices `x` are adjacent to `σ x`, and exactly 15 are adjacent to `σ² x`
(`card_adj_apply_eq_fifteen`).  So three orbits are 5-cycles with `x ~ σ x`, three are 5-cycles with
`x ~ σ² x`, and the census lattice of the orbit sums has rank 9.

The proof.  `W = T/9 − 5J/72` is the projection on the eigenspaces of 27 and −6 (`T = 3 − A + J`), so
`E = 1 − W` projects on the eigenspace of 3, of dimension 55.  For an automorphism `τ` with `φ` fixed
vertices and `a` vertices adjacent to their image, `tr(P_τ E) = (6φ + a − 33)/9`.  With a primitive
fifth root of unity `c`, the matrix `Π = (1/5) Σ_j c^j P_σ^j E` is idempotent, so its trace is a
natural number `r`:

  `5 r = 55 + n₁ (c + c⁴) + n₂ (c² + c³)`,  `n_i = (a_i − 15)/9`.

As `c + c⁴` is irrational, `n₁ = n₂ = 55 − 5r`, and `a₁ = a₂ = 510 − 45 r`.  No vertex is adjacent
to both `σ x` and `σ² x`, so `a₁ + a₂ ≤ 88`, which leaves 15.
-/

namespace SRG88O5O11

open Finset Matrix

section PermMat

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (K : Type*) [Field K]

/-- The permutation matrix of an automorphism: `P e_y = e_{σ y}`. -/
def pm (σ : G ≃g G) : Matrix V V K := Matrix.of fun x y => if σ y = x then 1 else 0

omit [Fintype V] in
theorem pm_apply (σ : G ≃g G) (x y : V) : pm K σ x y = if σ y = x then 1 else 0 := rfl

omit [Fintype V] in
theorem pm_one : pm K (1 : G ≃g G) = 1 := by
  ext x y
  simp [pm_apply, Matrix.one_apply, eq_comm]

theorem pm_mul (σ τ : G ≃g G) : pm K σ * pm K τ = pm K (σ * τ) := by
  ext x z
  simp only [Matrix.mul_apply, pm_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rfl

theorem pm_pow (σ : G ≃g G) (k : ℕ) : pm K σ ^ k = pm K (σ ^ k) := by
  induction k with
  | zero => simp [pm_one]
  | succ k ih => rw [pow_succ, ih, pm_mul, pow_succ]

/-- The trace of `P_σ M` is the sum of the entries `M y (σ y)`. -/
theorem trace_pm_mul (σ : G ≃g G) (M : Matrix V V K) : (pm K σ * M).trace = ∑ y, M y (σ y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pm_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- A matrix that is invariant under `σ` commutes with `P_σ`. -/
theorem pm_commute (σ : G ≃g G) (M : Matrix V V K) (h : ∀ x y, M (σ x) (σ y) = M x y) :
    pm K σ * M = M * pm K σ := by
  ext x z
  simp only [Matrix.mul_apply, pm_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  have e : ∀ y, (σ y = x) = (σ.symm x = y) := by
    intro y
    apply propext
    constructor
    · intro hy
      rw [← hy]
      simp
    · intro hy
      rw [← hy]
      simp
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have h2 := h (σ.symm x) z
  simp only [RelIso.apply_symm_apply] at h2
  exact h2.symm

end PermMat

section Idempotent

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] [CharZero K]

/-- If `R⁵ = 1`, then `(1/5)(1 + R + R² + R³ + R⁴)` is idempotent. -/
theorem geom_idempotent (R : Matrix n n K) (h5 : R ^ 5 = 1) :
    ((1 / 5 : K) • ∑ j ∈ range 5, R ^ j) * ((1 / 5 : K) • ∑ j ∈ range 5, R ^ j) =
      (1 / 5 : K) • ∑ j ∈ range 5, R ^ j := by
  set S := ∑ j ∈ range 5, R ^ j with hS
  have h1 : (1 - R) * S = 0 := by
    rw [hS, mul_neg_geom_sum, h5, sub_self]
  have hRS : R * S = S := by
    have : S - R * S = 0 := by
      rw [← h1]
      noncomm_ring
    exact (sub_eq_zero.mp this).symm
  have hpow : ∀ j : ℕ, R ^ j * S = S := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hRS, ih]
  have hSS : S * S = (5 : K) • S := by
    conv_lhs => rw [hS, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun j _ => hpow j]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K]
    norm_num
  rw [Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul, smul_smul]
  norm_num

end Idempotent

section FiveCycles

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj] (K : Type*) [Field K] [CharZero K]

/-- The projection on the eigenspaces of 27 and −6: `W = T/9 − 5J/72`. -/
noncomputable def projW (K : Type*) [Field K] (G : SimpleGraph (Fin 88)) [DecidableRel G.Adj] : Matrix (Fin 88) (Fin 88) K :=
  Matrix.of fun x y => (censusForm G x y : K) / 9 - 5 / 72

omit [CharZero K] in
theorem projW_apply (x y : Fin 88) : projW K G x y = (censusForm G x y : K) / 9 - 5 / 72 := rfl

/-- `W² = W`. -/
theorem projW_mul_self (hG : IsSRG88 G) : projW K G * projW K G = projW K G := by
  ext x y
  have h2 : (∑ z, (censusForm G x z : K) * (censusForm G z y : K)) = 9 * (censusForm G x y : K) + 40 := by
    exact_mod_cast sum_censusForm_mul hG x y
  have hr : (∑ z, (censusForm G x z : K)) = 64 := by
    exact_mod_cast sum_censusForm_row hG x
  have hc : (∑ z, (censusForm G z y : K)) = 64 := by
    have h' : ∑ z, censusForm G z y = 64 := by
      rw [← sum_censusForm_row hG y]
      exact Finset.sum_congr rfl fun z _ => (censusForm_isSymm G).apply y z
    exact_mod_cast h'
  have hcard : (∑ _z : Fin 88, (1 : K)) = 88 := by
    simp
  have e : ∀ z, projW K G x z * projW K G z y =
      ((censusForm G x z : K) * (censusForm G z y : K)) * (1 / 81) - (censusForm G x z : K) * (5 / 648)
        - (censusForm G z y : K) * (5 / 648) + 1 * (25 / 5184) := by
    intro z
    rw [projW_apply, projW_apply]
    ring
  rw [Matrix.mul_apply, projW_apply]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h2, hr, hc, hcard]
  ring

/-- The form is invariant under an automorphism. -/
theorem censusForm_map (τ : G ≃g G) (x y : Fin 88) : censusForm G (τ x) (τ y) = censusForm G x y := by
  rw [censusForm_apply, censusForm_apply]
  have h1 : τ x = τ y ↔ x = y := τ.injective.eq_iff
  have h2 : G.Adj (τ x) (τ y) ↔ G.Adj x y := τ.map_rel_iff
  simp only [h1, h2]

omit [CharZero K] in
theorem projW_map (τ : G ≃g G) (x y : Fin 88) : projW K G (τ x) (τ y) = projW K G x y := by
  rw [projW_apply, projW_apply, censusForm_map]

/-- `T y (τ y) = 1 + 3 [τ y = y] − [y ~ τ y]`. -/
theorem censusForm_apply_map (τ : G ≃g G) (y : Fin 88) :
    censusForm G y (τ y) = 1 + 3 * (if τ y = y then 1 else 0) - (if G.Adj y (τ y) then 1 else 0) := by
  rw [censusForm_apply]
  by_cases h : τ y = y
  · have h' : y = τ y := h.symm
    simp [h]
  · have h' : ¬y = τ y := fun e => h e.symm
    by_cases ha : G.Adj y (τ y) <;> simp [h, h', ha]

/-- **The trace of `P_τ (1 − W)`** for an automorphism with `φ` fixed vertices and `a` vertices
adjacent to their image: `(6φ + a − 33)/9`. -/
theorem trace_pm_proj (τ : G ≃g G) :
    (pm K τ * (1 - projW K G)).trace = ((6 * (phi τ : K) + (adjCount τ : K) - 33) / 9) := by
  rw [trace_pm_mul]
  have hfix : (∑ y : Fin 88, (if τ y = y then (1 : K) else 0)) = (phi τ : K) := by
    rw [Finset.sum_boole]
    rfl
  have hadj : (∑ y : Fin 88, (if G.Adj y (τ y) then (1 : K) else 0)) = (adjCount τ : K) := by
    rw [Finset.sum_boole]
    rfl
  have e : ∀ y : Fin 88, (1 - projW K G) y (τ y) =
      (if τ y = y then (1 : K) else 0) * (2 / 3) + (if G.Adj y (τ y) then (1 : K) else 0) * (1 / 9)
        - 1 * (1 / 24) := by
    intro y
    rw [Matrix.sub_apply, projW_apply, censusForm_apply_map, Matrix.one_apply]
    have h1 : (y = τ y) = (τ y = y) := propext eq_comm
    simp only [h1]
    push_cast
    by_cases h : τ y = y <;> by_cases ha : G.Adj y (τ y) <;> simp [h, ha] <;> ring
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hfix, hadj]
  simp
  ring

/-- The polynomial `x² + x − 1` has no rational root. -/
theorem no_rat_root (q : ℚ) : q ^ 2 + q - 1 ≠ 0 := by
  intro h
  have h5 : ((2 * q + 1 : ℚ) : ℝ) ^ 2 = 5 := by
    have h' : (2 * q + 1) ^ 2 = 5 := by nlinarith [h]
    exact_mod_cast h'
  have hirr : Irrational (Real.sqrt ((5 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt Nat.prime_five
  apply hirr
  refine ⟨|2 * q + 1|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h5]
  norm_num

omit [DecidableRel G.Adj] in
theorem phi_one : phi (1 : G ≃g G) = 88 := by
  unfold phi
  simp

/-- **Exactly 15 vertices are adjacent to their image under `σ`, and exactly 15 to their image
under `σ²`.** -/
theorem card_adj_apply_eq_fifteen (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) :
    adjCount σ = 15 ∧ adjCount (σ ^ 2) = 15 := by
  obtain ⟨c, hc5, hcsum⟩ : ∃ c : ℂ, c ^ 5 = 1 ∧ ∑ j ∈ range 5, c ^ j = 0 := by
    have hp := Complex.isPrimitiveRoot_exp 5 (by norm_num)
    exact ⟨_, hp.pow_eq_one, hp.geom_sum_eq_zero (by norm_num)⟩
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  have hEE : (1 - projW ℂ G) * (1 - projW ℂ G) = 1 - projW ℂ G := by
    have h := projW_mul_self ℂ hG
    calc (1 - projW ℂ G) * (1 - projW ℂ G) = 1 - projW ℂ G - projW ℂ G + projW ℂ G * projW ℂ G := by
          noncomm_ring
      _ = 1 - projW ℂ G := by
          rw [h]
          abel
  have hinv : ∀ x y, (1 - projW ℂ G) (σ x) (σ y) = (1 - projW ℂ G) x y := by
    intro x y
    simp only [Matrix.sub_apply, Matrix.one_apply, projW_map, σ.injective.eq_iff]
  have hPE : pm ℂ σ * (1 - projW ℂ G) = (1 - projW ℂ G) * pm ℂ σ := pm_commute ℂ σ _ hinv
  have hR5 : (c • pm ℂ σ) ^ 5 = 1 := by
    rw [smul_pow, hc5, one_smul, pm_pow, hσ5, pm_one]
  have hRE : (c • pm ℂ σ) * (1 - projW ℂ G) = (1 - projW ℂ G) * (c • pm ℂ σ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hPE]
  have hpowE : ∀ j : ℕ, (c • pm ℂ σ) ^ j * (1 - projW ℂ G) = (1 - projW ℂ G) * (c • pm ℂ σ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hRE, ← mul_assoc, ih, mul_assoc]
  have hQQ := geom_idempotent (c • pm ℂ σ) hR5
  have hQE : ((1 / 5 : ℂ) • ∑ j ∈ range 5, (c • pm ℂ σ) ^ j) * (1 - projW ℂ G) =
      (1 - projW ℂ G) * ((1 / 5 : ℂ) • ∑ j ∈ range 5, (c • pm ℂ σ) ^ j) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    refine congrArg _ ?_
    exact Finset.sum_congr rfl fun j _ => hpowE j
  have hidem : (((1 / 5 : ℂ) • ∑ j ∈ range 5, (c • pm ℂ σ) ^ j) * (1 - projW ℂ G)) *
      (((1 / 5 : ℂ) • ∑ j ∈ range 5, (c • pm ℂ σ) ^ j) * (1 - projW ℂ G)) =
      ((1 / 5 : ℂ) • ∑ j ∈ range 5, (c • pm ℂ σ) ^ j) * (1 - projW ℂ G) := by
    rw [mul_assoc, ← mul_assoc (1 - projW ℂ G), ← hQE, mul_assoc _ (1 - projW ℂ G), hEE, ← mul_assoc, hQQ]
  have hrank := GraphCert.matrix_trace_eq_rank_of_idempotent _ hidem
  have htr : (((1 / 5 : ℂ) • ∑ j ∈ range 5, (c • pm ℂ σ) ^ j) * (1 - projW ℂ G)).trace =
      (1 / 5 : ℂ) * ∑ j ∈ range 5, c ^ j * (pm ℂ (σ ^ j) * (1 - projW ℂ G)).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    refine congrArg _ ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_pow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pm_pow]
  -- the orders and fixed vertices of the powers
  have hord' : ∀ j : ℕ, Nat.Coprime 5 j → orderOf (σ ^ j) = 5 := by
    intro j hj
    rw [Nat.Coprime.orderOf_pow (by rw [hord]; exact hj), hord]
  have hphi : ∀ j : ℕ, Nat.Coprime 5 j → phi (σ ^ j) = 3 := fun j hj =>
    phi_eq_three_of_orderOf_eq_five (σ ^ j) (hord' j hj) hG
  have h4 : σ ^ 4 = σ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hσ5]
  have h3 : σ ^ 3 = (σ ^ 2)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, hσ5]
  have ha4 : adjCount (σ ^ 4) = adjCount σ := by rw [h4, adjCount_inv]
  have ha3 : adjCount (σ ^ 3) = adjCount (σ ^ 2) := by rw [h3, adjCount_inv]
  have t0 : (pm ℂ (σ ^ 0) * (1 - projW ℂ G)).trace = 55 := by
    rw [trace_pm_proj, pow_zero, phi_one, adjCount_one]
    norm_num
  have t1 : (pm ℂ (σ ^ 1) * (1 - projW ℂ G)).trace = ((adjCount σ : ℂ) - 15) / 9 := by
    rw [trace_pm_proj, hphi 1 (by norm_num), pow_one]
    push_cast
    ring
  have t2 : (pm ℂ (σ ^ 2) * (1 - projW ℂ G)).trace = ((adjCount (σ ^ 2) : ℂ) - 15) / 9 := by
    rw [trace_pm_proj, hphi 2 (by norm_num)]
    push_cast
    ring
  have t3 : (pm ℂ (σ ^ 3) * (1 - projW ℂ G)).trace = ((adjCount (σ ^ 2) : ℂ) - 15) / 9 := by
    rw [trace_pm_proj, hphi 3 (by norm_num), ha3]
    push_cast
    ring
  have t4 : (pm ℂ (σ ^ 4) * (1 - projW ℂ G)).trace = ((adjCount σ : ℂ) - 15) / 9 := by
    rw [trace_pm_proj, hphi 4 (by norm_num), ha4]
    push_cast
    ring
  rw [htr] at hrank
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3, t4] at hrank hcsum
  -- the disjointness of the two sets
  have hdisj : adjCount σ + adjCount (σ ^ 2) ≤ 88 := by
    unfold adjCount
    rw [← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_univ _).trans (by simp)
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      have hx : σ x ≠ x := by
        intro e
        rw [e] at h1
        exact G.irrefl h1
      exact not_adj_and_adj_of_orderOf_eq_five hG σ hord hx ⟨h1, h2⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 / 5 : ℂ) *
      (c ^ 0 * 55 + c ^ 1 * (((adjCount σ : ℂ) - 15) / 9) + c ^ 2 * (((adjCount (σ ^ 2) : ℂ) - 15) / 9) +
        c ^ 3 * (((adjCount (σ ^ 2) : ℂ) - 15) / 9) + c ^ 4 * (((adjCount σ : ℂ) - 15) / 9)) = (r : ℂ) :=
    ⟨_, hrank⟩
  clear hrank
  generalize adjCount σ = a at hr hdisj ⊢
  generalize adjCount (σ ^ 2) = b at hr hdisj ⊢
  have hθ : (c + c ^ 4) ^ 2 + (c + c ^ 4) - 1 = 0 := by
    linear_combination (2 + c ^ 3) * hc5 + hcsum
  have hmain : ((a : ℂ) - (b : ℂ)) * (c + c ^ 4) = 45 * (r : ℂ) - 510 + (b : ℂ) := by
    linear_combination (45 : ℂ) * hr + (15 - (b : ℂ)) * hcsum
  by_cases hab : a = b
  · have h0 : (b : ℂ) + 45 * (r : ℂ) = 510 := by
      rw [hab, sub_self, zero_mul] at hmain
      linear_combination -hmain
    have h0' : b + 45 * r = 510 := by exact_mod_cast h0
    subst hab
    constructor <;> omega
  · exfalso
    have hne : ((a : ℂ) - (b : ℂ)) ≠ 0 := by
      intro h
      apply hab
      have h' : (a : ℂ) = (b : ℂ) := sub_eq_zero.mp h
      exact_mod_cast h'
    have hqθ : (((45 * (r : ℚ) - 510 + (b : ℚ)) / ((a : ℚ) - (b : ℚ)) : ℚ) : ℂ) = c + c ^ 4 := by
      push_cast
      rw [div_eq_iff hne]
      linear_combination -hmain
    have hq : (((45 * (r : ℚ) - 510 + (b : ℚ)) / ((a : ℚ) - (b : ℚ)) : ℚ) : ℂ) ^ 2 +
        (((45 * (r : ℚ) - 510 + (b : ℚ)) / ((a : ℚ) - (b : ℚ)) : ℚ) : ℂ) - 1 = 0 := by
      rw [hqθ]
      exact hθ
    have hq0 : ((45 * (r : ℚ) - 510 + (b : ℚ)) / ((a : ℚ) - (b : ℚ))) ^ 2 +
        ((45 * (r : ℚ) - 510 + (b : ℚ)) / ((a : ℚ) - (b : ℚ))) - 1 = 0 := by
      exact_mod_cast hq
    exact no_rat_root _ hq0

omit [DecidableRel G.Adj] in
/-- The trace of `P_τ` is the number of fixed vertices. -/
theorem trace_pm (K : Type*) [Field K] (τ : G ≃g G) : (pm K τ).trace = (phi τ : K) := by
  have h := trace_pm_mul K τ (1 : Matrix (Fin 88) (Fin 88) K)
  rw [mul_one] at h
  rw [h]
  have e : ∀ y : Fin 88, (1 : Matrix (Fin 88) (Fin 88) K) y (τ y) = if τ y = y then 1 else 0 := by
    intro y
    rw [Matrix.one_apply]
    by_cases hy : τ y = y
    · simp [hy]
    · have hy' : ¬y = τ y := fun e => hy e.symm
      simp [hy, hy']
  simp only [e]
  rw [Finset.sum_boole]
  rfl

/-- The trace of `P_τ W`: `(3φ − a + 33)/9`. -/
theorem trace_pm_projW (K : Type*) [Field K] [CharZero K] (τ : G ≃g G) :
    (pm K τ * projW K G).trace = (3 * (phi τ : K) - (adjCount τ : K) + 33) / 9 := by
  have h1 := trace_pm_proj K τ
  have h2 := trace_pm K τ
  have e : pm K τ * projW K G = pm K τ - pm K τ * (1 - projW K G) := by
    rw [mul_sub, mul_one]
    abel
  rw [e, Matrix.trace_sub, h1, h2]
  ring

/-- All four non-trivial powers of an automorphism of order 5 have 15 vertices adjacent to their
image. -/
theorem adjCount_pow (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) :
    adjCount (σ ^ 1) = 15 ∧ adjCount (σ ^ 2) = 15 ∧ adjCount (σ ^ 3) = 15 ∧ adjCount (σ ^ 4) = 15 := by
  obtain ⟨h1, h2⟩ := card_adj_apply_eq_fifteen hG σ hord
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  have h4 : σ ^ 4 = σ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hσ5]
  have h3 : σ ^ 3 = (σ ^ 2)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, hσ5]
  refine ⟨by rw [pow_one]; exact h1, h2, by rw [h3, adjCount_inv]; exact h2, by rw [h4, adjCount_inv]; exact h1⟩

/-- **The invariant vectors in the range of the census form have dimension 9**: the matrix
`(1/5)(1 + P + P² + P³ + P⁴) W` over `ℚ` has rank 9.  This is the rank of the census lattice of the
orbit sums. -/
theorem rank_invariant_range (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) :
    (((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G).rank = 9 := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  have hP5 : pm ℚ σ ^ 5 = 1 := by rw [pm_pow, hσ5, pm_one]
  have hQQ := geom_idempotent (pm ℚ σ) hP5
  have hWW := projW_mul_self ℚ hG
  have hPW : pm ℚ σ * projW ℚ G = projW ℚ G * pm ℚ σ := pm_commute ℚ σ _ (projW_map ℚ σ)
  have hpowW : ∀ j : ℕ, pm ℚ σ ^ j * projW ℚ G = projW ℚ G * pm ℚ σ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hPW, ← mul_assoc, ih, mul_assoc]
  have hQW : ((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G =
      projW ℚ G * ((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hpowW j
  have hidem : (((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G) *
      (((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G) =
      ((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G := by
    rw [mul_assoc, ← mul_assoc (projW ℚ G), ← hQW, mul_assoc _ (projW ℚ G), hWW, ← mul_assoc, hQQ]
  have hrank := GraphCert.matrix_trace_eq_rank_of_idempotent _ hidem
  have htr : (((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G).trace =
      (1 / 5 : ℚ) * ∑ j ∈ range 5, (pm ℚ (σ ^ j) * projW ℚ G).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    have e : ∀ j ∈ range 5, (pm ℚ σ ^ j * projW ℚ G).trace = (pm ℚ (σ ^ j) * projW ℚ G).trace :=
      fun j _ => by rw [pm_pow]
    rw [Finset.sum_congr rfl e]
  have hord' : ∀ j : ℕ, Nat.Coprime 5 j → orderOf (σ ^ j) = 5 := by
    intro j hj
    rw [Nat.Coprime.orderOf_pow (by rw [hord]; exact hj), hord]
  have hphi : ∀ j : ℕ, Nat.Coprime 5 j → phi (σ ^ j) = 3 := fun j hj =>
    phi_eq_three_of_orderOf_eq_five (σ ^ j) (hord' j hj) hG
  obtain ⟨a1, a2, a3, a4⟩ := adjCount_pow hG σ hord
  have t0 : (pm ℚ (σ ^ 0) * projW ℚ G).trace = 33 := by
    rw [trace_pm_projW, pow_zero, phi_one, adjCount_one]
    norm_num
  have t1 : (pm ℚ (σ ^ 1) * projW ℚ G).trace = 3 := by
    rw [trace_pm_projW, hphi 1 (by norm_num), a1]
    norm_num
  have t2 : (pm ℚ (σ ^ 2) * projW ℚ G).trace = 3 := by
    rw [trace_pm_projW, hphi 2 (by norm_num), a2]
    norm_num
  have t3 : (pm ℚ (σ ^ 3) * projW ℚ G).trace = 3 := by
    rw [trace_pm_projW, hphi 3 (by norm_num), a3]
    norm_num
  have t4 : (pm ℚ (σ ^ 4) * projW ℚ G).trace = 3 := by
    rw [trace_pm_projW, hphi 4 (by norm_num), a4]
    norm_num
  have hsum : ∑ j ∈ range 5, (pm ℚ (σ ^ j) * projW ℚ G).trace = 45 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3, t4]
    norm_num
  rw [htr, hsum] at hrank
  generalize (((1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j) * projW ℚ G).rank = r at hrank ⊢
  have h9 : (r : ℚ) = 9 := by
    rw [← hrank]
    norm_num
  exact_mod_cast h9

end FiveCycles

end SRG88O5O11
