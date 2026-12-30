import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Matrix.PosDef

/-!
# Poisson summation for a Gaussian on `ℤⁿ`

`gaussian_poisson`: for a real positive definite matrix `M`, a complex number `c` with positive real
part and a complex vector `ℓ`,

  `Σ_{x ∈ ℤⁿ} exp(−π c xᵀMx + 2π ℓ·x)`
  `  = c^(−n/2) (det M)^(−1/2) Σ_{y ∈ ℤⁿ} exp(−(π/c) (y + iℓ)ᵀ M⁻¹ (y + iℓ))`.

The proof is by induction on `n` from the one-dimensional formula of Mathlib
(`Complex.tsum_exp_neg_quadratic`): the first coordinate is summed by that formula, and the
remaining coordinates carry the Schur complement of the entry `(0, 0)`, which is again real and
positive definite, with a complex linear term.
-/

namespace IntegralLattices.GaussianPoisson

noncomputable section

open Complex Matrix
open scoped Real

variable {n : ℕ}

section Generic

variable {K : Type*} [Field K]

/-- The quadratic form `zᵀ N z` as an explicit double sum. -/
def quadK (N : Matrix (Fin n) (Fin n) K) (z : Fin n → K) : K := ∑ i, ∑ j, z i * N i j * z j

/-- The linear form `∑ i, v i * z i`. -/
def wK (v z : Fin n → K) : K := ∑ i, v i * z i

/-- Schur complement of the `(0, 0)` entry. -/
def schurK (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => N i.succ j.succ - N 0 i.succ * N 0 j.succ / N 0 0

theorem quadK_eq_dot (N : Matrix (Fin n) (Fin n) K) (z : Fin n → K) :
    quadK N z = z ⬝ᵥ (N *ᵥ z) := by
  simp [quadK, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem quadK_cons {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hN : ∀ i : Fin n, N i.succ 0 = N 0 i.succ) (z₀ : K) (z' : Fin n → K) :
    quadK N (Fin.cons z₀ z') = N 0 0 * z₀ ^ 2 + 2 * z₀ * wK (fun i => N 0 i.succ) z' +
      quadK (N.submatrix Fin.succ Fin.succ) z' := by
  simp only [quadK, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, submatrix_apply,
    Finset.sum_add_distrib]
  have h1 : ∑ i, z₀ * N 0 i.succ * z' i = z₀ * wK (fun i => N 0 i.succ) z' := by
    rw [wK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, z' i * N i.succ 0 * z₀ = z₀ * wK (fun i => N 0 i.succ) z' := by
    rw [wK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hN]; ring
  rw [h1, h2]
  ring

theorem quadK_schur {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hg : N 0 0 ≠ 0)
    (z' : Fin n → K) :
    quadK (schurK N) z' = quadK (N.submatrix Fin.succ Fin.succ) z' -
      (wK (fun i => N 0 i.succ) z') ^ 2 / N 0 0 := by
  simp only [quadK, schurK, of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, submatrix_apply,
    wK, sq, Finset.sum_mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem quadK_cons_schur {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hN : ∀ i : Fin n, N i.succ 0 = N 0 i.succ) (hg : N 0 0 ≠ 0) (z₀ : K) (z' : Fin n → K) :
    quadK N (Fin.cons z₀ z') =
      N 0 0 * (z₀ + wK (fun i => N 0 i.succ) z' / N 0 0) ^ 2 + quadK (schurK N) z' := by
  rw [quadK_cons hN, quadK_schur hg]
  field_simp
  ring

/-- The lower unitriangular factor `[[1, 0], [v / g, 1]]`. -/
def lowerL (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 fun _ => 0)
    fun i => Fin.cons (N 0 i.succ / N 0 0) fun j => if i = j then 1 else 0)

/-- The inverse `[[1, 0], [-v / g, 1]]` of `lowerL`. -/
def lowerLinv (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 fun _ => 0)
    fun i => Fin.cons (-(N 0 i.succ / N 0 0)) fun j => if i = j then 1 else 0)

/-- The block diagonal matrix `[[g, 0], [0, S]]`. -/
def blockD (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons (N 0 0) fun _ => 0) fun i => Fin.cons 0 fun j => schurK N i j)

/-- The block diagonal matrix `[[1 / g, 0], [0, S⁻¹]]`. -/
def blockE (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons (N 0 0)⁻¹ fun _ => 0)
    fun i => Fin.cons 0 fun j => (schurK N)⁻¹ i j)

theorem lowerL_mul_blockD {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hN : ∀ i : Fin n, N i.succ 0 = N 0 i.succ) (hg : N 0 0 ≠ 0) :
    lowerL N * blockD N * (lowerL N)ᵀ = N := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp [lowerL, blockD, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
  · simp [lowerL, blockD, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    field_simp
  · simp [lowerL, blockD, Matrix.mul_apply, Fin.sum_univ_succ, hN, Function.swap]
    field_simp
  · simp [lowerL, blockD, schurK, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    field_simp
    ring

theorem lowerL_mul_lowerLinv (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    lowerL N * lowerLinv N = 1 := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp [lowerL, lowerLinv, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [lowerL, lowerLinv, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]
  · simp [lowerL, lowerLinv, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero i]
  · simp [lowerL, lowerLinv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem blockD_mul_blockE {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hg : N 0 0 ≠ 0)
    (hS : IsUnit (schurK N).det) : blockD N * blockE N = 1 := by
  have h := Matrix.mul_nonsing_inv (schurK N) hS
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp [blockD, blockE, Matrix.mul_apply, Fin.sum_univ_succ, hg]
  · simp [blockD, blockE, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]
  · simp [blockD, blockE, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero i]
  · have h2 : (schurK N * (schurK N)⁻¹) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by rw [h]
    simp only [Matrix.mul_apply] at h2
    simp [blockD, blockE, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, h2]

theorem det_blockD (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (blockD N).det = N 0 0 * (schurK N).det := by
  have hsub : (blockD N).submatrix Fin.succ Fin.succ = schurK N := by
    ext i j
    simp [blockD]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub]
  simp [blockD]

theorem det_lowerL (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : (lowerL N).det = 1 := by
  have hsub : (lowerL N).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [lowerL, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub]
  simp [lowerL]

theorem det_eq_schur {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hN : ∀ i : Fin n, N i.succ 0 = N 0 i.succ) (hg : N 0 0 ≠ 0) :
    N.det = N 0 0 * (schurK N).det := by
  have h := lowerL_mul_blockD hN hg
  calc N.det = (lowerL N * blockD N * (lowerL N)ᵀ).det := by rw [h]
    _ = N 0 0 * (schurK N).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_lowerL, det_blockD]
      ring

theorem inv_eq_blockE {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hN : ∀ i : Fin n, N i.succ 0 = N 0 i.succ) (hg : N 0 0 ≠ 0) (hS : IsUnit (schurK N).det) :
    N⁻¹ = (lowerLinv N)ᵀ * blockE N * lowerLinv N := by
  have h1 := lowerL_mul_blockD hN hg
  have h2 : (lowerL N)⁻¹ = lowerLinv N := Matrix.inv_eq_right_inv (lowerL_mul_lowerLinv N)
  have h3 : (blockD N)⁻¹ = blockE N := Matrix.inv_eq_right_inv (blockD_mul_blockE hg hS)
  calc N⁻¹ = (lowerL N * blockD N * (lowerL N)ᵀ)⁻¹ := by rw [h1]
    _ = (lowerLinv N)ᵀ * blockE N * lowerLinv N := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, h2, h3,
        Matrix.mul_assoc]

theorem quadK_conj {m : ℕ} (A E : Matrix (Fin m) (Fin m) K) (z : Fin m → K) :
    quadK (Aᵀ * E * A) z = quadK E (A *ᵥ z) := by
  rw [quadK_eq_dot, quadK_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem lowerLinv_mulVec (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (z : Fin (n + 1) → K) :
    lowerLinv N *ᵥ z = Fin.cons (z 0) fun i => z i.succ - z 0 * (N 0 i.succ / N 0 0) := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simp [lowerLinv, mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [lowerLinv, mulVec, dotProduct, Fin.sum_univ_succ]
    ring

theorem quadK_blockE (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K) :
    quadK (blockE N) y = y 0 ^ 2 / N 0 0 + quadK (schurK N)⁻¹ (Fin.tail y) := by
  simp [quadK, blockE, Fin.sum_univ_succ, Fin.tail]
  ring

theorem quadK_inv_cons {N : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hN : ∀ i : Fin n, N i.succ 0 = N 0 i.succ) (hg : N 0 0 ≠ 0) (hS : IsUnit (schurK N).det)
    (z₀ : K) (z' : Fin n → K) :
    quadK N⁻¹ (Fin.cons z₀ z') = z₀ ^ 2 / N 0 0 +
      quadK (schurK N)⁻¹ (fun i => z' i - z₀ * (N 0 i.succ / N 0 0)) := by
  rw [inv_eq_blockE hN hg hS, quadK_conj, lowerLinv_mulVec, quadK_blockE]
  simp

end Generic

/-! ### Real and complex instances -/

/-- The complex quadratic form `∑ i, ∑ j, z i * M i j * z j` of a real matrix. -/
def quad (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, z i * (M i j : ℂ) * z j

/-- The complex linear form `∑ i, ℓ i * x i` on integer vectors. -/
def dotC (ℓ : Fin n → ℂ) (x : Fin n → ℤ) : ℂ := ∑ i, ℓ i * x i

/-- The real quadratic form `∑ i, ∑ j, x i * M i j * x j`. -/
def quadR (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, x i * M i j * x j

/-- Complexification of a real matrix. -/
def cplx (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := M.map ((↑) : ℝ → ℂ)

theorem quad_eq_quadK (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    quad M z = quadK (cplx M) z := rfl

theorem quadR_eq_quadK (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadR M x = quadK M x := rfl

theorem quad_ofReal (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad M (fun i => (x i : ℂ)) = (quadR M x : ℂ) := by
  simp [quad, quadR]

theorem quad_intCast (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) :
    quad M (fun i => (x i : ℂ)) = (quadR M (fun i => (x i : ℝ)) : ℂ) := by
  rw [← quad_ofReal]
  simp

theorem cplx_apply (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : cplx M i j = (M i j : ℂ) := rfl

theorem cplx_eq_mapMatrix (M : Matrix (Fin n) (Fin n) ℝ) :
    cplx M = Complex.ofRealHom.mapMatrix M := rfl

theorem det_cplx (M : Matrix (Fin n) (Fin n) ℝ) : (cplx M).det = (M.det : ℂ) := by
  rw [cplx_eq_mapMatrix, ← RingHom.map_det]
  rfl

theorem cplx_mul (A B : Matrix (Fin n) (Fin n) ℝ) : cplx (A * B) = cplx A * cplx B := by
  rw [cplx_eq_mapMatrix, cplx_eq_mapMatrix, cplx_eq_mapMatrix, map_mul]

theorem cplx_one : cplx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [cplx_eq_mapMatrix, map_one]

theorem cplx_inv {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    cplx M⁻¹ = (cplx M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← cplx_mul, Matrix.mul_nonsing_inv M hM, cplx_one]

theorem cplx_schurK (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    cplx (schurK M) = schurK (cplx M) := by
  ext i j
  simp [cplx, schurK]

theorem transpose_eq_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : Mᵀ = M := by
  have h := hM.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem symm_succ {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) (i : Fin n) :
    M i.succ 0 = M 0 i.succ := by
  have h := congrFun (congrFun (transpose_eq_of_posDef hM) 0) i.succ
  simpa [Matrix.transpose_apply] using h

theorem quadR_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {x : Fin n → ℝ}
    (hx : x ≠ 0) : 0 < quadR M x := by
  have h := hM.dotProduct_mulVec_pos hx
  rwa [star_trivial, ← quadK_eq_dot, ← quadR_eq_quadK] at h

theorem posDef_of_quadR {M : Matrix (Fin n) (Fin n) ℝ} (hsymm : Mᵀ = M)
    (h : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadR M x) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  · rw [star_trivial, ← quadK_eq_dot, ← quadR_eq_quadK]
    exact h x hx

theorem schurK_posDef {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) :
    (schurK M).PosDef := by
  have hg : M 0 0 ≠ 0 := hM.diag_pos.ne'
  refine posDef_of_quadR ?_ fun x hx => ?_
  · ext i j
    have h := congrFun (congrFun (transpose_eq_of_posDef hM) i.succ) j.succ
    simp only [Matrix.transpose_apply] at h
    simp [schurK, h]
    ring
  · have hne : (Fin.cons (-(wK (fun i => M 0 i.succ) x / M 0 0)) x : Fin (n + 1) → ℝ) ≠ 0 := by
      intro h0
      apply hx
      have h1 := congrArg Fin.tail h0
      rw [Fin.tail_cons] at h1
      exact h1
    have h := quadR_pos hM hne
    rw [quadR_eq_quadK, quadK_cons_schur (symm_succ hM) hg] at h
    simpa [quadR_eq_quadK] using h

theorem det_eq_schur_real {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) :
    M.det = M 0 0 * (schurK M).det :=
  det_eq_schur (symm_succ hM) hM.diag_pos.ne'

theorem quad_inv_cons {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) (z₀ : ℂ)
    (z' : Fin n → ℂ) :
    quad M⁻¹ (Fin.cons z₀ z') = z₀ ^ 2 / (M 0 0 : ℂ) +
      quad (schurK M)⁻¹ (fun i => z' i - z₀ * ((M 0 i.succ : ℂ) / (M 0 0 : ℂ))) := by
  have hg : M 0 0 ≠ 0 := hM.diag_pos.ne'
  have hS : IsUnit (schurK M).det := (schurK_posDef hM).det_pos.ne'.isUnit
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  rw [quad_eq_quadK, quad_eq_quadK, cplx_inv hMu, cplx_inv hS, cplx_schurK]
  have hSc : IsUnit (schurK (cplx M)).det := by
    rw [← cplx_schurK, det_cplx]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hS.ne_zero)
  have h := quadK_inv_cons (N := cplx M) (fun i => by simp [cplx_apply, symm_succ hM])
    (by simpa [cplx_apply] using hg) hSc z₀ z'
  simpa [cplx_apply] using h

/-! ### Summability -/

theorem quadR_smul (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    quadR M (t • x) = t ^ 2 * quadR M x := by
  simp only [quadR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem continuous_quadR (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadR M) := by
  unfold quadR
  fun_prop

/-- A positive definite real quadratic form dominates a multiple of the sum of squares. -/
theorem exists_pos_le_quadR {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin n → ℝ, lam * ∑ i, x i ^ 2 ≤ quadR M x := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [quadR]⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fin.pos hn.some
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
    ⟨fun _ => 1, by simp [pi_norm_const]⟩ (continuous_quadR M).continuousOn
  rw [mem_sphere_zero_iff_norm] at hx₀
  have hx₀ne : x₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx₀
    exact zero_ne_one hx₀
  have hlam : 0 < quadR M x₀ := quadR_pos hM hx₀ne
  refine ⟨quadR M x₀ / n, div_pos hlam hn0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [quadR]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
  have h1 : quadR M x₀ ≤ quadR M (‖x‖⁻¹ • x) := isMinOn_iff.mp hmin _ hy
  rw [quadR_smul, inv_pow] at h1
  have h2 : quadR M x₀ * ‖x‖ ^ 2 ≤ quadR M x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    have e : (‖x‖ ^ 2)⁻¹ * quadR M x * ‖x‖ ^ 2 = quadR M x := by
      field_simp [hnx.ne']
    rwa [e] at this
  have h3 : ∑ i, x i ^ 2 ≤ n * ‖x‖ ^ 2 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at hi
          calc x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
            _ ≤ ‖x‖ ^ 2 := by gcongr
      _ = n * ‖x‖ ^ 2 := by simp
  calc quadR M x₀ / n * ∑ i, x i ^ 2 ≤ quadR M x₀ / n * (n * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos hlam hn0).le
    _ = quadR M x₀ * ‖x‖ ^ 2 := by field_simp
    _ ≤ quadR M x := h2

/-- One-dimensional Gaussian with complex coefficients is summable over `ℤ`. -/
theorem summable_gauss1 {a b : ℂ} (ha : 0 < a.re) :
    Summable fun k : ℤ => cexp (-π * a * k ^ 2 + 2 * π * b * k) := by
  have h := (summable_jacobiTheta₂_term_iff (-I * b) (I * a)).mpr (by simpa using ha)
  refine h.congr fun k => ?_
  simp only [jacobiTheta₂_term]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

theorem summable_gauss1R {a b : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-π * a * k ^ 2 + 2 * π * b * k) := by
  have h := (summable_gauss1 (a := a) (b := b) (by simpa using ha)).norm
  refine h.congr fun k => ?_
  rw [Complex.norm_exp]
  congr 1
  have : (-π * (a : ℂ) * (k : ℂ) ^ 2 + 2 * π * (b : ℂ) * k) =
      ((-π * a * k ^ 2 + 2 * π * b * k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, Complex.ofReal_re]

/-- A product of nonnegative summable functions of the coordinates is summable on `ℤ^n`. -/
theorem summable_prod_pi (h : Fin n → ℤ → ℝ) (h0 : ∀ i k, 0 ≤ h i k)
    (hs : ∀ i, Summable (h i)) : Summable fun x : Fin n → ℤ => ∏ i, h i (x i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have hA : Summable fun k => ‖h 0 k‖ := by
      refine (hs 0).congr fun k => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 0 k)]
    have hB : Summable fun x : Fin n → ℤ => ‖∏ i, h i.succ (x i)‖ := by
      refine (ih (fun i => h i.succ) (fun i k => h0 _ _) fun i => hs _).congr fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => h0 _ _)]
    have h1 := summable_mul_of_summable_norm hA hB
    refine (Fin.consEquiv fun _ => ℤ).summable_iff.mp (h1.congr fun p => ?_)
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

theorem norm_term (M : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (ℓ : Fin n → ℂ) (x : Fin n → ℤ) :
    ‖cexp (-π * c * quad M (fun i => (x i : ℂ)) + 2 * π * dotC ℓ x)‖ =
      Real.exp (-π * c.re * quadR M (fun i => (x i : ℝ)) + 2 * π * ∑ i, (ℓ i).re * x i) := by
  rw [Complex.norm_exp, quad_intCast]
  congr 1
  simp [dotC, Complex.re_sum, Complex.mul_re]

/-- Summability of the Gaussian with positive definite real part on `ℤ^n`. -/
theorem summable_gaussian {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ}
    (hc : 0 < c.re) (ℓ : Fin n → ℂ) :
    Summable fun x : Fin n → ℤ =>
      cexp (-π * c * quad M (fun i => (x i : ℂ)) + 2 * π * dotC ℓ x) := by
  obtain ⟨lam, hlam, hQ⟩ := exists_pos_le_quadR hM
  have hs : Summable fun x : Fin n → ℤ =>
      ∏ i, Real.exp (-π * (c.re * lam) * (x i : ℝ) ^ 2 + 2 * π * ((ℓ i).re * x i)) :=
    summable_prod_pi
      (fun i k => Real.exp (-π * (c.re * lam) * (k : ℝ) ^ 2 + 2 * π * ((ℓ i).re * k)))
      (fun i k => (Real.exp_pos _).le) fun i =>
        (summable_gauss1R (b := (ℓ i).re) (mul_pos hc hlam)).congr fun k => by ring_nf
  refine Summable.of_norm_bounded hs fun x => ?_
  rw [norm_term, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h := hQ fun i => (x i : ℝ)
  have hsum : ∑ i, (-π * (c.re * lam) * (x i : ℝ) ^ 2 + 2 * π * ((ℓ i).re * x i)) =
      -π * (c.re * lam) * ∑ i, (x i : ℝ) ^ 2 + 2 * π * ∑ i, (ℓ i).re * x i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hsum]
  nlinarith [mul_nonneg (mul_pos Real.pi_pos hc).le (sub_nonneg.mpr h)]

theorem quad_add_I (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℤ) (ℓ : Fin n → ℂ) :
    quad M (fun i => (y i : ℂ) + I * ℓ i) =
      quad M (fun i => (y i : ℂ)) +
        dotC (cplx M *ᵥ (I • ℓ) + (cplx M)ᵀ *ᵥ (I • ℓ)) y + quad M (fun i => I * ℓ i) := by
  have hv : (fun i => (y i : ℂ) + I * ℓ i) = (fun i => (y i : ℂ)) + I • ℓ := by
    funext i
    simp
  have hu : (fun i => I * ℓ i) = I • ℓ := by
    funext i
    simp
  have hdot : dotC (cplx M *ᵥ (I • ℓ) + (cplx M)ᵀ *ᵥ (I • ℓ)) y =
      (cplx M *ᵥ (I • ℓ) + (cplx M)ᵀ *ᵥ (I • ℓ)) ⬝ᵥ (fun i => (y i : ℂ)) := rfl
  rw [hv, hu, hdot, quad_eq_quadK, quad_eq_quadK, quad_eq_quadK, quadK_eq_dot, quadK_eq_dot,
    quadK_eq_dot, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    add_dotProduct, dotProduct_comm (cplx M *ᵥ (I • ℓ)), dotProduct_comm ((cplx M)ᵀ *ᵥ (I • ℓ)),
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec (I • ℓ) (cplx M),
    dotProduct_comm ((I • ℓ) ᵥ* cplx M)]
  ring

/-- Summability of the dual Gaussian. -/
theorem summable_gaussian_dual {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ}
    (hc : 0 < c.re) (ℓ : Fin n → ℂ) :
    Summable fun y : Fin n → ℤ => cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ) + I * ℓ i)) := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have h1c : 0 < (1 / c).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos hc (Complex.normSq_pos.mpr hc0)
  have h := (summable_gaussian hM.inv h1c
    ((-(1 / (2 * c))) • (cplx M⁻¹ *ᵥ (I • ℓ) + (cplx M⁻¹)ᵀ *ᵥ (I • ℓ)))).mul_right
    (cexp (-π / c * quad M⁻¹ (fun i => I * ℓ i)))
  refine h.congr fun y => ?_
  rw [← Complex.exp_add, quad_add_I]
  congr 1
  have hd : dotC ((-(1 / (2 * c))) • (cplx M⁻¹ *ᵥ (I • ℓ) + (cplx M⁻¹)ᵀ *ᵥ (I • ℓ))) y =
      -(1 / (2 * c)) * dotC (cplx M⁻¹ *ᵥ (I • ℓ) + (cplx M⁻¹)ᵀ *ᵥ (I • ℓ)) y := by
    simp [dotC, Finset.mul_sum, mul_assoc]
  rw [hd]
  field_simp
  ring

/-! ### The induction step -/

theorem cons_cast (x₀ : ℤ) (x' : Fin n → ℤ) :
    (fun i => ((Fin.cons x₀ x' : Fin (n + 1) → ℤ) i : ℂ)) =
      Fin.cons (x₀ : ℂ) fun i => (x' i : ℂ) := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> simp

theorem dotC_cons (ℓ : Fin (n + 1) → ℂ) (x₀ : ℤ) (x' : Fin n → ℤ) :
    dotC ℓ (Fin.cons x₀ x') = ℓ 0 * x₀ + dotC (fun i => ℓ i.succ) x' := by
  simp [dotC, Fin.sum_univ_succ]

/-- The shifted complex linear term carried into the induction hypothesis. -/
def lshift (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ℓ : Fin (n + 1) → ℂ) (y₀ : ℤ)
    (i : Fin n) : ℂ :=
  ℓ i.succ + I * ((y₀ : ℂ) + I * ℓ 0) * ((M 0 i.succ / M 0 0 : ℝ) : ℂ)

/-- The linear form `∑ i, M 0 i.succ * x' i` on the tail. -/
def wtail (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x' : Fin n → ℤ) : ℂ :=
  wK (fun i => (M 0 i.succ : ℂ)) fun i => (x' i : ℂ)

theorem dotC_lshift (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ℓ : Fin (n + 1) → ℂ) (y₀ : ℤ)
    (x' : Fin n → ℤ) :
    dotC (lshift M ℓ y₀) x' = dotC (fun i => ℓ i.succ) x' +
      I * ((y₀ : ℂ) + I * ℓ 0) * wtail M x' / (M 0 0 : ℂ) := by
  simp only [dotC, lshift, wtail, wK, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem lshift_re (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ℓ : Fin (n + 1) → ℂ) (y₀ : ℤ)
    (i : Fin n) : (lshift M ℓ y₀ i).re = (lshift M ℓ 0 i).re := by
  simp [lshift]

theorem exp_split {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) (c : ℂ)
    (ℓ : Fin (n + 1) → ℂ) (x₀ : ℤ) (x' : Fin n → ℤ) :
    -π * c * quad M (fun i => ((Fin.cons x₀ x' : Fin (n + 1) → ℤ) i : ℂ)) +
        2 * π * dotC ℓ (Fin.cons x₀ x') =
      (-π * (c * (M 0 0 : ℂ)) * (x₀ : ℂ) ^ 2 + 2 * π * (ℓ 0 - c * wtail M x') * x₀) +
        (-π * c * (quad (schurK M) (fun i => (x' i : ℂ)) + (wtail M x') ^ 2 / (M 0 0 : ℂ)) +
          2 * π * dotC (fun i => ℓ i.succ) x') := by
  have hg : (M 0 0 : ℂ) ≠ 0 := by exact_mod_cast hM.diag_pos.ne'
  have hsym : ∀ i : Fin n, cplx M i.succ 0 = cplx M 0 i.succ := fun i => by
    simp [cplx_apply, symm_succ hM]
  rw [cons_cast, dotC_cons, quad_eq_quadK, quad_eq_quadK, cplx_schurK, quadK_cons hsym,
    quadK_schur (by simpa [cplx_apply] using hg)]
  simp only [cplx_apply, wtail]
  field_simp
  ring

/-- The `x'`-dependent factor after splitting off the first coordinate. -/
def restTerm (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℂ) (ℓ : Fin (n + 1) → ℂ)
    (x' : Fin n → ℤ) : ℂ :=
  cexp (-π * c * (quad (schurK M) (fun i => (x' i : ℂ)) + (wtail M x') ^ 2 / (M 0 0 : ℂ)) +
    2 * π * dotC (fun i => ℓ i.succ) x')

/-- The summand after the one-dimensional Poisson step. -/
def gterm (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℂ) (ℓ : Fin (n + 1) → ℂ)
    (x' : Fin n → ℤ) (y₀ : ℤ) : ℂ :=
  cexp (-π / (c * (M 0 0 : ℂ)) * ((y₀ : ℂ) + I * ℓ 0) ^ 2) *
    cexp (-π * c * quad (schurK M) (fun i => (x' i : ℂ)) + 2 * π * dotC (lshift M ℓ y₀) x')

theorem term_split {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) (c : ℂ)
    (ℓ : Fin (n + 1) → ℂ) (x₀ : ℤ) (x' : Fin n → ℤ) :
    cexp (-π * c * quad M (fun i => ((Fin.cons x₀ x' : Fin (n + 1) → ℤ) i : ℂ)) +
        2 * π * dotC ℓ (Fin.cons x₀ x')) =
      cexp (-π * (c * (M 0 0 : ℂ)) * (x₀ : ℂ) ^ 2 + 2 * π * (ℓ 0 - c * wtail M x') * x₀) *
        restTerm M c ℓ x' := by
  rw [restTerm, ← Complex.exp_add, exp_split hM c ℓ x₀ x']

theorem term_shift {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) {c : ℂ}
    (hc : c ≠ 0) (ℓ : Fin (n + 1) → ℂ) (y₀ : ℤ) (x' : Fin n → ℤ) :
    cexp (-π / (c * (M 0 0 : ℂ)) * ((y₀ : ℂ) + I * (ℓ 0 - c * wtail M x')) ^ 2) *
        restTerm M c ℓ x' = gterm M c ℓ x' y₀ := by
  have hg : (M 0 0 : ℂ) ≠ 0 := by exact_mod_cast hM.diag_pos.ne'
  rw [restTerm, gterm, ← Complex.exp_add, ← Complex.exp_add, dotC_lshift]
  congr 1
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem quad_inv_lshift {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef)
    (ℓ : Fin (n + 1) → ℂ) (y₀ : ℤ) (y' : Fin n → ℤ) :
    quad M⁻¹ (fun i => ((Fin.cons y₀ y' : Fin (n + 1) → ℤ) i : ℂ) + I * ℓ i) =
      ((y₀ : ℂ) + I * ℓ 0) ^ 2 / (M 0 0 : ℂ) +
        quad (schurK M)⁻¹ (fun i => (y' i : ℂ) + I * lshift M ℓ y₀ i) := by
  have h : (fun i => ((Fin.cons y₀ y' : Fin (n + 1) → ℤ) i : ℂ) + I * ℓ i) =
      Fin.cons ((y₀ : ℂ) + I * ℓ 0) fun i => (y' i : ℂ) + I * ℓ i.succ := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> simp
  rw [h, quad_inv_cons hM]
  congr 2
  funext i
  simp only [lshift]
  push_cast
  linear_combination (-((y₀ : ℂ) + I * ℓ 0) * ((M 0 i.succ : ℂ) / (M 0 0 : ℂ))) * I_mul_I

theorem ofReal_sqrt_eq_cpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

theorem mul_ofReal_cpow_half {c : ℂ} (hc : c ≠ 0) {g : ℝ} (hg : 0 < g) :
    (c * (g : ℂ)) ^ (1 / 2 : ℂ) = c ^ (1 / 2 : ℂ) * (g : ℂ) ^ (1 / 2 : ℂ) := by
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [mul_comm, Complex.cpow_def_of_ne_zero (mul_ne_zero hg' hc), Complex.cpow_def_of_ne_zero hc,
    Complex.cpow_def_of_ne_zero hg', Complex.log_ofReal_mul hg hc, Complex.ofReal_log hg.le,
    add_mul, Complex.exp_add, mul_comm]

theorem tsum_cons_eq {F : (Fin (n + 1) → ℤ) → ℂ} (hF : Summable F) :
    ∑' x, F x = ∑' x₀ : ℤ, ∑' x' : Fin n → ℤ, F (Fin.cons x₀ x') := by
  have h1 : Summable (F ∘ Fin.consEquiv fun _ => ℤ) :=
    (Fin.consEquiv fun _ => ℤ).summable_iff.mpr hF
  rw [← Equiv.tsum_eq (Fin.consEquiv fun _ => ℤ) F]
  exact h1.tsum_prod

theorem tsum_cons_eq_swap {F : (Fin (n + 1) → ℤ) → ℂ} (hF : Summable F) :
    ∑' x, F x = ∑' x' : Fin n → ℤ, ∑' x₀ : ℤ, F (Fin.cons x₀ x') := by
  rw [tsum_cons_eq hF]
  have h1 : Summable (F ∘ Fin.consEquiv fun _ => ℤ) :=
    (Fin.consEquiv fun _ => ℤ).summable_iff.mpr hF
  exact (Summable.tsum_comm (f := fun x₀ x' => F (Fin.cons x₀ x')) h1).symm

theorem summable_aterm {c : ℂ} (hc : 0 < c.re) {g : ℝ} (hg : 0 < g) (ℓ₀ : ℂ) :
    Summable fun y₀ : ℤ => cexp (-π / (c * (g : ℂ)) * ((y₀ : ℂ) + I * ℓ₀) ^ 2) := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hre : (c * (g : ℂ)).re = c.re * g := by simp [Complex.mul_re]
  have ha : 0 < (1 / (c * (g : ℂ))).re := by
    rw [one_div, Complex.inv_re, hre]
    exact div_pos (mul_pos hc hg) (Complex.normSq_pos.mpr (mul_ne_zero hc0 hg'))
  have h := (summable_gauss1 (b := -I * ℓ₀ / (c * g)) ha).mul_right
    (cexp (π * ℓ₀ ^ 2 / (c * g)))
  refine h.congr fun y₀ => ?_
  rw [← Complex.exp_add]
  congr 1
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem summable_gterm {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) {c : ℂ}
    (hc : 0 < c.re) (ℓ : Fin (n + 1) → ℂ) : Summable (Function.uncurry (gterm M c ℓ)) := by
  have hA := summable_aterm hc (g := M 0 0) hM.diag_pos (ℓ 0)
  have hB := summable_gaussian (schurK_posDef hM) hc (lshift M ℓ 0)
  have hAB := summable_mul_of_summable_norm hB.norm hA.norm
  refine hAB.norm.of_norm_bounded fun p => ?_
  rcases p with ⟨x', y₀⟩
  apply le_of_eq
  have hsum : ∑ i, (lshift M ℓ y₀ i).re * (x' i : ℝ) = ∑ i, (lshift M ℓ 0 i).re * x' i :=
    Finset.sum_congr rfl fun i _ => by rw [lshift_re]
  rw [Function.uncurry_apply_pair, gterm, norm_mul, norm_mul, norm_term, norm_term, hsum,
    mul_comm]

theorem inner_sum {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) {c : ℂ}
    (hc : 0 < c.re) (ℓ : Fin (n + 1) → ℂ) (x' : Fin n → ℤ) :
    ∑' x₀ : ℤ, cexp (-π * c * quad M (fun i => ((Fin.cons x₀ x' : Fin (n + 1) → ℤ) i : ℂ)) +
        2 * π * dotC ℓ (Fin.cons x₀ x')) =
      1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) * ∑' y₀ : ℤ, gterm M c ℓ x' y₀ := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hcg : 0 < (c * (M 0 0 : ℂ)).re := by
    have : (c * (M 0 0 : ℂ)).re = c.re * M 0 0 := by simp [Complex.mul_re]
    rw [this]
    exact mul_pos hc hM.diag_pos
  calc ∑' x₀ : ℤ, cexp (-π * c * quad M (fun i => ((Fin.cons x₀ x' : Fin (n + 1) → ℤ) i : ℂ)) +
        2 * π * dotC ℓ (Fin.cons x₀ x'))
      = ∑' x₀ : ℤ, cexp (-π * (c * (M 0 0 : ℂ)) * (x₀ : ℂ) ^ 2 +
          2 * π * (ℓ 0 - c * wtail M x') * x₀) * restTerm M c ℓ x' :=
        tsum_congr fun x₀ => term_split hM c ℓ x₀ x'
    _ = (∑' x₀ : ℤ, cexp (-π * (c * (M 0 0 : ℂ)) * (x₀ : ℂ) ^ 2 +
          2 * π * (ℓ 0 - c * wtail M x') * x₀)) * restTerm M c ℓ x' := tsum_mul_right
    _ = (1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) * ∑' y₀ : ℤ,
          cexp (-π / (c * (M 0 0 : ℂ)) * ((y₀ : ℂ) + I * (ℓ 0 - c * wtail M x')) ^ 2)) *
          restTerm M c ℓ x' := by
        rw [Complex.tsum_exp_neg_quadratic hcg]
    _ = 1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) * ∑' y₀ : ℤ,
          cexp (-π / (c * (M 0 0 : ℂ)) * ((y₀ : ℂ) + I * (ℓ 0 - c * wtail M x')) ^ 2) *
            restTerm M c ℓ x' := by
        rw [mul_assoc, tsum_mul_right]
    _ = 1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) * ∑' y₀ : ℤ, gterm M c ℓ x' y₀ := by
        refine congrArg _ ?_
        exact tsum_congr fun y₀ => term_shift hM hc0 ℓ y₀ x'

/-- **Gaussian Poisson summation on `ℤ^n`** for a real positive definite `M`, a complex
scalar `c` with positive real part, and a complex linear term `ℓ`. -/
theorem gaussian_poisson {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {c : ℂ}
    (hc : 0 < c.re) (ℓ : Fin n → ℂ) :
    ∑' x : Fin n → ℤ, cexp (-π * c * quad M (fun i => (x i : ℂ)) + 2 * π * dotC ℓ x) =
      (1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt M.det : ℂ) *
        ∑' y : Fin n → ℤ, cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ) + I * ℓ i)) := by
  induction n with
  | zero => simp [quad, dotC, tsum_fintype, Matrix.det_isEmpty]
  | succ n ih =>
    have hg : 0 < M 0 0 := hM.diag_pos
    have hc0 : c ≠ 0 := fun h => by simp [h] at hc
    have hS : (schurK M).PosDef := schurK_posDef hM
    have hdet : Real.sqrt M.det = Real.sqrt (M 0 0) * Real.sqrt (schurK M).det := by
      rw [det_eq_schur_real hM, Real.sqrt_mul hg.le]
    have hG := summable_gterm hM hc ℓ
    calc ∑' x : Fin (n + 1) → ℤ, cexp (-π * c * quad M (fun i => (x i : ℂ)) + 2 * π * dotC ℓ x)
        = ∑' x' : Fin n → ℤ, ∑' x₀ : ℤ,
            cexp (-π * c * quad M (fun i => ((Fin.cons x₀ x' : Fin (n + 1) → ℤ) i : ℂ)) +
              2 * π * dotC ℓ (Fin.cons x₀ x')) :=
          tsum_cons_eq_swap (summable_gaussian hM hc ℓ)
      _ = ∑' x' : Fin n → ℤ, 1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) *
            ∑' y₀ : ℤ, gterm M c ℓ x' y₀ :=
          tsum_congr fun x' => inner_sum hM hc ℓ x'
      _ = 1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) *
            ∑' y₀ : ℤ, ∑' x' : Fin n → ℤ, gterm M c ℓ x' y₀ := by
          rw [tsum_mul_left]
          congr 1
          exact (Summable.tsum_comm hG).symm
      _ = 1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) * ∑' y₀ : ℤ,
            cexp (-π / (c * (M 0 0 : ℂ)) * ((y₀ : ℂ) + I * ℓ 0) ^ 2) *
              ((1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt (schurK M).det : ℂ) *
                ∑' y' : Fin n → ℤ, cexp (-π / c *
                  quad (schurK M)⁻¹ (fun i => (y' i : ℂ) + I * lshift M ℓ y₀ i))) := by
          congr 1
          refine tsum_congr fun y₀ => ?_
          simp only [gterm]
          rw [tsum_mul_left, ih hS (lshift M ℓ y₀)]
      _ = (1 / (c * (M 0 0 : ℂ)) ^ (1 / 2 : ℂ) *
            ((1 / c ^ (1 / 2 : ℂ)) ^ n / (Real.sqrt (schurK M).det : ℂ))) *
            ∑' y₀ : ℤ, ∑' y' : Fin n → ℤ,
              cexp (-π / (c * (M 0 0 : ℂ)) * ((y₀ : ℂ) + I * ℓ 0) ^ 2) *
                cexp (-π / c * quad (schurK M)⁻¹ (fun i => (y' i : ℂ) + I * lshift M ℓ y₀ i)) := by
          conv_rhs => rw [mul_assoc, ← tsum_mul_left]
          congr 1
          refine tsum_congr fun y₀ => ?_
          rw [tsum_mul_left]
          ring
      _ = (1 / c ^ (1 / 2 : ℂ)) ^ (n + 1) / (Real.sqrt M.det : ℂ) *
            ∑' y₀ : ℤ, ∑' y' : Fin n → ℤ, cexp (-π / c *
              quad M⁻¹ (fun i => ((Fin.cons y₀ y' : Fin (n + 1) → ℤ) i : ℂ) + I * ℓ i)) := by
          congr 1
          · rw [hdet, mul_ofReal_cpow_half hc0 hg, ← ofReal_sqrt_eq_cpow hg.le, pow_succ]
            push_cast
            ring
          · refine tsum_congr fun y₀ => tsum_congr fun y' => ?_
            rw [← Complex.exp_add, quad_inv_lshift hM ℓ y₀ y']
            congr 1
            ring
      _ = (1 / c ^ (1 / 2 : ℂ)) ^ (n + 1) / (Real.sqrt M.det : ℂ) *
            ∑' y : Fin (n + 1) → ℤ, cexp (-π / c * quad M⁻¹ (fun i => (y i : ℂ) + I * ℓ i)) := by
          rw [← tsum_cons_eq (summable_gaussian_dual hM hc ℓ)]

end

end IntegralLattices.GaussianPoisson
