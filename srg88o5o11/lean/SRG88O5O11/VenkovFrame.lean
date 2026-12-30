import SRG88O5O11.VenkovDesign
import SRG88O5O11.GramRealization

/-!
# Venkov in coordinates: the shells are 2-designs

`design_coord`: for an even unimodular integer Gram matrix `M` of size 24 and a shell `S = {x : xᵀMx = 2m}`,
`Σ_{x ∈ S} (uᵀMx)(vᵀMx) = (2m |S| / 24) · uᵀMv` for all real `u`, `v`.

Proof: write `M = A Aᵀ` (`GramRealization`), `y = Aᵀx`.  For `i ≠ j` the vector `w = A(e_i + i e_j)` is isotropic
for `M⁻¹` and `w·x = y_i + i y_j`; Venkov (`VenkovDesign.venkov_two`) gives `Σ (y_i + i y_j)² = 0`, so
`Σ y_i² = Σ y_j²` and `Σ y_i y_j = 0`: `Σ_x y yᵀ = c·1` with `24 c = Σ |y|² = 2m |S|`.
-/

namespace SRG88O5O11.VenkovFrame

open Matrix IntegralLattices.LatticeThetaAnalytic IntegralLattices.GaussianPoisson
  SRG88O5O11.HarmonicTheta SRG88O5O11.WeightedTheta SRG88O5O11.VenkovDesign

variable {n : ℕ}

/-- Real and imaginary parts of a vanishing sum of squares `(a + i b)²`. -/
theorem sum_sq_complex_eq_zero {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (h : ∑ x ∈ S, ((a x : ℂ) + Complex.I * (b x : ℂ)) ^ 2 = 0) :
    ∑ x ∈ S, a x ^ 2 = ∑ x ∈ S, b x ^ 2 ∧ ∑ x ∈ S, a x * b x = 0 := by
  have hexp : ∀ x, ((a x : ℂ) + Complex.I * (b x : ℂ)) ^ 2 =
      ((a x ^ 2 - b x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * (a x * b x) : ℝ) : ℂ) := by
    intro x
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, add_zero, mul_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add, Complex.zero_im, mul_zero] at him
  rw [Finset.sum_sub_distrib] at hre
  constructor <;> linarith

/-- `quad (Bᵀ B) z = Σ_k (B z)_k²`. -/
theorem quad_transpose_mul (Bm : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    quad (Bmᵀ * Bm) z = ∑ k, (∑ a, (Bm k a : ℂ) * z a) ^ 2 := by
  have h1 : quad (Bmᵀ * Bm) z = ∑ a, ∑ b, ∑ k, z a * ((Bm k a : ℂ) * (Bm k b : ℂ)) * z b := by
    simp only [quad, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [h1]
  calc ∑ a, ∑ b, ∑ k, z a * ((Bm k a : ℂ) * (Bm k b : ℂ)) * z b
      = ∑ a, ∑ k, ∑ b, z a * ((Bm k a : ℂ) * (Bm k b : ℂ)) * z b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, z a * ((Bm k a : ℂ) * (Bm k b : ℂ)) * z b := Finset.sum_comm
    _ = ∑ k, (∑ a, (Bm k a : ℂ) * z a) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring

section Coord

variable (M : Matrix (Fin n) (Fin n) ℤ)

/-- Venkov as a finite sum over the shell. -/
theorem shell_sum_sq_eq_zero (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (hn : n = 2 * 12) (m : ℕ) (S : Finset (Fin n → ℤ))
    (hS : ∀ x, x ∈ S ↔ halfNorm M x = m) (w : Fin n → ℂ)
    (hw : quad (M.map (Int.cast : ℤ → ℝ))⁻¹ w = 0) :
    ∑ x ∈ S, (dotC w x) ^ 2 = 0 := by
  have h := venkov_two M hM heven hdet hn w hw m
  unfold coefW harmW at h
  rw [← h, ← Finset.tsum_subtype S (fun x => (dotC w x) ^ 2)]
  exact Equiv.tsum_eq (Equiv.subtypeEquivRight hS) (fun c => (dotC w c.1) ^ 2)

/-- **The shells are 2-designs** (coordinates). -/
theorem design_coord (hM : (M.map (Int.cast : ℤ → ℚ)).PosDef) (heven : ∀ i, Even (M i i))
    (hdet : M.det = 1) (hn : n = 2 * 12) (m : ℕ) (S : Finset (Fin n → ℤ))
    (hS : ∀ x, x ∈ S ↔ halfNorm M x = m) (u v : Fin n → ℝ) :
    ∑ x ∈ S, (u ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ))) *
        (v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ))) =
      (2 * m * S.card / n : ℝ) * (u ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v)) := by
  set MR := M.map (Int.cast : ℤ → ℝ) with hMR
  obtain ⟨A, hA⟩ := SRG88O5O11.GramRealization.exists_mul_transpose_eq (posDef_real M hM)
  rw [← hMR] at hA
  have hdetR : MR.det ≠ 0 := (posDef_real M hM).det_pos.ne'
  have hAdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hdetR
    rw [← hA, Matrix.det_mul, h0, zero_mul]
  set Bm := A⁻¹ with hBm
  have hBA : Bm * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hMinv : MR⁻¹ = Bmᵀ * Bm := by
    rw [← hA, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  set y : (Fin n → ℤ) → Fin n → ℝ := fun x => Aᵀ *ᵥ fun i => (x i : ℝ) with hy
  -- the pair identities
  have hpair : ∀ i j, i ≠ j → ∑ x ∈ S, y x i ^ 2 = ∑ x ∈ S, y x j ^ 2 ∧
      ∑ x ∈ S, y x i * y x j = 0 := by
    intro i j hij
    set w : Fin n → ℂ := fun k => (A k i : ℂ) + Complex.I * (A k j : ℂ) with hw
    have hBw : ∀ k, ∑ a, (Bm k a : ℂ) * w a =
        ((if k = i then 1 else 0 : ℝ) : ℂ) + Complex.I * ((if k = j then 1 else 0 : ℝ) : ℂ) := by
      intro k
      have h1 : ∀ c, ∑ a, (Bm k a : ℂ) * (A a c : ℂ) = (((Bm * A) k c : ℝ) : ℂ) := by
        intro c
        rw [Matrix.mul_apply]
        push_cast
        rfl
      simp only [hw, mul_add, Finset.sum_add_distrib, mul_left_comm _ Complex.I, ← Finset.mul_sum, h1,
        hBA, Matrix.one_apply]
    have hiso : quad MR⁻¹ w = 0 := by
      rw [hMinv, quad_transpose_mul]
      simp only [hBw]
      have hk : ∀ k, (((if k = i then 1 else 0 : ℝ) : ℂ) +
          Complex.I * ((if k = j then 1 else 0 : ℝ) : ℂ)) ^ 2 =
          ((if k = i then 1 else 0 : ℝ) : ℂ) - ((if k = j then 1 else 0 : ℝ) : ℂ) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · rw [ite_eq_left hki, ite_eq_right hkj]; push_cast; ring
        · rw [ite_eq_right hki, ite_eq_left hkj]; push_cast; ring_nf; rw [Complex.I_sq]
        · rw [ite_eq_right hki, ite_eq_right hkj]; push_cast; ring
      simp only [hk, Finset.sum_sub_distrib, ← Complex.ofReal_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_self]
    have hdot : ∀ x, dotC w x = (y x i : ℂ) + Complex.I * (y x j : ℂ) := by
      intro x
      simp only [dotC, hw, hy, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hz := shell_sum_sq_eq_zero M hM heven hdet hn m S hS w hiso
    simp only [hdot] at hz
    exact sum_sq_complex_eq_zero S (fun x => y x i) (fun x => y x j) hz
  have hn0 : 0 < n := by omega
  set c := ∑ x ∈ S, y x ⟨0, hn0⟩ ^ 2 with hc
  have hS2 : ∀ i j, ∑ x ∈ S, y x i * y x j = if i = j then c else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      by_cases hi : i = ⟨0, hn0⟩
      · subst hi; simp only [hc, sq]
      · rw [hc, ← (hpair i _ hi).1]; simp only [sq]
    · rw [ite_eq_right hij]; exact (hpair i j hij).2
  have hsq : ∀ i, ∑ x ∈ S, y x i ^ 2 = c := by
    intro i
    have := hS2 i i
    rw [ite_eq_left rfl] at this
    simpa only [sq] using this
  have hnorm : ∀ x ∈ S, ∑ i, y x i ^ 2 = 2 * m := by
    intro x hx
    have h1 : ∑ i, y x i ^ 2 = (fun i => (x i : ℝ)) ⬝ᵥ (MR *ᵥ fun i => (x i : ℝ)) := by
      rw [← hA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [hy, dotProduct, sq]
    have h2 := two_mul_halfNorm M hM heven x
    rw [(hS x).1 hx] at h2
    rw [h1, dotProduct_mulVec_eq, hMR]
    simp only [Matrix.map_apply]
    rw [← normZ_cast M ℝ x, ← h2]
    push_cast
    ring
  have htrace : (n : ℝ) * c = 2 * m * S.card := by
    have h1 : ∑ x ∈ S, ∑ i, y x i ^ 2 = ∑ x ∈ S, (2 * m : ℝ) := Finset.sum_congr rfl hnorm
    rw [Finset.sum_comm] at h1
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hlin : ∀ z : Fin n → ℝ, ∀ x : Fin n → ℤ,
      z ⬝ᵥ (MR *ᵥ fun i => (x i : ℝ)) = ∑ i, (Aᵀ *ᵥ z) i * y x i := by
    intro z x
    rw [← hA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  have huv : u ⬝ᵥ (MR *ᵥ v) = ∑ i, (Aᵀ *ᵥ u) i * (Aᵀ *ᵥ v) i := by
    rw [← hA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  simp only [hlin u, hlin v, huv]
  set p := Aᵀ *ᵥ u
  set q := Aᵀ *ᵥ v
  have hcval : c = 2 * m * S.card / n := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp
    linarith
  calc ∑ x ∈ S, (∑ i, p i * y x i) * (∑ j, q j * y x j)
      = ∑ x ∈ S, ∑ i, ∑ j, p i * q j * (y x i * y x j) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ x ∈ S, ∑ j, p i * q j * (y x i * y x j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x ∈ S, p i * q j * (y x i * y x j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, p i * q j * ∑ x ∈ S, y x i * y x j := by simp only [Finset.mul_sum]
    _ = ∑ i, c * (p i * q i) := by
        simp only [hS2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = (2 * m * S.card / n : ℝ) * ∑ i, p i * q i := by
        rw [← Finset.mul_sum, hcval]

end Coord

end SRG88O5O11.VenkovFrame
