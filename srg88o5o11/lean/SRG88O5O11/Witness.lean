import SRG88O5O11.Positivity

/-!
# From positivity to integer inequalities

Elements of the group ring of `ZMod 11` over `ℤ` are functions `ZMod 11 → ℤ` (`gconv`: product,
`gstar`: inversion of the group element).  `gev ζ k` evaluates at the character `k`; it is a ring
homomorphism and turns `gstar` into complex conjugation.  Summing over the characters picks the
coefficient of `0`, so for `w = β β*` and any `μ` whose values `gev ζ k μ` (`k ≠ 0`) are
non-negative reals,

  `0 ≤ 11 · (w μ)₀ − (Σ w)(Σ μ)`      (`witness_nonneg`),

an inequality between integers.  Applied to the principal minors of `M` and `9 − M`, computed in
the group ring, this is the test that discards most triples of orbits.
-/

namespace SRG88O5O11

open Finset Matrix

open scoped ComplexOrder

/-! ### The group ring -/

/-- The product of the group ring. -/
def gconv (a b : ZMod 11 → ℤ) : ZMod 11 → ℤ := fun d => ∑ i, a i * b (d - i)

/-- The involution `d ↦ −d`. -/
def gstar (a : ZMod 11 → ℤ) : ZMod 11 → ℤ := fun d => a (-d)

/-- Evaluation at the character `k`. -/
noncomputable def gev (ζ : ℂ) (k : ZMod 11) (a : ZMod 11 → ℤ) : ℂ := ∑ d, (a d : ℂ) * chiZ ζ k d

section Eval

variable {ζ : ℂ}

theorem gev_add (k : ZMod 11) (a b : ZMod 11 → ℤ) :
    gev ζ k (fun d => a d + b d) = gev ζ k a + gev ζ k b := by
  simp only [gev, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem gev_sub (k : ZMod 11) (a b : ZMod 11 → ℤ) :
    gev ζ k (fun d => a d - b d) = gev ζ k a - gev ζ k b := by
  simp only [gev, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem gev_conv (hζ : ζ ^ 11 = 1) (k : ZMod 11) (a b : ZMod 11 → ℤ) :
    gev ζ k (gconv a b) = gev ζ k a * gev ζ k b := by
  simp only [gev, gconv, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Fintype.sum_equiv (Equiv.subRight i)
    (fun d => (a i : ℂ) * (b (d - i) : ℂ) * chiZ ζ k d)
    (fun e => (a i : ℂ) * chiZ ζ k i * ((b e : ℂ) * chiZ ζ k e)) ?_]
  intro d
  simp only [Equiv.subRight_apply]
  have hd : chiZ ζ k d = chiZ ζ k (d - i) * chiZ ζ k i := by
    rw [← chiZ_add hζ, sub_add_cancel]
  rw [hd]
  ring

theorem gev_star (hζ : ζ ^ 11 = 1) (k : ZMod 11) (a : ZMod 11 → ℤ) :
    gev ζ k (gstar a) = (starRingEnd ℂ) (gev ζ k a) := by
  simp only [gev, gstar, map_sum, map_mul, map_intCast]
  rw [Fintype.sum_equiv (Equiv.neg (ZMod 11)) (fun d => (a (-d) : ℂ) * chiZ ζ k d)
    (fun e => (a e : ℂ) * (starRingEnd ℂ) (chiZ ζ k e)) ?_]
  intro d
  simp only [Equiv.neg_apply]
  rw [conj_chiZ hζ, neg_neg]

theorem gev_zero_char (a : ZMod 11 → ℤ) : gev ζ 0 a = ((∑ d, a d : ℤ) : ℂ) := by
  simp [gev, chiZ]

/-- Summing over all characters picks the coefficient of `0`. -/
theorem sum_gev (hζ : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) (a : ZMod 11 → ℤ) :
    ∑ k, gev ζ k a = 11 * (a 0 : ℂ) := by
  simp only [gev]
  rw [Finset.sum_comm]
  have h : ∀ d : ZMod 11, ∑ k, (a d : ℂ) * chiZ ζ k d = if d = 0 then 11 * (a 0 : ℂ) else 0 := by
    intro d
    rw [← Finset.mul_sum]
    by_cases hd : d = 0
    · subst hd
      simp [chiZ_zero, mul_comm]
    · rw [ite_eq_right hd, Finset.sum_congr rfl fun k _ => chiZ_comm ζ k d, sum_chiZ hζ hζ1 hd, mul_zero]
  rw [Finset.sum_congr rfl fun d _ => h d]
  simp

/-- The sum over the non-trivial characters. -/
theorem sum_gev_ne_zero (hζ : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) (a : ZMod 11 → ℤ) :
    ∑ k ∈ univ.erase (0 : ZMod 11), gev ζ k a = ((11 * a 0 - ∑ d, a d : ℤ) : ℂ) := by
  have h := Finset.add_sum_erase univ (fun k => gev ζ k a) (Finset.mem_univ (0 : ZMod 11))
  beta_reduce at h
  rw [sum_gev hζ hζ1, gev_zero_char] at h
  push_cast at h ⊢
  linear_combination h

theorem nonneg_mul_of_nonneg {x y : ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  obtain ⟨hx1, hx2⟩ := Complex.nonneg_iff.1 hx
  obtain ⟨hy1, hy2⟩ := Complex.nonneg_iff.1 hy
  refine Complex.nonneg_iff.2 ⟨?_, ?_⟩
  · rw [Complex.mul_re, ← hx2, ← hy2, zero_mul, sub_zero]
    exact mul_nonneg hx1 hy1
  · rw [Complex.mul_im, ← hx2, ← hy2, mul_zero, zero_mul, add_zero]

/-- **The integer inequality.**  `β` is any element of the group ring (the witness), `μ` an
element whose values at the non-trivial characters are non-negative reals. -/
theorem witness_nonneg (hζ : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) (β μ : ZMod 11 → ℤ)
    (hμ : ∀ k : ZMod 11, k ≠ 0 → 0 ≤ gev ζ k μ) :
    0 ≤ 11 * gconv (gconv β (gstar β)) μ 0 - (∑ d, gconv β (gstar β) d) * ∑ d, μ d := by
  have hterm : ∀ k ∈ univ.erase (0 : ZMod 11), 0 ≤ gev ζ k (gconv (gconv β (gstar β)) μ) := by
    intro k hk
    rw [gev_conv hζ, gev_conv hζ, gev_star hζ, Complex.mul_conj]
    exact nonneg_mul_of_nonneg (Complex.zero_le_real.2 (Complex.normSq_nonneg _))
      (hμ k (Finset.ne_of_mem_erase hk))
  have hsum := Finset.sum_nonneg hterm
  rw [sum_gev_ne_zero hζ hζ1] at hsum
  have h0 : (∑ d, gconv (gconv β (gstar β)) μ d : ℤ) = (∑ d, gconv β (gstar β) d) * ∑ d, μ d := by
    have h := gev_conv (ζ := ζ) hζ 0 (gconv β (gstar β)) μ
    rw [gev_zero_char, gev_zero_char, gev_zero_char, ← Int.cast_mul] at h
    exact_mod_cast h
  rw [h0] at hsum
  have hre := (Complex.nonneg_iff.1 hsum).1
  rw [Complex.intCast_re] at hre
  exact_mod_cast hre

end Eval

/-! ### The matrices `M` and `9 − M` in the group ring, and their minors -/

section Minors

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] {ζ : ℂ}

theorem Nmat_apply (χ : ZMod 11 → ℂ) (i j : Fin 8) :
    Nmat H χ i j = (if i = j then 9 else 0) - Mmat H χ i j := by
  unfold Nmat
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem exists_root : ∃ ζ : ℂ, ζ ^ 11 = 1 ∧ ζ ≠ 1 := by
  have h := Complex.isPrimitiveRoot_exp 11 (by norm_num)
  exact ⟨_, h.pow_eq_one, h.ne_one (by norm_num)⟩

end Minors

end SRG88O5O11
