import IntegralLattices.GaussCharacter

/-!
# The Gauss sum of the lattice `⟨2w⟩`

`unaryNorm w` is the form `a ↦ a²/4w` on `ℤ/2w`, the discriminant form of the lattice of rank one
with norm `2w`, and `term w k = e(k²/4w)` its character value, which depends only on `k` modulo `2w`
(`term_add_mul`).  `SignedEvaluation w` is the statement `Σ_{a mod 2w} e(a²/4w) = ζ₈ √(2w)`, the
value with its sign; it is proved in `UnaryEvenGaussSign`.
-/

namespace IntegralLattices.UnaryEvenGauss

open DiscriminantNorm GaussCharacter
open scoped BigOperators

/-- Half-norm of the positive unary even lattice with diagonal `2w`, on its
discriminant group `Z/2w`. -/
def unaryNorm (w : ℕ) (a : ZMod (2*w)) : ModZ := integerClass (((a.val : ℚ)^2)/(4*w))

/-- The phase of the same value at an integer representative `k`. -/
noncomputable def term (w : ℕ) (k : ℤ) : ℂ := phase (integerClass (((k : ℚ)^2)/(4*w)))

theorem phase_unaryNorm (w : ℕ) (a : ZMod (2*w)) : phase (unaryNorm w a) = term w a.val := by
  simp only [unaryNorm, term, Int.cast_natCast]

/-! ### Integer identities for the term function -/

theorem four_mul_ne_zero (w : ℕ) (hw : 0 < w) : (4*(w : ℚ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast hw.ne')

/-- `k² - l² ≡ 0 mod 4w` gives equal classes. -/
theorem integerClass_eq_of_sq (w : ℕ) (hw : 0 < w) (k l n : ℤ) (h : k^2 - l^2 = 4*w*n) :
    integerClass ((k : ℚ)^2/(4*w)) = integerClass ((l : ℚ)^2/(4*w)) := by
  apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
  apply Submodule.mem_one.mpr
  refine ⟨n, ?_⟩
  change (n : ℚ) = (k : ℚ)^2/(4*w) - (l : ℚ)^2/(4*w)
  have hq : (k : ℚ)^2 - (l : ℚ)^2 = 4*w*n := by exact_mod_cast h
  rw [div_sub_div_same, eq_div_iff (four_mul_ne_zero w hw)]
  linarith [hq]

theorem term_eq_of_sq (w : ℕ) (hw : 0 < w) (k l n : ℤ) (h : k^2 - l^2 = 4*w*n) :
    term w k = term w l :=
  congrArg phase (integerClass_eq_of_sq w hw k l n h)

theorem term_add_mul (w : ℕ) (hw : 0 < w) (k m : ℤ) : term w (k + 2*w*m) = term w k :=
  term_eq_of_sq w hw _ _ (k*m + w*m^2) (by ring)

/-! ### The Gauss sum as a range sum -/

theorem sum_zmod_val (n : ℕ) [NeZero n] (f : ℕ → ℂ) :
    ∑ a : ZMod n, f a.val = ∑ i ∈ Finset.range n, f i := by
  apply Finset.sum_nbij' (fun a : ZMod n => a.val) (fun i : ℕ => (i : ZMod n))
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro i _
    exact Finset.mem_univ _
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro a _
    rfl

theorem gauss_eq_range (w : ℕ) [NeZero w] :
    gauss (unaryNorm w) = ∑ i ∈ Finset.range (2*w), term w i := by
  unfold gauss
  simp only [phase_unaryNorm]
  exact sum_zmod_val (2*w) (fun i => term w i)

/-! ### Exact values at weights one and two -/

theorem zeta_eq : zeta = (Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2*Complex.I := by
  unfold zeta
  rw [phase_integerClass]
  have h : 2*(Real.pi : ℂ)*Complex.I*((1/8 : ℚ) : ℂ) =
      ((Real.pi/4 : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  rfl

theorem sqrt_two_mul_sqrt_two : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  rfl

theorem zeta_mul_sqrt_two : zeta * (Real.sqrt 2 : ℂ) = 1 + Complex.I := by
  rw [zeta_eq]
  linear_combination (1/2 + Complex.I/2) * sqrt_two_mul_sqrt_two

/-! ### The signed evaluation -/

/-- The claimed signed value `ζ·√(2w)` of the unary Gauss sum at weight `w`. -/
def SignedEvaluation (w : ℕ) [NeZero w] : Prop :=
  gauss (unaryNorm w) = zeta * ((Real.sqrt (2*(w : ℝ)) : ℝ) : ℂ)

end IntegralLattices.UnaryEvenGauss
