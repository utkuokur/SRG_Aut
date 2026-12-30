import SRG88O5O11.FivePlane

/-!
# Discriminant forms of order 150 with Gauss sum `ζ₈ √|A|`

Let `(A, Q)` be a finite abelian group with an anisotropic quadratic form with values in `ℚ/ℤ`, killed
by 30, whose elements of order 2 are `0` and one element `δ` with `Q δ = 3/4`, with `25 ∣ |A|` and
Gauss sum `ζ₈ √|A|` (the Milgram identity for a lattice of rank 9).  Then
**`DiscOneFifty.realizes`**: `(A, Q)` is `ℤ/6 × (ℤ/5)²` with `Q (k, a, b) = 5k²/12 + (a² + 2b²)/5`
(`norm150`) — the discriminant form of the genus `3^1 5^-2` of determinant 150.

Proof.  `A` is the orthogonal sum of its 6-part and its 5-part (`x = −5x + 6x`).  The 5-part has order
divisible by 25 (the 6-part has no element of order 5), so it is the anisotropic plane
(`FivePlane.realizes`) with Gauss sum `−5`; hence the Gauss sum of the 6-part is `−ζ₈ √|A₆|`.  For
the 6-part, `5Q` has the Gauss sum `ζ₈ √|A₆|` (on the 3-part `5Q = −Q`, which conjugates the sum,
and the sum over the 3-part is `−i√|A₃|`), so `DiscSix.realizes` gives `5Q (k) = k²/12`, that is
`Q (k) = 25 Q (k) = 5k²/12`.
-/

namespace SRG88O5O11.DiscOneFifty

open IntegralLattices IntegralLattices.DiscriminantNorm IntegralLattices.GaussCharacter
  IntegralLattices.PrimarySplit IntegralLattices.DiscriminantGauss IntegralLattices.UnaryEvenGauss
  IntegralLattices.CyclicModels IntegralLattices.ElementaryModels

/-- The form `x ↦ 5x²/12` on `ℤ/6`. -/
def fiveSixNorm (x : ZMod 6) : ModZ := integerClass (5 * (x.val : ℚ) ^ 2 / 12)

/-- **The discriminant form of determinant 150**: `5k²/12 + (a² + 2b²)/5` on `ℤ/6 × (ℤ/5)²`. -/
def norm150 (x : ZMod 6 × (ZMod 5 × ZMod 5)) : ModZ := fiveSixNorm x.1 + FivePlane.planeNorm x.2

theorem phase_neg (r : ModZ) : phase (-r) = starRingEnd ℂ (phase r) := by
  obtain ⟨q, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective r
  change phase (-integerClass q) = starRingEnd ℂ (phase (integerClass q))
  rw [← map_neg, phase_integerClass, phase_integerClass, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, map_ofNat]

theorem one_sub_I_ne_zero : (1 - Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-! ### The 6-part: the form `5x²/12` -/

section Six

variable {A : Type*} [AddCommGroup A] [Fintype A] (Q : QuadraticMap ℤ A ModZ)

/-- **The discriminant form `5x²/12` on `ℤ/6`**: as `DiscSix.realizes`, with the opposite Gauss
sum. -/
theorem realizes_neg (ha : Q.Anisotropic) (h6 : ∀ x : A, (6 : ℤ) • x = 0)
    (δ : A) (hδ0 : δ ≠ 0) (hδ2 : (2 : ℤ) • δ = 0) (hδQ : Q δ = integerClass (3 / 4))
    (h2 : ∀ x : A, (2 : ℤ) • x = 0 → x = 0 ∨ x = δ)
    (hg : gauss Q = -(zeta * (Real.sqrt (Fintype.card A) : ℂ))) :
    Realizes Q fiveSixNorm := by
  classical
  have h12Q : ∀ x : A, (12 : ℤ) • Q x = 0 := fun x => by
    have h := twice_exponent_kills_value Q 6 x (h6 x)
    norm_num at h
    exact h
  set Q' : QuadraticMap ℤ A ModZ := (5 : ℤ) • Q with hQ'
  have hQ'x : ∀ x, Q' x = (5 : ℤ) • Q x := fun x => smul_apply _ _ _
  have hback : ∀ x, Q x = (5 : ℤ) • Q' x := by
    intro x
    rw [hQ'x, smul_smul]
    have h : ((5 : ℤ) * 5) • Q x = Q x + (2 : ℤ) • ((12 : ℤ) • Q x) := by module
    rw [h, h12Q x]
    have hz : (2 : ℤ) • (0 : ModZ) = 0 := smul_zero _
    rw [hz, add_zero]
  have ha' : Q'.Anisotropic := by
    intro x hx
    apply ha x
    rw [hback x, hx]
    exact smul_zero _
  have hδQ' : Q' δ = integerClass (3 / 4) := by
    rw [hQ'x, hδQ, ← map_zsmul]
    apply DiscSix.integerClass_eq_of_sub _ _ 3
    rw [zsmul_eq_mul]
    norm_num
  have hexp : ∀ x : A, (12 : ℤ) • x = 0 := by
    intro x
    have h : (12 : ℤ) • x = (2 : ℤ) • ((6 : ℤ) • x) := by
      rw [smul_smul]
      norm_num
    rw [h, h6, smul_zero]
  let : Fintype (killedPart (A := A) 4) := Fintype.ofFinite _
  let : Fintype (killedPart (A := A) 3) := Fintype.ofFinite _
  -- the 2-part
  have h4 : ∀ x : killedPart (A := A) 4, x.val = 0 ∨ x.val = δ := by
    intro x
    apply h2
    have hx : (4 : ℤ) • x.val = 0 := x.property
    have h : (2 : ℤ) • x.val = (6 : ℤ) • x.val - (4 : ℤ) • x.val := by
      rw [← sub_smul]
      norm_num
    rw [h, h6, hx, sub_zero]
  have hδ4 : (4 : ℤ) • δ = 0 := by
    have h : (4 : ℤ) • δ = (2 : ℤ) • ((2 : ℤ) • δ) := by
      rw [smul_smul]
      norm_num
    rw [h, hδ2, smul_zero]
  set zδ : killedPart (A := A) 4 := ⟨δ, hδ4⟩ with hzδ
  have huniv4 : (Finset.univ : Finset (killedPart (A := A) 4)) = {0, zδ} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases h4 x with h | h
    · left
      exact Subtype.ext h
    · right
      exact Subtype.ext h
  have hne : (0 : killedPart (A := A) 4) ≠ zδ := fun h => hδ0 (congrArg Subtype.val h).symm
  have hg4 : ∀ R : QuadraticMap ℤ A ModZ, R δ = integerClass (3 / 4) →
      gauss (fourPartQuadratic R) = 1 - Complex.I := by
    intro R hR
    unfold gauss
    rw [huniv4, Finset.sum_pair hne]
    have h0 : fourPartQuadratic R 0 = 0 := map_zero _
    have h1 : fourPartQuadratic R zδ = integerClass (3 / 4) := hR
    rw [h0, h1, DiscSix.phase_three_quarters, AddChar.map_zero_eq_one]
    ring
  have hcard4 : Fintype.card (killedPart (A := A) 4) = 2 := by
    rw [← Finset.card_univ, huniv4, Finset.card_pair hne]
  have hcard : Fintype.card A = 2 * Fintype.card (killedPart (A := A) 3) := by
    rw [Fintype.card_congr (primaryEquiv hexp).toEquiv, Fintype.card_prod, hcard4]
  -- the 3-part of `Q`
  set s : ℂ := (Real.sqrt (Fintype.card (killedPart (A := A) 3)) : ℂ) with hs
  have hg3 : gauss (fun x : killedPart (A := A) 3 => Q x.val) = -Complex.I * s := by
    have h1 : (1 - Complex.I) * gauss (fun x : killedPart (A := A) 3 => Q x.val) =
        -((1 + Complex.I) * s) := by
      rw [← hg4 Q hδQ, ← primary_gauss Q hexp, hg, hcard, ← zeta_mul_sqrt_two, hs]
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
      push_cast
      ring
    have h2 : (1 - Complex.I) * (-Complex.I * s) = -((1 + Complex.I) * s) := by
      linear_combination s * Complex.I_sq
    exact mul_left_cancel₀ one_sub_I_ne_zero (h1.trans h2.symm)
  -- on the 3-part, `5Q = −Q`
  have hconj : gauss (fun x : killedPart (A := A) 3 => Q' x.val) =
      starRingEnd ℂ (gauss (fun x : killedPart (A := A) 3 => Q x.val)) := by
    unfold gauss
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← phase_neg]
    congr 1
    have h3 : (3 : ℤ) • x.val = 0 := x.property
    have h6Q := twice_exponent_kills_value Q 3 x.val h3
    show Q' x.val = -Q x.val
    rw [hQ'x]
    have h : (5 : ℤ) • Q x.val = -Q x.val + (2 * 3 : ℤ) • Q x.val := by module
    rw [h, h6Q, add_zero]
  have hgQ' : gauss Q' = zeta * (Real.sqrt (Fintype.card A) : ℂ) := by
    have hc : starRingEnd ℂ (-Complex.I * s) = Complex.I * s := by
      rw [hs, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [primary_gauss Q' hexp, hg4 Q' hδQ', hconj, hg3, hc, hcard, hs]
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    push_cast
    linear_combination (-(Real.sqrt (Fintype.card (killedPart (A := A) 3)) : ℂ)) * Complex.I_sq +
      (-(Real.sqrt (Fintype.card (killedPart (A := A) 3)) : ℂ)) * zeta_mul_sqrt_two
  obtain ⟨e, he⟩ := DiscSix.realizes Q' ha' h6 δ hδ0 hδ2 hδQ' h2 hgQ'
  refine ⟨e, fun k => ?_⟩
  rw [hback, he k, DiscSix.sixNorm, fiveSixNorm, ← map_zsmul, zsmul_eq_mul]
  congr 1
  push_cast
  ring

end Six

/-! ### The split into the 6-part and the 5-part -/

section Split

variable {A : Type*} [AddCommGroup A]

theorem six_part_projection (h30 : ∀ x : A, (30 : ℤ) • x = 0) (x : A) :
    (-5 : ℤ) • x ∈ killedPart (A := A) 6 := by
  change (6 : ℤ) • ((-5 : ℤ) • x) = 0
  have h : (6 : ℤ) • ((-5 : ℤ) • x) = -((30 : ℤ) • x) := by module
  rw [h, h30, neg_zero]

theorem five_part_projection (h30 : ∀ x : A, (30 : ℤ) • x = 0) (x : A) :
    (6 : ℤ) • x ∈ killedPart (A := A) 5 := by
  change (5 : ℤ) • ((6 : ℤ) • x) = 0
  rw [smul_smul]
  exact h30 x

/-- `x ↦ (−5x, 6x)`, with inverse the sum. -/
def split30 (h30 : ∀ x : A, (30 : ℤ) • x = 0) :
    A ≃ₗ[ℤ] killedPart (A := A) 6 × killedPart (A := A) 5 where
  toFun x := (⟨(-5 : ℤ) • x, six_part_projection h30 x⟩, ⟨(6 : ℤ) • x, five_part_projection h30 x⟩)
  invFun p := p.1.val + p.2.val
  left_inv x := by
    change (-5 : ℤ) • x + (6 : ℤ) • x = x
    module
  right_inv p := by
    have h6 : (6 : ℤ) • p.1.val = 0 := p.1.property
    have h5 : (5 : ℤ) • p.2.val = 0 := p.2.property
    apply Prod.ext <;> apply Subtype.ext
    · change (-5 : ℤ) • (p.1.val + p.2.val) = p.1.val
      have h : (-5 : ℤ) • (p.1.val + p.2.val) =
          p.1.val - (6 : ℤ) • p.1.val - (5 : ℤ) • p.2.val := by module
      rw [h, h6, h5, sub_zero, sub_zero]
    · change (6 : ℤ) • (p.1.val + p.2.val) = p.2.val
      have h : (6 : ℤ) • (p.1.val + p.2.val) = (6 : ℤ) • p.1.val + p.2.val + (5 : ℤ) • p.2.val := by
        module
      rw [h, h6, h5, zero_add, add_zero]
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [smul_add]
  map_smul' k x := by
    apply Prod.ext <;> apply Subtype.ext
    · change (-5 : ℤ) • (k • x) = k • ((-5 : ℤ) • x)
      module
    · change (6 : ℤ) • (k • x) = k • ((6 : ℤ) • x)
      module

theorem polar_split (Q : QuadraticMap ℤ A ModZ) (x y : A) (hx : (6 : ℤ) • x = 0)
    (hy : (5 : ℤ) • y = 0) : QuadraticMap.polar Q x y = 0 := by
  have h1 : (6 : ℤ) • QuadraticMap.polar Q x y = 0 := by
    rw [← QuadraticMap.polar_smul_left, hx, QuadraticMap.polar_zero_left]
  have h2 : (5 : ℤ) • QuadraticMap.polar Q x y = 0 := by
    rw [← QuadraticMap.polar_smul_right, hy, QuadraticMap.polar_zero_right]
  have h : QuadraticMap.polar Q x y =
      (6 : ℤ) • QuadraticMap.polar Q x y - (5 : ℤ) • QuadraticMap.polar Q x y := by module
  rw [h, h1, h2, sub_zero]

end Split

/-! ### The discriminant form of order 150 -/

variable {A : Type*} [AddCommGroup A] [Fintype A] (Q : QuadraticMap ℤ A ModZ)

/-- **The discriminant form of order 150.** -/
theorem realizes (ha : Q.Anisotropic) (h30 : ∀ x : A, (30 : ℤ) • x = 0)
    (δ : A) (hδ0 : δ ≠ 0) (hδ2 : (2 : ℤ) • δ = 0) (hδQ : Q δ = integerClass (3 / 4))
    (h2 : ∀ x : A, (2 : ℤ) • x = 0 → x = 0 ∨ x = δ) (h25 : 25 ∣ Fintype.card A)
    (hg : gauss Q = zeta * (Real.sqrt (Fintype.card A) : ℂ)) :
    Realizes Q norm150 := by
  classical
  let : Fintype (killedPart (A := A) 6) := Fintype.ofFinite _
  let : Fintype (killedPart (A := A) 5) := Fintype.ofFinite _
  set Q6 : QuadraticMap ℤ (killedPart (A := A) 6) ModZ := Q.comp (killedPart 6).subtype with hQ6
  set Q5 : QuadraticMap ℤ (killedPart (A := A) 5) ModZ := Q.comp (killedPart 5).subtype with hQ5
  have hsum : ∀ p : killedPart (A := A) 6 × killedPart (A := A) 5,
      Q (p.1.val + p.2.val) = Q6 p.1 + Q5 p.2 := fun p =>
    FivePlane.value_add Q _ _ (polar_split Q _ _ p.1.property p.2.property)
  have hcardA : Fintype.card A =
      Fintype.card (killedPart (A := A) 6) * Fintype.card (killedPart (A := A) 5) := by
    rw [Fintype.card_congr (split30 h30).toEquiv, Fintype.card_prod]
  -- the 6-part has no element of order 5
  have h5n : ¬ 5 ∣ Fintype.card (killedPart (A := A) 6) := by
    intro h
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 5 h
    have h6x : (6 : ℤ) • x = 0 := Subtype.ext x.property
    have h6x' : (6 : ℕ) • x = 0 := by exact_mod_cast h6x
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h6x'
    rw [hx] at hd
    norm_num at hd
  have hcop : Nat.Coprime 25 (Fintype.card (killedPart (A := A) 6)) := by
    have h1 : Nat.Coprime 5 (Fintype.card (killedPart (A := A) 6)) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5n
    have h2 := Nat.Coprime.pow_left 2 h1
    norm_num at h2
    exact h2
  have h25' : 25 ∣ Fintype.card (killedPart (A := A) 5) := by
    rw [hcardA] at h25
    exact hcop.dvd_of_dvd_mul_left h25
  have hpos5 : 0 < Fintype.card (killedPart (A := A) 5) := Fintype.card_pos
  have hgt5 : 5 < Fintype.card (killedPart (A := A) 5) := by
    obtain ⟨k, hk⟩ := h25'
    rw [hk] at hpos5 ⊢
    have : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hpos5; simp at hpos5
      · exact h
    omega
  -- the 5-part
  have h5 : ∀ x : killedPart (A := A) 5, (5 : ℤ) • x = 0 := fun x => Subtype.ext x.property
  have ha5 : Q5.Anisotropic := fun x hx => Subtype.ext (ha x.val hx)
  obtain ⟨e5, he5⟩ := FivePlane.realizes Q5 h5 ha5 hgt5
  have hcard5 : Fintype.card (killedPart (A := A) 5) = 25 := by
    rw [← Fintype.card_congr e5.toEquiv, Fintype.card_prod, ZMod.card]
  have hg5 : gauss Q5 = -5 := by
    rw [gauss_equiv FivePlane.planeNorm Q5 e5.toEquiv he5, FivePlane.gauss_planeNorm]
  -- the Gauss sum of the 6-part
  have hgprod : gauss Q = gauss Q6 * gauss Q5 := by
    rw [gauss_equiv (fun p : killedPart (A := A) 6 × killedPart (A := A) 5 => Q6 p.1 + Q5 p.2) Q
      (split30 h30).symm.toEquiv hsum]
    exact gauss_prod Q6 Q5
  have hg6 : gauss Q6 = -(zeta * (Real.sqrt (Fintype.card (killedPart (A := A) 6)) : ℂ)) := by
    have hsq : Real.sqrt (Fintype.card A : ℝ) =
        5 * Real.sqrt (Fintype.card (killedPart (A := A) 6)) := by
      rw [hcardA, hcard5]
      push_cast
      rw [Real.sqrt_mul (Nat.cast_nonneg _), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    rw [hgprod, hg5, hsq] at hg
    push_cast at hg
    have h5ne : (-5 : ℂ) ≠ 0 := by norm_num
    apply mul_right_cancel₀ h5ne
    linear_combination hg
  -- the 6-part
  have hδ6 : δ ∈ killedPart (A := A) 6 := by
    change (6 : ℤ) • δ = 0
    have h : (6 : ℤ) • δ = (3 : ℤ) • ((2 : ℤ) • δ) := by rw [smul_smul]; norm_num
    rw [h, hδ2, smul_zero]
  have h6 : ∀ x : killedPart (A := A) 6, (6 : ℤ) • x = 0 := fun x => Subtype.ext x.property
  have ha6 : Q6.Anisotropic := fun x hx => Subtype.ext (ha x.val hx)
  obtain ⟨e6, he6⟩ := realizes_neg Q6 ha6 h6 ⟨δ, hδ6⟩
    (fun h => hδ0 (congrArg Subtype.val h)) (Subtype.ext hδ2) hδQ
    (fun x hx => by
      rcases h2 x.val (congrArg Subtype.val hx) with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)) hg6
  refine ⟨(e6.prodCongr e5).trans (split30 h30).symm, fun x => ?_⟩
  change Q ((e6 x.1).val + (e5 x.2).val) = _
  rw [hsum (e6 x.1, e5 x.2), norm150]
  change Q6 (e6 x.1) + Q5 (e5 x.2) = _
  rw [he6, he5]

end SRG88O5O11.DiscOneFifty
