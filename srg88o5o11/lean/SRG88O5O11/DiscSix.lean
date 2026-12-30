import IntegralLattices.CyclicModels
import IntegralLattices.DiscriminantGauss
import IntegralLattices.ElementaryModels
import IntegralLattices.GaussCharacter
import IntegralLattices.UnaryEvenGauss

/-!
# Discriminant forms killed by 6 with Gauss sum `ζ₈ √|A|`

Let `(A, Q)` be a finite abelian group with an anisotropic quadratic form with values in `ℚ/ℤ`,
killed by 6, whose elements of order 2 are `0` and one element `δ` with `Q δ = 3/4`, and whose Gauss
sum is `ζ₈ √|A|` (the Milgram identity for a lattice of rank `≡ 1 mod 8`).  Then `A` is cyclic of
order 6 with a generator `γ`, `Q γ = 1/12` (`DiscSix.realizes`): the discriminant form of `E₈ ⊕ ⟨6⟩`
and of `A₂ ⊕ E₇`.

Proof.  The Gauss sum is the product of the sums over the 2-part and over the 3-part
(`primary_gauss`), and the sum over the 2-part is `1 − i`; so the sum over the 3-part `A₃` is
`i √|A₃|`.  On `A₃ ∖ {0}` the form takes the values `1/3` and `2/3` only, with phases
`−1/2 ± (√3/2) i`.  The real part gives `1 − (|A₃| − 1)/2 = 0`, so `|A₃| = 3`; the imaginary part gives
the value `1/3` on both non-zero elements.  No classification of anisotropic forms is used.
-/

namespace SRG88O5O11.DiscSix

open IntegralLattices IntegralLattices.DiscriminantNorm IntegralLattices.GaussCharacter
  IntegralLattices.PrimarySplit IntegralLattices.DiscriminantGauss
  IntegralLattices.UnaryEvenGauss IntegralLattices.CyclicModels IntegralLattices.ElementaryModels

/-- The form `x ↦ x²/12` on `ℤ/6`. -/
def sixNorm (x : ZMod 6) : ModZ := integerClass ((x.val : ℚ) ^ 2 / 12)

theorem integerClass_eq_of_sub (a b : ℚ) (n : ℤ) (h : a - b = n) :
    integerClass a = integerClass b :=
  (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr (Submodule.mem_one.mpr ⟨n, h.symm⟩)

/-- The elements of `ℚ/ℤ` killed by 3. -/
theorem three_torsion (r : ModZ) (h : (3 : ℤ) • r = 0) :
    r = 0 ∨ r = integerClass (1 / 3) ∨ r = integerClass (2 / 3) := by
  obtain ⟨q, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective r
  change (3 : ℤ) • integerClass q = 0 at h
  rw [← map_zsmul] at h
  obtain ⟨n, hn⟩ := (integerClass_zero_iff _).mp h
  rw [zsmul_eq_mul] at hn
  push_cast at hn
  have hq : q = (n : ℚ) / 3 := by linarith
  have hdiv : (n : ℚ) = 3 * ((n / 3 : ℤ) : ℚ) + ((n % 3 : ℤ) : ℚ) := by
    have h1 : n = 3 * (n / 3) + n % 3 := by omega
    exact_mod_cast h1
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · left
    apply (integerClass_zero_iff q).mpr
    refine ⟨n / 3, ?_⟩
    rw [hq, hdiv, h0]
    push_cast
    ring
  · right; left
    apply integerClass_eq_of_sub q (1 / 3) (n / 3)
    rw [hq, hdiv, h1]
    push_cast
    ring
  · right; right
    apply integerClass_eq_of_sub q (2 / 3) (n / 3)
    rw [hq, hdiv, h2]
    push_cast
    ring

theorem sqrt_three_mul : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem phase_one_third :
    phase (integerClass (1 / 3)) = -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have h : integerClass (1 / 3 : ℚ) = integerClass (2 / 3) + integerClass (2 / 3) := by
    rw [← map_add]
    exact integerClass_eq_of_sub _ _ (-1) (by norm_num)
  rw [h, phase.map_add_eq_mul, phase_two_thirds]
  linear_combination (-1 / 4 : ℂ) * sqrt_three_mul +
    ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq

theorem phase_three_quarters : phase (integerClass (3 / 4)) = -Complex.I := by
  have h : integerClass (3 / 4 : ℚ) = integerClass (((6 : ℕ) : ℚ) / 8) := by
    congr 1
    norm_num
  have h6 : zeta ^ 6 = zeta ^ 2 * zeta ^ 4 := by ring
  rw [h, phase_eighth, h6, zeta_sq, zeta_four]
  ring

section Main

variable {A : Type*} [AddCommGroup A] [Fintype A] (Q : QuadraticMap ℤ A ModZ)

/-- **The discriminant form of order 6.** -/
theorem realizes (ha : Q.Anisotropic) (h6 : ∀ x : A, (6 : ℤ) • x = 0)
    (δ : A) (hδ0 : δ ≠ 0) (hδ2 : (2 : ℤ) • δ = 0) (hδQ : Q δ = integerClass (3 / 4))
    (h2 : ∀ x : A, (2 : ℤ) • x = 0 → x = 0 ∨ x = δ)
    (hg : gauss Q = zeta * (Real.sqrt (Fintype.card A) : ℂ)) :
    Realizes Q sixNorm := by
  classical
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
  have hg4 : gauss (fourPartQuadratic Q) = 1 - Complex.I := by
    unfold gauss
    rw [huniv4, Finset.sum_pair hne]
    have h0 : fourPartQuadratic Q 0 = 0 := map_zero _
    have h1 : fourPartQuadratic Q zδ = integerClass (3 / 4) := hδQ
    rw [h0, h1, phase_three_quarters, AddChar.map_zero_eq_one]
    ring
  have hcard4 : Fintype.card (killedPart (A := A) 4) = 2 := by
    rw [← Finset.card_univ, huniv4, Finset.card_pair hne]
  have hcard : Fintype.card A = 2 * Fintype.card (killedPart (A := A) 3) := by
    rw [Fintype.card_congr (primaryEquiv hexp).toEquiv, Fintype.card_prod, hcard4]
  -- the Gauss sum of the 3-part
  have hprim := primary_gauss Q hexp
  have hg3 : gauss (fun x : killedPart (A := A) 3 => Q x.val) =
      Complex.I * (Real.sqrt (Fintype.card (killedPart (A := A) 3)) : ℂ) := by
    have h1 : (1 - Complex.I) * gauss (fun x : killedPart (A := A) 3 => Q x.val) =
        (1 + Complex.I) * (Real.sqrt (Fintype.card (killedPart (A := A) 3)) : ℂ) := by
      rw [← hg4, ← hprim, hg, hcard, ← zeta_mul_sqrt_two]
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
      push_cast
      ring
    linear_combination ((1 + Complex.I) / 2) * h1 +
      ((gauss (fun x : killedPart (A := A) 3 => Q x.val) +
        (Real.sqrt (Fintype.card (killedPart (A := A) 3)) : ℂ)) / 2) * Complex.I_sq
  -- the values of the form on the 3-part
  have hval : ∀ x : killedPart (A := A) 3, x ≠ 0 →
      Q x.val = integerClass (1 / 3) ∨ Q x.val = integerClass (2 / 3) := by
    intro x hx0
    have hx : (3 : ℤ) • x.val = 0 := x.property
    have h6Q := twice_exponent_kills_value Q 3 x.val hx
    have h4x : (4 : ℤ) • x.val = x.val := by
      have h : (4 : ℤ) • x.val = x.val + (3 : ℤ) • x.val := by module
      rw [h, hx, add_zero]
    have h16 : (16 : ℤ) • Q x.val = Q x.val := by
      have h := QuadraticMap.map_smul Q (4 : ℤ) x.val
      rw [h4x] at h
      have e : ((4 : ℤ) * 4) = 16 := by norm_num
      rw [e] at h
      exact h.symm
    have h3Q : (3 : ℤ) • Q x.val = 0 := by
      have h : (3 : ℤ) • Q x.val =
          (16 : ℤ) • Q x.val - Q x.val - (2 : ℤ) • ((2 * 3 : ℤ) • Q x.val) := by module
      have hz : (2 : ℤ) • ((2 * 3 : ℤ) • Q x.val) = 0 := by
        rw [h6Q]
        exact smul_zero _
      rw [h, h16, hz, sub_self, sub_zero]
    rcases three_torsion (Q x.val) h3Q with h | h | h
    · exact absurd (Subtype.ext (ha x.val h)) hx0
    · exact Or.inl h
    · exact Or.inr h
  -- real parts
  have hre : ∀ x : killedPart (A := A) 3,
      (phase (Q x.val)).re = -1 / 2 + if x = 0 then 3 / 2 else 0 := by
    intro x
    by_cases hx : x = 0
    · rw [ite_eq_left hx, hx]
      have h0 : Q ((0 : killedPart (A := A) 3) : A) = 0 := map_zero Q
      rw [h0, AddChar.map_zero_eq_one]
      norm_num
    · rw [ite_eq_right hx]
      rcases hval x hx with h | h
      · rw [h, phase_one_third]
        simp
      · rw [h, phase_two_thirds]
        simp
  have hn3 : Fintype.card (killedPart (A := A) 3) = 3 := by
    have h1 : (gauss (fun x : killedPart (A := A) 3 => Q x.val)).re =
        -1 / 2 * (Fintype.card (killedPart (A := A) 3) : ℝ) + 3 / 2 := by
      unfold gauss
      rw [Complex.re_sum]
      simp only [hre]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ 0,
        ite_eq_left (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hg3] at h1
    simp at h1
    have h2 : (Fintype.card (killedPart (A := A) 3) : ℝ) = 3 := by linarith
    exact_mod_cast h2
  -- imaginary parts
  have him_le : ∀ x : killedPart (A := A) 3, (phase (Q x.val)).im ≤ Real.sqrt 3 / 2 := by
    intro x
    have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    by_cases hx : x = 0
    · have h0 : Q ((0 : killedPart (A := A) 3) : A) = 0 := map_zero Q
      rw [hx, h0, AddChar.map_zero_eq_one]
      simp
      linarith
    · rcases hval x hx with h | h
      · rw [h, phase_one_third]
        simp
      · rw [h, phase_two_thirds]
        simp
        linarith
  have hone : ∀ x : killedPart (A := A) 3, x ≠ 0 → Q x.val = integerClass (1 / 3) := by
    intro x hx
    rcases hval x hx with h | h
    · exact h
    · exfalso
      have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsub : ({0, x} : Finset (killedPart (A := A) 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hpair : (0 : killedPart (A := A) 3) ≠ x := fun h => hx h.symm
      have hsplit := Finset.sum_sdiff hsub (f := fun y : killedPart (A := A) 3 => (phase (Q y.val)).im)
      rw [Finset.sum_pair hpair] at hsplit
      have h0 : Q ((0 : killedPart (A := A) 3) : A) = 0 := map_zero Q
      have hx_im : (phase (Q x.val)).im = -(Real.sqrt 3 / 2) := by
        rw [h, phase_two_thirds]
        simp
      have h0_im : (phase (Q ((0 : killedPart (A := A) 3) : A))).im = 0 := by
        rw [h0, AddChar.map_zero_eq_one]
        simp
      have hcardsd : (Finset.univ \ ({0, x} : Finset (killedPart (A := A) 3))).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hn3, Finset.card_pair hpair]
      have hrest : ∑ y ∈ Finset.univ \ ({0, x} : Finset (killedPart (A := A) 3)),
          (phase (Q y.val)).im ≤ Real.sqrt 3 / 2 := by
        have h := Finset.sum_le_card_nsmul (Finset.univ \ ({0, x} : Finset (killedPart (A := A) 3)))
          (fun y : killedPart (A := A) 3 => (phase (Q y.val)).im) (Real.sqrt 3 / 2)
          (fun y _ => him_le y)
        rw [hcardsd, one_nsmul] at h
        exact h
      have him : (gauss (fun x : killedPart (A := A) 3 => Q x.val)).im = Real.sqrt 3 := by
        rw [hg3, hn3]
        simp
      unfold gauss at him
      rw [Complex.im_sum] at him
      rw [h0_im, hx_im, him] at hsplit
      linarith
  -- a generator of the 3-part
  have hnontriv : ∃ g : killedPart (A := A) 3, g ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : Fintype.card (killedPart (A := A) 3) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  obtain ⟨g, hg0⟩ := hnontriv
  have hg3' : (3 : ℤ) • g = 0 := Subtype.ext g.property
  have hgg0 : g + g ≠ 0 := by
    intro h
    apply hg0
    have h1 : g = (3 : ℤ) • g - (g + g) := by module
    rw [h1, hg3', h, sub_zero]
  have hggg : g + g ≠ g := by
    intro h
    apply hg0
    have h1 : g = (g + g) - g := by module
    rw [h1, h, sub_self]
  have huniv3 : ({0, g, g + g} : Finset (killedPart (A := A) 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hn3, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hggg)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hg0, Ne.symm hgg0⟩
  have hcover3 : ∀ y : killedPart (A := A) 3, y = 0 ∨ y = g ∨ y = g + g := by
    intro y
    have hy : y ∈ ({0, g, g + g} : Finset (killedPart (A := A) 3)) := by
      rw [huniv3]
      exact Finset.mem_univ y
    simpa using hy
  -- the generator of the group
  have hγ6 : ((6 : ℕ) : ℤ) • (δ + g.val) = 0 := by exact_mod_cast h6 (δ + g.val)
  have hgval3 : (3 : ℤ) • g.val = 0 := g.property
  have hδγ : δ = (3 : ℤ) • (δ + g.val) := by
    have h : (3 : ℤ) • (δ + g.val) = δ + (2 : ℤ) • δ + (3 : ℤ) • g.val := by module
    rw [h, hδ2, hgval3, add_zero, add_zero]
  have hgγ : g.val = (4 : ℤ) • (δ + g.val) := by
    have h : (4 : ℤ) • (δ + g.val) = (2 : ℤ) • ((2 : ℤ) • δ) + g.val + (3 : ℤ) • g.val := by module
    rw [h, hδ2, hgval3, smul_zero, zero_add, add_zero]
  have hsurj : Function.Surjective (generatorHom 6 (δ + g.val) hγ6) := by
    intro x
    have hsum := projection_sum hexp x
    have h9 : (9 : ℤ) • x = 0 ∨ (9 : ℤ) • x = δ := h4 ⟨(9 : ℤ) • x, four_part_projection hexp x⟩
    have h4' := hcover3 ⟨(4 : ℤ) • x, three_part_projection hexp x⟩
    have h4v : (4 : ℤ) • x = 0 ∨ (4 : ℤ) • x = g.val ∨ (4 : ℤ) • x = g.val + g.val := by
      rcases h4' with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    have key : ∃ k : ℤ, x = k • (δ + g.val) := by
      rcases h9 with ha9 | ha9 <;> rcases h4v with hb | hb | hb
      · exact ⟨0, by rw [← hsum, ha9, hb]; simp⟩
      · exact ⟨4, by rw [← hsum, ha9, hb, zero_add]; exact hgγ⟩
      · refine ⟨8, ?_⟩
        rw [← hsum, ha9, hb, zero_add]
        have h : (8 : ℤ) • (δ + g.val) = (4 : ℤ) • (δ + g.val) + (4 : ℤ) • (δ + g.val) := by module
        rw [h, ← hgγ]
      · exact ⟨3, by rw [← hsum, ha9, hb, add_zero]; exact hδγ⟩
      · refine ⟨7, ?_⟩
        rw [← hsum, ha9, hb]
        have h : (7 : ℤ) • (δ + g.val) = (3 : ℤ) • (δ + g.val) + (4 : ℤ) • (δ + g.val) := by module
        rw [h, ← hgγ, ← hδγ]
      · refine ⟨11, ?_⟩
        rw [← hsum, ha9, hb]
        have h : (11 : ℤ) • (δ + g.val) =
            (3 : ℤ) • (δ + g.val) + ((4 : ℤ) • (δ + g.val) + (4 : ℤ) • (δ + g.val)) := by module
        rw [h, ← hgγ, ← hδγ]
    obtain ⟨k, hk⟩ := key
    exact ⟨(k : ZMod 6), by rw [generatorHom_intCast, hk]⟩
  have hbij : Function.Bijective (generatorHom 6 (δ + g.val) hγ6) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    rw [ZMod.card, hcard, hn3]
  refine ⟨(AddEquiv.ofBijective (generatorHom 6 (δ + g.val) hγ6) hbij).toIntLinearEquiv, ?_⟩
  intro k
  change Q (generatorHom 6 (δ + g.val) hγ6 k) = sixNorm k
  have hQγ : Q (δ + g.val) = integerClass (13 / 12) := by
    have h := quadratic_primary_sum Q zδ g
    change Q (δ + g.val) = Q δ + Q g.val at h
    rw [h, hδQ, hone g hg0, ← map_add]
    congr 1
    norm_num
  rw [generatorHom_val, QuadraticMap.map_smul, hQγ, sixNorm]
  have h1 : ((k.val : ℤ) * (k.val : ℤ)) • integerClass (13 / 12 : ℚ) =
      integerClass ((((k.val : ℤ) * (k.val : ℤ) : ℤ) : ℚ) * (13 / 12)) := by
    rw [← map_zsmul, zsmul_eq_mul]
  rw [h1]
  apply integerClass_eq_of_sub _ _ ((k.val : ℤ) * (k.val : ℤ))
  push_cast
  ring

end Main

end SRG88O5O11.DiscSix
