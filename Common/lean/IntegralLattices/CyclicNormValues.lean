import IntegralLattices.CyclicRemainder

/-!
# The norms in the case of an element of order four

For an anisotropic quadratic module killed by 4 with an element `a` of order four: the norm of `a`
is an odd multiple of `1/8` (`generator_norm`), and a nonzero element of the orthogonal complement
of `a` has norm `1/4` or `3/4`, not `1/2` (`remainder_generator_norm`, `remainder_norm_ne_half`).
-/

namespace IntegralLattices.CyclicNormValues

open DiscriminantNorm PrimarySplit Doubling TwoTorsion CyclicArithmetic CyclicSplit CyclicRemainder

theorem odd_eighth_values (z : ModZ) (h8 : (8 : ℤ) • z = 0)
    (h4 : (4 : ℤ) • z = integerClass (1/2)) :
    ∃ c : Fin 4, z = integerClass ((2*(c.val : ℚ)+1)/8) := by
  obtain ⟨i, hi⟩ := torsion_representative 8 (by omega) z h8
  fin_cases i
  · rw [hi, ← map_smul] at h4
    norm_num at h4
    exact False.elim (halfClass_nonzero (by simpa using h4.symm))
  · exact ⟨0, by simpa using hi⟩
  · rw [hi, ← map_smul] at h4
    norm_num at h4
    exact False.elim (halfClass_nonzero h4.symm)
  · exact ⟨1, by norm_num at hi ⊢; exact hi⟩
  · rw [hi, ← map_smul] at h4
    have hz : integerClass 2 = 0 := (integerClass_zero_iff _).mpr ⟨2, rfl⟩
    norm_num at h4
    rw [hz] at h4
    exact False.elim (halfClass_nonzero h4.symm)
  · exact ⟨2, by norm_num at hi ⊢; exact hi⟩
  · rw [hi, ← map_smul] at h4
    have hz : integerClass 3 = 0 := (integerClass_zero_iff _).mpr ⟨3, rfl⟩
    norm_num at h4
    rw [hz] at h4
    exact False.elim (halfClass_nonzero h4.symm)
  · exact ⟨3, by norm_num at hi ⊢; exact hi⟩

theorem nonzero_four_torsion_values (z : ModZ) (h4 : (4 : ℤ) • z = 0)
    (hz : z ≠ 0) (hh : z ≠ integerClass (1/2)) :
    ∃ c : Fin 2, z = integerClass ((2*(c.val : ℚ)+1)/4) := by
  obtain ⟨i, hi⟩ := torsion_representative 4 (by omega) z h4
  fin_cases i
  · exact False.elim (hz (by simpa using hi))
  · exact ⟨0, by simpa using hi⟩
  · exact False.elim (hh (by norm_num at hi; exact hi))
  · exact ⟨1, by norm_num at hi ⊢; exact hi⟩

variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h4 : ∀ x : A, (4 : ℤ) • x = 0) (ha : Q.Anisotropic)
    (a : A) (ha2 : (2 : ℤ) • a ≠ 0)

include h4 ha ha2 in
theorem generator_norm : ∃ c : Fin 4, Q a = integerClass ((2*(c.val : ℚ)+1)/8) := by
  apply odd_eighth_values _ (twice_exponent_kills_value Q 4 a (h4 a))
  have h := nonzero_double_norm Q h4 ha a ha2
  simpa only [Q.map_smul] using! h

include h4 ha ha2 in
theorem remainder_norm_ne_half (x : orthogonalPart Q a) :
    Q (x : A) ≠ integerClass (1/2) := by
  intro hx
  let t : cyclicPart a := ⟨(2 : ℤ) • a, Submodule.mem_span_singleton.mpr ⟨2, rfl⟩⟩
  have hzero : Q ((t : A) + (x : A)) = 0 := by
    rw [orthogonal_norm_add, hx]
    change Q ((2 : ℤ) • a) + integerClass (1/2) = 0
    rw [nonzero_double_norm Q h4 ha a ha2]
    exact half_add_half
  have ht : (t : A) = -(x : A) := eq_neg_of_add_eq_zero_left (ha _ hzero)
  have ho : (t : A) ∈ orthogonalPart Q a := by
    rw [ht]
    exact (orthogonalPart Q a).neg_mem x.property
  exact ha2 ((Submodule.disjoint_def.mp (cyclic_disjoint Q h4 ha a ha2))
    t.val t.property ho)

include h4 ha ha2 in
theorem remainder_generator_norm (x : orthogonalPart Q a) (hx : x ≠ 0) :
    ∃ c : Fin 2, Q (x : A) = integerClass ((2*(c.val : ℚ)+1)/4) := by
  apply nonzero_four_torsion_values
  · apply twice_exponent_kills_value Q 2
    exact congrArg Subtype.val (orthogonal_exponent_two Q h4 ha a ha2 x)
  · intro h
    exact hx (Subtype.ext (ha _ h))
  · exact remainder_norm_ne_half Q h4 ha a ha2 x

end IntegralLattices.CyclicNormValues
