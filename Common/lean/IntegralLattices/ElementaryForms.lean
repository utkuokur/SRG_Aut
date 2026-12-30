import IntegralLattices.CyclicRemainder

/-!
# Anisotropic quadratic modules killed by 2: one step of the classification

`Q : A → ℚ/ℤ` is a quadratic module in which every element is killed by 2 (`Q` is half the norm
modulo `1`); its values are `0`, `1/2`, `1/4`, `3/4` (`value_cases`).

* If some `a` has norm `1/4` or `3/4`, then `A` is the orthogonal sum of `{0, a}` and the complement
  of `a`, and `Q` is `binaryNorm c` plus the form on the complement (`quarter_model`).
* Otherwise all values are `0` or `1/2`, and if the pairing is nondegenerate, `A` is zero or the
  plane `ℤ/2 × ℤ/2` with the form `planeNorm` (`half_valued_nondegenerate_models`).

`elementary_step` is the two cases together, for an anisotropic form with nondegenerate pairing.
-/

namespace IntegralLattices.ElementaryForms

open DiscriminantNorm PrimarySplit Doubling TwoTorsion CyclicArithmetic CyclicSplit CyclicRemainder

/-! ### Exact Q/Z arithmetic for quarter and half classes -/

/-- The four-torsion of Q/Z: zero, one half, or an odd quarter. -/
theorem four_torsion_cases (z : ModZ) (h4 : (4 : ℤ) • z = 0) :
    z = 0 ∨ z = integerClass (1/2) ∨
      ∃ c : Fin 2, z = integerClass ((2*(c.val : ℚ)+1)/4) := by
  obtain ⟨k, hk⟩ := torsion_representative 4 (by omega) z h4
  fin_cases k
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (Or.inr ⟨0, by simpa using hk⟩)
  · exact Or.inr (Or.inl (by norm_num at hk; exact hk))
  · exact Or.inr (Or.inr ⟨1, by norm_num at hk ⊢; exact hk⟩)

/-- Doubling an odd quarter gives one half; this is why the polar
self-pairing of a quarter-valued vector is nonzero. -/
theorem quarter_double (c : Fin 2) :
    (2 : ℤ) • integerClass ((2*(c.val : ℚ)+1)/4) = integerClass (1/2) := by
  rw [← map_smul]
  apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
  apply Submodule.mem_one.mpr
  refine ⟨c.val, ?_⟩
  change ((c.val : ℤ) : ℚ) = (2 : ℤ) • ((2*(c.val : ℚ)+1)/4) - 1/2
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem quarter_ne_zero (c : Fin 2) : integerClass ((2*(c.val : ℚ)+1)/4) ≠ 0 := by
  intro h
  have hd := quarter_double c
  rw [h, zsmul_zero] at hd
  exact halfClass_nonzero hd.symm

theorem half_annihilator (k : ℤ) (hk : k • integerClass (1/2) = 0) : ∃ m : ℤ, k = 2*m := by
  rw [← map_smul, integerClass_zero_iff] at hk
  obtain ⟨m, hm⟩ := hk
  change (k : ℚ)*(1/2) = (m : ℚ) at hm
  refine ⟨m, ?_⟩
  have he : (k : ℚ) = 2*(m : ℚ) := by linarith
  exact_mod_cast he

theorem three_halves_eq_half : integerClass (3/2) = integerClass (1/2) := by
  apply (Submodule.Quotient.eq (1 : Submodule ℤ ℚ)).mpr
  apply Submodule.mem_one.mpr
  refine ⟨1, ?_⟩
  change ((1 : ℤ) : ℚ) = 3/2 - 1/2
  norm_num

/-! ### Binary coordinates on a two-torsion generator -/

section Binary
variable {A : Type*} [AddCommGroup A]

def binaryHom (b : A) (hb : (2 : ℤ) • b = 0) : ZMod 2 →+ A :=
  ZMod.lift 2 ⟨zmultiplesHom A b, hb⟩

theorem binaryHom_intCast (b : A) (hb : (2 : ℤ) • b = 0) (k : ℤ) :
    binaryHom b hb (k : ZMod 2) = k • b := by
  rw [binaryHom, ZMod.lift_coe]
  rfl

theorem binaryHom_val (b : A) (hb : (2 : ℤ) • b = 0) (x : ZMod 2) :
    binaryHom b hb x = (x.val : ℤ) • b := by
  have hx : ((x.val : ℤ) : ZMod 2) = x := by simp
  calc binaryHom b hb x = binaryHom b hb ((x.val : ℤ) : ZMod 2) :=
         congrArg (binaryHom b hb) hx.symm
       _ = (x.val : ℤ) • b := binaryHom_intCast b hb x.val

theorem binaryHom_injective (b : A) (hb : (2 : ℤ) • b = 0) (hb0 : b ≠ 0) :
    Function.Injective (binaryHom b hb) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [binaryHom_val] at hx
  fin_cases x
  · rfl
  · change (1 : ℤ) • b = 0 at hx
    rw [one_zsmul] at hx
    exact False.elim (hb0 hx)

theorem binaryHom_surjective (b : A) (hb : (2 : ℤ) • b = 0)
    (hcover : ∀ x : A, x = 0 ∨ x = b) : Function.Surjective (binaryHom b hb) := by
  intro x
  rcases hcover x with hx | hx
  · refine ⟨0, ?_⟩
    rw [binaryHom_val, hx]
    change (0 : ℤ) • b = 0
    rw [zero_zsmul]
  · refine ⟨1, ?_⟩
    rw [binaryHom_val, hx]
    change (1 : ℤ) • b = b
    rw [one_zsmul]

def planeHom (a b : A) (ha2 : (2 : ℤ) • a = 0) (hb2 : (2 : ℤ) • b = 0) :
    ZMod 2 × ZMod 2 →+ A :=
  (binaryHom a ha2).coprod (binaryHom b hb2)

theorem planeHom_apply (a b : A) (ha2 : (2 : ℤ) • a = 0) (hb2 : (2 : ℤ) • b = 0)
    (x : ZMod 2 × ZMod 2) :
    planeHom a b ha2 hb2 x = (x.1.val : ℤ) • a + (x.2.val : ℤ) • b := by
  rw [planeHom, AddMonoidHom.coprod_apply, binaryHom_val, binaryHom_val]

theorem planeHom_injective (a b : A) (ha2 : (2 : ℤ) • a = 0) (hb2 : (2 : ℤ) • b = 0)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a) :
    Function.Injective (planeHom a b ha2 hb2) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨i, j⟩ hx
  rw [planeHom_apply] at hx
  fin_cases i <;> fin_cases j
  · rfl
  · change (0 : ℤ) • a + (1 : ℤ) • b = 0 at hx
    rw [zero_zsmul, one_zsmul, zero_add] at hx
    exact False.elim (hb0 hx)
  · change (1 : ℤ) • a + (0 : ℤ) • b = 0 at hx
    rw [one_zsmul, zero_zsmul, add_zero] at hx
    exact False.elim (ha0 hx)
  · change (1 : ℤ) • a + (1 : ℤ) • b = 0 at hx
    rw [one_zsmul, one_zsmul] at hx
    have hab : a = b := by
      rw [← neg_eq_self_of_two b hb2]
      exact eq_neg_of_add_eq_zero_left hx
    exact False.elim (hba hab.symm)

theorem planeHom_surjective (a b : A) (ha2 : (2 : ℤ) • a = 0) (hb2 : (2 : ℤ) • b = 0)
    (hcover : ∀ x : A, x = 0 ∨ x = a ∨ x = b ∨ x = a+b) :
    Function.Surjective (planeHom a b ha2 hb2) := by
  intro x
  rcases hcover x with hx | hx | hx | hx
  · refine ⟨(0, 0), ?_⟩
    rw [planeHom_apply, hx]
    change (0 : ℤ) • a + (0 : ℤ) • b = 0
    rw [zero_zsmul, zero_zsmul, add_zero]
  · refine ⟨(1, 0), ?_⟩
    rw [planeHom_apply, hx]
    change (1 : ℤ) • a + (0 : ℤ) • b = a
    rw [one_zsmul, zero_zsmul, add_zero]
  · refine ⟨(0, 1), ?_⟩
    rw [planeHom_apply, hx]
    change (0 : ℤ) • a + (1 : ℤ) • b = b
    rw [zero_zsmul, one_zsmul, zero_add]
  · refine ⟨(1, 1), ?_⟩
    rw [planeHom_apply, hx]
    change (1 : ℤ) • a + (1 : ℤ) • b = a+b
    rw [one_zsmul, one_zsmul]

end Binary

/-! ### Elementary-two quadratic modules -/

section Elementary
variable {A : Type*} [AddCommGroup A] (Q : QuadraticMap ℤ A ModZ)
    (h2 : ∀ x : A, (2 : ℤ) • x = 0)

include h2 in
/-- Values are killed by four: this is `Q(2x)=4Q(x)`, not `2Q(x)`. -/
theorem value_four_torsion (x : A) : (4 : ℤ) • Q x = 0 := by
  have h := twice_exponent_kills_value Q 2 x (h2 x)
  rwa [show (2*2 : ℤ) = 4 by norm_num] at h

include h2 in
theorem pairing_two_torsion (x y : A) : (2 : ℤ) • Q.polarBilin x y = 0 := by
  rw [← map_smul, h2]
  simp

include h2 in
theorem pairing_values (x y : A) :
    Q.polarBilin x y = 0 ∨ Q.polarBilin x y = integerClass (1/2) :=
  modZ_two_torsion _ (pairing_two_torsion Q h2 x y)

/-- The self-pairing is twice the half-norm, not the half-norm. -/
theorem self_pairing (x : A) : Q.polarBilin x x = (2 : ℤ) • Q x := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, two_zsmul]

include h2 in
theorem value_cases (x : A) :
    Q x = 0 ∨ Q x = integerClass (1/2) ∨
      ∃ c : Fin 2, Q x = integerClass ((2*(c.val : ℚ)+1)/4) :=
  four_torsion_cases _ (value_four_torsion Q h2 x)

include h2 in
theorem values_half_of_no_quarter
    (hq : ¬ ∃ (a : A) (c : Fin 2), Q a = integerClass ((2*(c.val : ℚ)+1)/4)) (x : A) :
    Q x = 0 ∨ Q x = integerClass (1/2) := by
  rcases value_cases Q h2 x with h | h | ⟨c, hc⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hq ⟨x, c, hc⟩)

/-! ### Splitting off a quarter-valued direction -/

section QuarterSplit
variable (a : A) (c : Fin 2) (hc : Q a = integerClass ((2*(c.val : ℚ)+1)/4))

include hc in
theorem quarter_self_pairing : Q.polarBilin a a = integerClass (1/2) := by
  rw [self_pairing, hc, quarter_double]

include hc in
theorem quarter_generator_ne_zero : a ≠ 0 := by
  intro h
  rw [h, map_zero] at hc
  exact quarter_ne_zero c hc.symm

include h2 hc in
theorem quarter_disjoint : Disjoint (cyclicPart a) (orthogonalPart Q a) := by
  rw [Submodule.disjoint_def]
  intro x hx ho
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hk : k • integerClass (1/2) = 0 := by
    rw [← quarter_self_pairing Q a c hc, ← cyclic_pairing]
    exact ho
  obtain ⟨m, rfl⟩ := half_annihilator k hk
  rw [mul_comm, mul_smul, h2, smul_zero]

include h2 hc in
theorem quarter_sup : cyclicPart a ⊔ orthogonalPart Q a = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  apply Submodule.mem_sup.mpr
  rcases pairing_values Q h2 x a with hx | hx
  · exact ⟨0, (cyclicPart a).zero_mem, x, hx, zero_add x⟩
  · refine ⟨a, Submodule.mem_span_singleton_self a, x - a, ?_, by abel⟩
    change Q.polarBilin (x - a) a = 0
    rw [map_sub, LinearMap.sub_apply, hx, quarter_self_pairing Q a c hc, sub_self]

include h2 hc in
theorem quarter_isCompl : IsCompl (cyclicPart a) (orthogonalPart Q a) :=
  ⟨quarter_disjoint Q h2 a c hc, codisjoint_iff.mpr (quarter_sup Q h2 a c hc)⟩

/-- The forward map is addition; the inverse exists because the two
submodules were proved complementary, not by a classification premise. -/
noncomputable def quarterEquiv : (cyclicPart a × orthogonalPart Q a) ≃ₗ[ℤ] A :=
  Submodule.prodEquivOfIsCompl _ _ (quarter_isCompl Q h2 a c hc)

theorem quarterEquiv_norm (x : cyclicPart a × orthogonalPart Q a) :
    Q (quarterEquiv Q h2 a c hc x) = Q (x.1 : A) + Q (x.2 : A) :=
  orthogonal_norm_add Q a x.1 x.2

include h2 in
theorem quarter_remainder_exponent_two (x : orthogonalPart Q a) : (2 : ℤ) • x = 0 :=
  Subtype.ext (h2 x.val)

include h2 hc in
/-- Nondegeneracy descends to the orthogonal remainder: a remainder vector
orthogonal to the remainder is orthogonal to `a` as well, hence to everything. -/
theorem quarter_remainder_nondegenerate (hnd : Q.polarBilin.Nondegenerate) :
    (remainderQuadratic Q a).polarBilin.Nondegenerate := by
  have hleft : (remainderQuadratic Q a).polarBilin.SeparatingLeft := by
    intro y hy
    apply Subtype.ext
    apply hnd.1 y.val
    intro x
    have hx : x ∈ cyclicPart a ⊔ orthogonalPart Q a := by
      rw [quarter_sup Q h2 a c hc]
      exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have hu0 : Q.polarBilin y.val u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      exact cyclic_orthogonal Q a ⟨u, hu⟩ y
    have hv0 := hy ⟨v, hv⟩
    change Q.polarBilin y.val v = 0 at hv0
    rw [map_add, hu0, hv0, add_zero]
  refine ⟨hleft, ?_⟩
  intro x hx
  apply hleft x
  intro y
  change QuadraticMap.polar (remainderQuadratic Q a) x y = 0
  rw [QuadraticMap.polar_comm]
  exact hx y

/-- The cyclic factor in binary coordinates. -/
def quarterHom : ZMod 2 →+ cyclicPart a :=
  binaryHom ⟨a, Submodule.mem_span_singleton_self a⟩ (Subtype.ext (h2 a))

theorem quarterHom_apply (x : ZMod 2) : (quarterHom h2 a x : A) = (x.val : ℤ) • a := by
  rw [quarterHom, binaryHom_val]
  rfl

theorem quarterHom_intCast (k : ℤ) : (quarterHom h2 a (k : ZMod 2) : A) = k • a := by
  rw [quarterHom, binaryHom_intCast]
  rfl

include hc in
theorem quarterHom_injective : Function.Injective (quarterHom h2 a) :=
  binaryHom_injective _ _ (fun h =>
    quarter_generator_ne_zero Q a c hc (congrArg Subtype.val h))

include h2 in
theorem quarterHom_surjective : Function.Surjective (quarterHom h2 a) := by
  intro x
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp x.property
  refine ⟨(k : ZMod 2), Subtype.ext ?_⟩
  rw [quarterHom_intCast]
  exact hk

noncomputable def quarterCoordinates : ZMod 2 ≃ₗ[ℤ] cyclicPart a :=
  (AddEquiv.ofBijective (quarterHom h2 a)
    ⟨quarterHom_injective Q h2 a c hc, quarterHom_surjective h2 a⟩).toIntLinearEquiv

theorem quarterCoordinates_apply (x : ZMod 2) :
    (quarterCoordinates Q h2 a c hc x : A) = (x.val : ℤ) • a :=
  quarterHom_apply h2 a x

/-- The model half-norm on `Z/2` with generator value `(2c+1)/4`. -/
def binaryNorm (c : Fin 2) (x : ZMod 2) : ModZ :=
  integerClass (((2*(c.val : ℚ)+1)*(x.val : ℚ)^2)/4)

theorem quarterCoordinates_norm (x : ZMod 2) :
    Q (quarterCoordinates Q h2 a c hc x : A) = binaryNorm c x := by
  rw [quarterCoordinates_apply, Q.map_smul, hc, ← map_smul]
  unfold binaryNorm
  congr 1
  change (((x.val : ℤ)*(x.val : ℤ) : ℤ) : ℚ)*((2*(c.val : ℚ)+1)/4) =
    ((2*(c.val : ℚ)+1)*(x.val : ℚ)^2)/4
  push_cast
  ring

include h2 hc in
theorem quarter_cyclic_card : Nat.card (cyclicPart a) = 2 := by
  rw [← Nat.card_congr (quarterCoordinates Q h2 a c hc).toEquiv, Nat.card_zmod]

include h2 hc in
/-- The remainder has exactly half the elements; `Nat.card` is a size
only once finiteness is known. -/
theorem quarter_remainder_card : Nat.card A = 2 * Nat.card (orthogonalPart Q a) := by
  rw [← Nat.card_congr (quarterEquiv Q h2 a c hc).toEquiv, Nat.card_prod,
    quarter_cyclic_card Q h2 a c hc]

include h2 hc in
/-- The quarter branch as an explicit norm-preserving model: binary
coordinates on the cyclic factor times the orthogonal remainder. -/
theorem quarter_model :
    ∃ e : (ZMod 2 × orthogonalPart Q a) ≃ₗ[ℤ] A,
      ∀ x, Q (e x) = binaryNorm c x.1 + remainderQuadratic Q a x.2 := by
  refine ⟨((quarterCoordinates Q h2 a c hc).prodCongr (LinearEquiv.refl ℤ _)).trans
    (quarterEquiv Q h2 a c hc), fun x => ?_⟩
  change Q (quarterEquiv Q h2 a c hc (quarterCoordinates Q h2 a c hc x.1, x.2)) = _
  rw [quarterEquiv_norm, quarterCoordinates_norm]
  rfl

end QuarterSplit

/-! ### The half-valued branch -/

section HalfValued
variable (ha : Q.Anisotropic) (hv : ∀ x : A, Q x = 0 ∨ Q x = integerClass (1/2))

include hv in
/-- Every half-valued vector is in the radical of its own pairing; this is
why a two-element half-valued group is degenerate. -/
theorem half_valued_self_pairing (x : A) : Q.polarBilin x x = 0 := by
  rw [self_pairing]
  rcases hv x with h | h <;> rw [h]
  · exact zsmul_zero 2
  · rw [two_zsmul]
    exact half_add_half

include ha h2 hv in
/-- Two distinct nonzero vectors already cover a half-valued anisotropic
group; this is the explicit form of the four-element cover. -/
theorem half_valued_cover_of_pair (a b : A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (x : A) : x = 0 ∨ x = a ∨ x = b ∨ x = a+b := by
  by_cases hx0 : x=0
  · exact Or.inl hx0
  by_cases hxa : x=a
  · exact Or.inr (Or.inl hxa)
  by_cases hxb : x=b
  · exact Or.inr (Or.inr (Or.inl hxb))
  by_cases hxab : x=a+b
  · exact Or.inr (Or.inr (Or.inr hxab))
  have hbx0 : b+x ≠ 0 := fun h => hxb ((add_eq_zero_iff_eq_of_two h2 b x).mp h).symm
  have habx : a ≠ b+x := by
    intro h
    apply hxab
    calc x = b+(b+x) := by
           rw [← add_assoc, (add_eq_zero_iff_eq_of_two h2 b b).mpr rfl, zero_add]
         _ = a+b := by rw [← h, add_comm]
  have hp := half_pairing Q ha h2 hv a (b+x) ha0 hbx0 habx
  rw [map_add, half_pairing Q ha h2 hv a b ha0 hb0 (Ne.symm hba),
    half_pairing Q ha h2 hv a x ha0 hx0 (Ne.symm hxa), half_add_half] at hp
  exact False.elim (halfClass_nonzero hp.symm)

/-- The anisotropic plane: `(x^2+xy+y^2)/2` on `Z/2 x Z/2`, all three
nonzero values one half. -/
def planeNorm (x : ZMod 2 × ZMod 2) : ModZ :=
  integerClass (((x.1.val : ℚ)^2 + (x.1.val : ℚ)*(x.2.val : ℚ) + (x.2.val : ℚ)^2)/2)

theorem planeNorm_zero : planeNorm (0, 0) = 0 := by
  unfold planeNorm
  change integerClass ((((0 : ℕ) : ℚ)^2 + ((0 : ℕ) : ℚ)*((0 : ℕ) : ℚ) + ((0 : ℕ) : ℚ)^2)/2) = 0
  norm_num

theorem planeNorm_left : planeNorm (1, 0) = integerClass (1/2) := by
  unfold planeNorm
  change integerClass ((((1 : ℕ) : ℚ)^2 + ((1 : ℕ) : ℚ)*((0 : ℕ) : ℚ) + ((0 : ℕ) : ℚ)^2)/2) = _
  norm_num

theorem planeNorm_right : planeNorm (0, 1) = integerClass (1/2) := by
  unfold planeNorm
  change integerClass ((((0 : ℕ) : ℚ)^2 + ((0 : ℕ) : ℚ)*((1 : ℕ) : ℚ) + ((1 : ℕ) : ℚ)^2)/2) = _
  norm_num

theorem planeNorm_diag : planeNorm (1, 1) = integerClass (1/2) := by
  unfold planeNorm
  change integerClass ((((1 : ℕ) : ℚ)^2 + ((1 : ℕ) : ℚ)*((1 : ℕ) : ℚ) + ((1 : ℕ) : ℚ)^2)/2) = _
  rw [← three_halves_eq_half]
  norm_num

noncomputable def planeCoordinates (a b : A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (hcover : ∀ x : A, x = 0 ∨ x = a ∨ x = b ∨ x = a+b) : (ZMod 2 × ZMod 2) ≃ₗ[ℤ] A :=
  (AddEquiv.ofBijective (planeHom a b (h2 a) (h2 b))
    ⟨planeHom_injective a b (h2 a) (h2 b) ha0 hb0 hba,
      planeHom_surjective a b (h2 a) (h2 b) hcover⟩).toIntLinearEquiv

theorem planeCoordinates_apply (a b : A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (hcover : ∀ x : A, x = 0 ∨ x = a ∨ x = b ∨ x = a+b) (x : ZMod 2 × ZMod 2) :
    planeCoordinates h2 a b ha0 hb0 hba hcover x = (x.1.val : ℤ) • a + (x.2.val : ℤ) • b :=
  planeHom_apply a b (h2 a) (h2 b) x

include ha hv in
theorem planeCoordinates_norm (a b : A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (hcover : ∀ x : A, x = 0 ∨ x = a ∨ x = b ∨ x = a+b) (x : ZMod 2 × ZMod 2) :
    Q (planeCoordinates h2 a b ha0 hb0 hba hcover x) = planeNorm x := by
  rw [planeCoordinates_apply]
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j
  · change Q ((0 : ℤ) • a + (0 : ℤ) • b) = planeNorm (0, 0)
    rw [zero_zsmul, zero_zsmul, add_zero, map_zero, planeNorm_zero]
  · change Q ((0 : ℤ) • a + (1 : ℤ) • b) = planeNorm (0, 1)
    rw [zero_zsmul, one_zsmul, zero_add, planeNorm_right, half_norm_of_ne_zero Q ha hv b hb0]
  · change Q ((1 : ℤ) • a + (0 : ℤ) • b) = planeNorm (1, 0)
    rw [one_zsmul, zero_zsmul, add_zero, planeNorm_left, half_norm_of_ne_zero Q ha hv a ha0]
  · change Q ((1 : ℤ) • a + (1 : ℤ) • b) = planeNorm (1, 1)
    rw [one_zsmul, one_zsmul, planeNorm_diag]
    apply half_norm_of_ne_zero Q ha hv
    intro h
    exact hba ((add_eq_zero_iff_eq_of_two h2 a b).mp h).symm

include h2 ha hv in
/-- With a nondegenerate pairing, the half-valued branch is trivial or the
anisotropic plane; the second vector is produced by nondegeneracy, not by
a cardinality assumption. -/
theorem half_valued_nondegenerate_models (hnd : Q.polarBilin.Nondegenerate) :
    (∀ x : A, x = 0) ∨ ∃ e : (ZMod 2 × ZMod 2) ≃ₗ[ℤ] A, ∀ x, Q (e x) = planeNorm x := by
  classical
  by_cases hex : ∃ a : A, a ≠ 0
  · obtain ⟨a, ha0⟩ := hex
    have hb : ∃ b : A, Q.polarBilin a b ≠ 0 := by
      by_contra h
      apply ha0
      apply hnd.1 a
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    obtain ⟨b, hab⟩ := hb
    have hb0 : b ≠ 0 := by
      intro h
      apply hab
      rw [h, map_zero]
    have hba : b ≠ a := by
      intro h
      apply hab
      rw [h]
      exact half_valued_self_pairing Q hv a
    exact Or.inr ⟨planeCoordinates h2 a b ha0 hb0 hba
      (half_valued_cover_of_pair Q h2 ha hv a b ha0 hb0 hba),
      planeCoordinates_norm Q h2 ha hv a b ha0 hb0 hba _⟩
  · left
    intro x
    by_contra hx
    exact hex ⟨x, hx⟩

end HalfValued

include h2 in
/-- One step of the elementary-two classification: either a quarter-valued
direction splits off with an explicit binary model and a smaller remainder
of the same kind, or the module is trivial or the anisotropic plane. -/
theorem elementary_step (ha : Q.Anisotropic) (hnd : Q.polarBilin.Nondegenerate) :
    (∃ (a : A) (c : Fin 2), Q a = integerClass ((2*(c.val : ℚ)+1)/4) ∧
      (∀ x : orthogonalPart Q a, (2 : ℤ) • x = 0) ∧
      (remainderQuadratic Q a).Anisotropic ∧
      (remainderQuadratic Q a).polarBilin.Nondegenerate ∧
      ∃ e : (ZMod 2 × orthogonalPart Q a) ≃ₗ[ℤ] A,
        ∀ x, Q (e x) = binaryNorm c x.1 + remainderQuadratic Q a x.2) ∨
    (∀ x : A, x = 0) ∨
    (∃ e : (ZMod 2 × ZMod 2) ≃ₗ[ℤ] A, ∀ x, Q (e x) = planeNorm x) := by
  classical
  by_cases hq : ∃ (a : A) (c : Fin 2), Q a = integerClass ((2*(c.val : ℚ)+1)/4)
  · obtain ⟨a, c, hc⟩ := hq
    exact Or.inl ⟨a, c, hc, quarter_remainder_exponent_two Q h2 a, remainder_anisotropic Q ha a,
      quarter_remainder_nondegenerate Q h2 a c hc hnd, quarter_model Q h2 a c hc⟩
  · exact Or.inr (half_valued_nondegenerate_models Q h2 ha
      (values_half_of_no_quarter Q h2 hq) hnd)

end Elementary

end IntegralLattices.ElementaryForms
