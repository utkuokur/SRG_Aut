import IntegralLattices.Milgram
import SRG88O5O11.FivePlane
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic.NormNum.Prime

/-!
# A maximal even `ζ`-stable lattice of rank 24 with a 3-group as discriminant is unimodular

Setting (`Hyp`): `E` a rational space with a symmetric form `B`, `ζ` an isometry with `ζ⁵ = 1` and
`1 + ζ + ⋯ + ζ⁴ = 0`, `N` an even integral `ζ`-stable lattice with `9 N^# ⊆ N`, maximal in the
sense that every `x ∈ N^#` with `B(x, x) ∈ 2ℤ` and `B(x, ζx), B(x, ζ²x) ∈ ℤ` lies in `N` (for such
an `x` the `ℤ[ζ]`-span of `x` and `N` is an even `ζ`-stable overlattice).

* `three_mem`: `3 N^# ⊆ N` (maximality applied to `3x`), so `D = N^#/N` is an `F₃`-space;
* `exists_common_zero` (Chevalley–Warning, Mathlib): three `F₃`-valued quadratic forms in more than
  6 variables have a common non-trivial zero; with the forms `B(x, ζ^j x)`, `j = 0, 1, 2`, maximality
  gives `|D| ≤ 3⁶`;
* `ζ` acts on `D ∖ 0` with `ζ⁵ = 1` and without fixed points (`5x = −Σ_{j ≥ 1} (ζ^j x − x)`), so the
  numbers of non-zero `x` with `q(x) = 0, 1/3, 2/3` are divisible by 5;
* Milgram (`IntegralLattices.milgram`, rank 24): `a + bω + cω² = +√|D|`, hence `b = c`, `a − b = √|D|`;
* `arith`: with `|D| = 3^k`, `k ≤ 6`, only `k = 0` remains.  **`N^# = N`** (`dual_le`).
-/

namespace SRG88O5O11.ZetaMax

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.DiscriminantGroup IntegralLattices.EvenExtension
  IntegralLattices.GaussCharacter IntegralLattices.DiscriminantNorm
  IntegralLattices.DiscriminantQuadratic IntegralLattices.EvenLatticeGaussTransfer
  IntegralLattices.CyclicModels IntegralLattices.QuadraticGaussReduction

/-! ### Thirds in `ℚ/ℤ` -/

theorem three_smul_thirdGen : ((3 : ℕ) : ℤ) • integerClass (1 / 3 : ℚ) = 0 := by
  rw [← map_zsmul]
  apply (integerClass_zero_iff _).mpr
  exact ⟨1, by norm_num⟩

/-- `k ↦ k/3`, from `ℤ/3` to `ℚ/ℤ`. -/
def third : ZMod 3 →+ ModZ := generatorHom 3 (integerClass (1 / 3 : ℚ)) three_smul_thirdGen

theorem third_intCast (n : ℤ) : third (n : ZMod 3) = integerClass ((n : ℚ) / 3) := by
  rw [third, generatorHom_intCast, ← map_zsmul, zsmul_eq_mul]
  congr 1
  ring

theorem third_eq_zero (k : ZMod 3) : third k = 0 ↔ k = 0 := by
  constructor
  · intro h
    have hk : ((k.val : ℤ) : ZMod 3) = k := by simp
    rw [← hk, third_intCast] at h
    obtain ⟨n, hn⟩ := (integerClass_zero_iff _).mp h
    have h3 : (k.val : ℤ) = 3 * n := by
      have : ((k.val : ℤ) : ℚ) = 3 * n := by linarith [hn]
      exact_mod_cast this
    have hlt := ZMod.val_lt k
    have h0 : k.val = 0 := by omega
    exact (ZMod.val_eq_zero k).mp h0
  · rintro rfl
    exact map_zero third

theorem third_injective : Function.Injective third := by
  apply (injective_iff_map_eq_zero third).mpr
  intro k hk
  exact (third_eq_zero k).mp hk

theorem exists_third (r : ModZ) (h : (3 : ℤ) • r = 0) : ∃ k : ZMod 3, r = third k := by
  obtain ⟨q, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective r
  change (3 : ℤ) • integerClass q = 0 at h
  rw [← map_zsmul] at h
  obtain ⟨n, hn⟩ := (integerClass_zero_iff _).mp h
  rw [zsmul_eq_mul] at hn
  push_cast at hn
  refine ⟨(n : ZMod 3), ?_⟩
  rw [third_intCast]
  change integerClass q = _
  congr 1
  linarith

theorem nsmul_third (n : ℕ) (k : ZMod 3) : n • third k = third ((n : ZMod 3) * k) := by
  rw [← map_nsmul, nsmul_eq_mul]

/-! ### Chevalley–Warning on an elementary abelian 3-group -/

/-- **Three `ℚ/ℤ`-valued bilinear forms on an `F₃`-space of dimension `> 6` have a common
non-trivial isotropic vector** (Chevalley–Warning). -/
theorem exists_common_zero {D : Type*} [AddCommGroup D] [Fintype D]
    (h3 : ∀ x : D, (3 : ℕ) • x = 0) (P : Fin 3 → D →ₗ[ℤ] D →ₗ[ℤ] ModZ)
    (hcard : 3 ^ 6 < Fintype.card D) : ∃ d : D, d ≠ 0 ∧ ∀ j, P j d d = 0 := by
  classical
  let : Module (ZMod 3) D := AddCommGroup.zmodModule h3
  have hsmul : ∀ (c : ZMod 3) (x : D), c • x = c.val • x := fun _ _ => rfl
  have : Module.Finite (ZMod 3) D := Module.Finite.of_finite
  set k := Module.finrank (ZMod 3) D with hkdef
  have hcardk : Fintype.card D = 3 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hk : 6 < k := by
    rw [hcardk] at hcard
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hcard
  let b := Module.finBasis (ZMod 3) D
  have hn : ∀ j (n : ℕ) (x y : D), P j (n • x) y = n • P j x y := by
    intro j n x y
    show (P j).flip y (n • x) = n • (P j).flip y x
    exact map_nsmul _ n x
  have hP3 : ∀ j x y, (3 : ℤ) • P j x y = 0 := by
    intro j x y
    have : P j ((3 : ℕ) • x) y = 0 := by rw [h3 x, map_zero, LinearMap.zero_apply]
    rw [hn] at this
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul]
    exact this
  have hγ : ∀ j i i', ∃ g : ZMod 3, P j (b i) (b i') = third g :=
    fun j i i' => exists_third _ (hP3 j _ _)
  choose γ hγ using hγ
  let f : Fin 3 → MvPolynomial (Fin k) (ZMod 3) := fun j =>
    ∑ i, ∑ i', MvPolynomial.C (γ j i i') * MvPolynomial.X i * MvPolynomial.X i'
  have hdeg : ∀ j, (f j).totalDegree ≤ 2 := by
    intro j
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i' _
    calc (MvPolynomial.C (γ j i i') * MvPolynomial.X i * MvPolynomial.X i').totalDegree
        ≤ (MvPolynomial.C (γ j i i') * MvPolynomial.X i).totalDegree +
            (MvPolynomial.X (R := ZMod 3) i').totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (γ j i i')).totalDegree + (MvPolynomial.X (R := ZMod 3) i).totalDegree) +
            (MvPolynomial.X (R := ZMod 3) i').totalDegree := by
          gcongr
          exact MvPolynomial.totalDegree_mul _ _
      _ = 2 := by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  have hsum : (∑ j, (f j).totalDegree) < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    calc ∑ j, (f j).totalDegree ≤ ∑ _j : Fin 3, 2 := Finset.sum_le_sum fun j _ => hdeg j
      _ = 6 := by simp
      _ < k := hk
  have hcw : 3 ∣ Fintype.card {x : Fin k → ZMod 3 // ∀ j, MvPolynomial.eval x (f j) = 0} := by
    convert char_dvd_card_solutions_of_fintype_sum_lt 3 hsum
  have hex : ∃ v : Fin k → ZMod 3, v ≠ 0 ∧ ∀ j, MvPolynomial.eval v (f j) = 0 := by
    by_contra hne
    push Not at hne
    have hone : Fintype.card {x : Fin k → ZMod 3 // ∀ j, MvPolynomial.eval x (f j) = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, fun j => ?_⟩, fun x => ?_⟩
      · simp [f]
      · apply Subtype.ext
        by_contra hx
        obtain ⟨j, hj⟩ := hne x.1 hx
        exact hj (x.2 j)
    rw [hone] at hcw
    norm_num at hcw
  obtain ⟨v, hv0, hv⟩ := hex
  refine ⟨b.equivFun.symm v, ?_, fun j => ?_⟩
  · intro h
    apply hv0
    have := congrArg b.equivFun h
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    exact this
  · have key : P j (b.equivFun.symm v) (b.equivFun.symm v) = third (MvPolynomial.eval v (f j)) := by
      rw [Module.Basis.equivFun_symm_apply]
      simp only [f, map_sum, LinearMap.coe_sum, Finset.sum_apply, MvPolynomial.eval_C,
        MvPolynomial.eval_X, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [hsmul, hsmul, hn, map_nsmul, hγ, nsmul_third, nsmul_third,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      congr 1
      ring
    rw [key, hv j, map_zero]

/-! ### Arithmetic -/

theorem arith (a b k : ℕ) (hk : k ≤ 6) (hsum : a + 1 + 2 * b = 3 ^ k)
    (hsq : ((a : ℤ) + 1 - b) ^ 2 = 3 ^ k) (hle : b ≤ a + 1) (ha : 5 ∣ a) (hb : 5 ∣ b) : k = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + b = a + 1 := ⟨a + 1 - b, by omega⟩
  have hs' : ((a : ℤ) + 1 - b) = s := by omega
  rw [hs'] at hsq
  have hsq' : s * s = 3 ^ k := by exact_mod_cast (sq (s : ℤ)) ▸ hsq
  have hn : 3 ^ k = 1 ∨ 3 ^ k = 3 ∨ 3 ^ k = 9 ∨ 3 ^ k = 27 ∨ 3 ^ k = 81 ∨ 3 ^ k = 243 ∨
      3 ^ k = 729 := by
    interval_cases k <;> simp
  have hs27 : s ≤ 27 := by
    have : s * s ≤ 729 := by rw [hsq']; rcases hn with h | h | h | h | h | h | h <;> omega
    nlinarith
  by_contra hk0
  have hk1 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  interval_cases s <;> omega

/-! ### The cube roots of unity -/

theorem eq_of_cube_root (a b c : ℕ) (r : ℝ) (ω : ℂ) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1)
    (h : (a : ℂ) + b * ω + c * ω ^ 2 = r) : b = c ∧ (a : ℝ) - b = r := by
  have hω2 : ω ^ 2 = -1 - ω := by
    have h0 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) h1
    · linear_combination h0
  rw [hω2] at h
  by_cases hbc : b = c
  · subst hbc
    refine ⟨rfl, ?_⟩
    have : (((a : ℝ) - b : ℝ) : ℂ) = r := by
      push_cast
      linear_combination h
    exact_mod_cast this
  · exfalso
    have hne : ((b : ℂ) - c) ≠ 0 := by
      intro h0
      apply hbc
      exact_mod_cast sub_eq_zero.mp h0
    set x : ℝ := (r - a + c) / (b - c) with hxdef
    have hx : ω = (x : ℂ) := by
      rw [hxdef]
      push_cast
      field_simp
      linear_combination h
    have hx3 : x ^ 3 = 1 := by
      have h3' := h3
      rw [hx] at h3'
      exact_mod_cast h3'
    have hx1 : x = 1 := by
      have h0 : (x - 1) * ((x + 1 / 2) ^ 2 + 3 / 4) = 0 := by linear_combination hx3
      rcases mul_eq_zero.mp h0 with h0 | h0
      · linarith
      · nlinarith [sq_nonneg (x + 1 / 2)]
    apply h1
    rw [hx, hx1]
    simp

theorem phase_third_one_pow : phase (third 1) ^ 3 = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_third]
  have : ((3 : ℕ) : ZMod 3) * 1 = 0 := by decide
  rw [this, map_zero, AddChar.map_zero_eq_one]

theorem phase_third_one_ne : phase (third 1) ≠ 1 := by
  have e : third 1 = integerClass (((1 : ℤ) : ℚ) / ((3 : ℕ) : ℚ)) := by
    have := third_intCast 1
    rw [Int.cast_one] at this
    rw [this]
    norm_num
  rw [e, phase_fraction 3 1]
  intro h
  have h' : ZMod.stdAddChar ((1 : ℤ) : ZMod 3) = ZMod.stdAddChar (0 : ZMod 3) := by
    rw [h, AddChar.map_zero_eq_one]
  have := ZMod.injective_stdAddChar h'
  revert this
  decide

theorem phase_third_two : phase (third 2) = phase (third 1) ^ 2 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_third]
  congr 2

/-! ### The maximal `ζ`-stable lattice -/

section Main

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E)
  (N : Submodule ℤ E)

/-- The hypotheses on `(B, ζ, N)`. -/
structure Hyp : Prop where
  symm : B.IsSymm
  isom : ∀ x y, B (ζ x) (ζ y) = B x y
  five : ∀ x, ζ (ζ (ζ (ζ (ζ x)))) = x
  sum : ∀ x, x + ζ x + ζ (ζ x) + ζ (ζ (ζ x)) + ζ (ζ (ζ (ζ x))) = 0
  int : N ≤ B.dualSubmodule N
  even : EvenOn B N
  mem : ∀ x ∈ N, ζ x ∈ N
  nine : ∀ x ∈ B.dualSubmodule N, (9 : ℤ) • x ∈ N
  max : ∀ x ∈ B.dualSubmodule N, (∃ n : ℤ, B x x = 2 * n) → (∃ n : ℤ, B x (ζ x) = n) →
    (∃ n : ℤ, B x (ζ (ζ x)) = n) → x ∈ N

variable {B ζ N}

theorem symm_eq (h : Hyp B ζ N) (x : E) : ζ.symm x = ζ (ζ (ζ (ζ x))) := by
  apply ζ.injective
  rw [LinearEquiv.apply_symm_apply, h.five]

theorem symm_mem (h : Hyp B ζ N) (x : E) (hx : x ∈ N) : ζ.symm x ∈ N := by
  rw [symm_eq h]
  exact h.mem _ (h.mem _ (h.mem _ (h.mem _ hx)))

theorem dual_mem (h : Hyp B ζ N) (x : E) (hx : x ∈ B.dualSubmodule N) :
    ζ x ∈ B.dualSubmodule N := by
  intro y hy
  have e : B (ζ x) y = B x (ζ.symm y) := by
    rw [← h.isom x (ζ.symm y), LinearEquiv.apply_symm_apply]
  rw [e]
  exact hx _ (symm_mem h y hy)

/-- **`3 N^# ⊆ N`.** -/
theorem three_mem (h : Hyp B ζ N) (x : E) (hx : x ∈ B.dualSubmodule N) : (3 : ℤ) • x ∈ N := by
  have h9x := h.nine x hx
  have h9z := h.nine _ (dual_mem h x hx)
  have h9zz := h.nine _ (dual_mem h _ (dual_mem h x hx))
  have h3d : (3 : ℤ) • x ∈ B.dualSubmodule N := Submodule.smul_mem _ _ hx
  apply h.max _ h3d
  · obtain ⟨n, hn⟩ := int_of_mem_one (hx _ h9x)
    obtain ⟨m, hm⟩ := h.even _ h9x
    have e1 : B ((3 : ℤ) • x) ((3 : ℤ) • x) = 9 * B x x := by
      simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      ring
    have e2 : B x ((9 : ℤ) • x) = 9 * B x x := by
      simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]
      push_cast
      ring
    have e3 : B ((9 : ℤ) • x) ((9 : ℤ) • x) = 81 * B x x := by
      simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      ring
    have e2' : (n : ℚ) = 9 * B x x := by rw [← hn, e2]
    have hm' : 81 * B x x = 2 * m := by rw [← e3, hm]
    have hnm : (9 : ℚ) * n = 2 * m := by linarith
    have hnm' : 9 * n = 2 * m := by exact_mod_cast hnm
    obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨m - 4 * n, by omega⟩
    refine ⟨t, ?_⟩
    rw [e1, ← e2, hn, ht]
    push_cast
    ring
  · obtain ⟨n, hn⟩ := int_of_mem_one (hx _ h9z)
    refine ⟨n, ?_⟩
    rw [← hn, map_zsmul]
    simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  · obtain ⟨n, hn⟩ := int_of_mem_one (hx _ h9zz)
    refine ⟨n, ?_⟩
    rw [← hn, map_zsmul, map_zsmul]
    simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- `ζ` on `N^#`. -/
def zD (h : Hyp B ζ N) : B.dualSubmodule N →ₗ[ℤ] B.dualSubmodule N :=
  ((ζ : E →ₗ[ℚ] E).restrictScalars ℤ).restrict (fun x hx => dual_mem h x hx)

theorem zD_val (h : Hyp B ζ N) (x : B.dualSubmodule N) : (zD h x).val = ζ x.val := rfl

/-- `ζ` on `D = N^#/N`. -/
def zQ (h : Hyp B ζ N) : Disc B N →ₗ[ℤ] Disc B N :=
  (latticeInDual B N).mapQ (latticeInDual B N) (zD h) (fun _ hx => h.mem _ hx)

theorem zQ_classOf (h : Hyp B ζ N) (x : B.dualSubmodule N) :
    zQ h (classOf B N x) = classOf B N (zD h x) := rfl

theorem quad_zQ (h : Hyp B ζ N) (d : Disc B N) :
    quadratic B h.symm N h.even (zQ h d) = quadratic B h.symm N h.even d := by
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective d
  change halfNorm B h.symm N h.even (zQ h (classOf B N x)) = halfNorm B h.symm N h.even (classOf B N x)
  rw [zQ_classOf, halfNorm_classOf, halfNorm_classOf, zD_val, h.isom]

theorem zQ_five (h : Hyp B ζ N) (d : Disc B N) : (zQ h)^[5] d = d := by
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective d
  change zQ h (zQ h (zQ h (zQ h (zQ h (classOf B N x))))) = classOf B N x
  simp only [zQ_classOf]
  congr 1
  apply Subtype.ext
  simp only [zD_val]
  exact h.five _

theorem three_smul_disc (h : Hyp B ζ N) (d : Disc B N) : (3 : ℕ) • d = 0 := by
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective d
  change (3 : ℕ) • classOf B N x = 0
  rw [← map_nsmul, classOf_zero_iff]
  have := three_mem h x.val x.2
  rwa [show ((3 : ℕ) • x).val = (3 : ℤ) • x.val by
    rw [Submodule.coe_smul_of_tower]; exact (natCast_zsmul _ 3).symm]

theorem zQ_nofix (h : Hyp B ζ N) (d : Disc B N) (hd : zQ h d = d) : d = 0 := by
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective d
  change zQ h (classOf B N x) = classOf B N x at hd
  change classOf B N x = 0
  rw [zQ_classOf, classOf_eq_iff, zD_val] at hd
  rw [classOf_zero_iff]
  set y := x.val
  have u1 : ζ y - y ∈ N := hd
  have step : ∀ z, z - y ∈ N → ζ z - y ∈ N := by
    intro z hz
    have := add_mem (h.mem _ hz) u1
    rw [map_sub] at this
    convert this using 1
    abel
  have u2 := step _ u1
  have u3 := step _ u2
  have u4 := step _ u3
  have h5 : (5 : ℤ) • y ∈ N := by
    have := neg_mem (add_mem (add_mem (add_mem u1 u2) u3) u4)
    convert this using 1
    have hs := h.sum y
    rw [show (5 : ℤ) • y = y + y + y + y + y by
      rw [show (5 : ℤ) = 1 + 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, add_smul, one_smul]]
    rw [← sub_eq_zero]
    rw [← hs]
    abel
  have h3 := three_mem h y x.2
  have : y = (2 : ℤ) • ((3 : ℤ) • y) - (5 : ℤ) • y := by
    rw [smul_smul, ← sub_smul]
    norm_num
  rw [this]
  exact sub_mem (Submodule.smul_mem _ _ h3) h5

theorem zQ_ne_zero (h : Hyp B ζ N) (d : Disc B N) (hd : d ≠ 0) : zQ h d ≠ 0 := by
  intro h0
  apply hd
  rw [← zQ_five h d]
  change zQ h (zQ h (zQ h (zQ h (zQ h d)))) = 0
  rw [h0, map_zero, map_zero, map_zero, map_zero]

/-- The value of `q` as an element of `ℤ/3`. -/
theorem quad_three (h : Hyp B ζ N) (d : Disc B N) :
    (3 : ℤ) • quadratic B h.symm N h.even d = 0 := by
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective d
  change (3 : ℤ) • halfNorm B h.symm N h.even (classOf B N x) = 0
  rw [halfNorm_classOf, ← map_zsmul]
  apply (integerClass_zero_iff _).mpr
  have h3 := three_mem h x.val x.2
  obtain ⟨n, hn⟩ := int_of_mem_one (x.2 _ h3)
  obtain ⟨m, hm⟩ := h.even _ h3
  have e2 : B x.val ((3 : ℤ) • x.val) = 3 * B x.val x.val := by
    simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]
    push_cast
    ring
  have e3 : B ((3 : ℤ) • x.val) ((3 : ℤ) • x.val) = 9 * B x.val x.val := by
    simp only [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hnm : (3 : ℚ) * n = 2 * m := by rw [e3] at hm; rw [e2] at hn; linarith
  have hnm' : 3 * n = 2 * m := by exact_mod_cast hnm
  obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨m - n, by omega⟩
  refine ⟨t, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  rw [e2, ht] at hn
  push_cast at hn
  linarith

/-- The `ℤ/3`-value of `q`. -/
noncomputable def key (h : Hyp B ζ N) (d : Disc B N) : ZMod 3 :=
  Classical.choose (exists_third _ (quad_three h d))

theorem key_spec (h : Hyp B ζ N) (d : Disc B N) :
    quadratic B h.symm N h.even d = third (key h d) :=
  Classical.choose_spec (exists_third _ (quad_three h d))

theorem key_zQ (h : Hyp B ζ N) (d : Disc B N) : key h (zQ h d) = key h d := by
  apply third_injective
  rw [← key_spec, ← key_spec, quad_zQ]

theorem key_zero (h : Hyp B ζ N) : key h 0 = 0 := by
  apply third_injective
  rw [← key_spec]
  simp

/-- **The non-zero vectors with a given value of `q` come in `ζ`-orbits of length 5.** -/
theorem five_dvd (h : Hyp B ζ N) [Fintype (Disc B N)] [DecidableEq (Disc B N)] (g : ZMod 3) :
    5 ∣ (Finset.univ.filter (fun d : Disc B N => d ≠ 0 ∧ key h d = g)).card := by
  classical
  rw [← Fintype.card_subtype]
  let σ : Function.End {d : Disc B N // d ≠ 0 ∧ key h d = g} :=
    fun d => ⟨zQ h d.1, zQ_ne_zero h _ d.2.1, by rw [key_zQ]; exact d.2.2⟩
  have hσ : σ ^ 5 ^ 1 = 1 := by
    funext d
    show σ^[5] d = d
    apply Subtype.ext
    have : ∀ k, (σ^[k] d).1 = (zQ h)^[k] d.1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rw [this, zQ_five]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) hσ
  have hempty : Fintype.card (Function.fixedPoints σ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨d, hd⟩
    have h1 : zQ h d.1 = d.1 := congrArg Subtype.val hd
    exact d.2.1 (zQ_nofix h _ h1)
  rw [hempty] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod

/-- The three forms `x, y ↦ polar(x, ζ^j y)`. -/
def polarJ (h : Hyp B ζ N) (j : Fin 3) : Disc B N →ₗ[ℤ] Disc B N →ₗ[ℤ] ModZ :=
  (QuadraticMap.polarBilin (quadratic B h.symm N h.even)).compl₂ (zQ h ^ (j : ℕ))

theorem polarJ_classOf (h : Hyp B ζ N) (j : Fin 3) (x : B.dualSubmodule N) :
    polarJ h j (classOf B N x) (classOf B N x) =
      integerClass (B x.val ((⇑ζ)^[(j : ℕ)] x.val)) := by
  have hit : ∀ k : ℕ, (zQ h ^ k) (classOf B N x) = classOf B N ((zD h)^[k] x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, zQ_classOf, Function.iterate_succ_apply']
  have hval : ∀ k : ℕ, ((zD h)^[k] x).val = (⇑ζ)^[k] x.val := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', zD_val, ih]
  simp only [polarJ, LinearMap.compl₂_apply, QuadraticMap.polarBilin_apply_apply]
  rw [hit, ← hval]
  exact polar_classOf B h.symm N h.even x _

/-- **`|D| ≤ 3⁶`** (Chevalley–Warning and maximality). -/
theorem card_le (h : Hyp B ζ N) [Fintype (Disc B N)] : Fintype.card (Disc B N) ≤ 3 ^ 6 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd0, hd⟩ := exists_common_zero (three_smul_disc h) (polarJ h) hlt
  obtain ⟨x, rfl⟩ := (latticeInDual B N).mkQ_surjective d
  apply hd0
  change classOf B N x = 0
  rw [classOf_zero_iff]
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  change polarJ h 0 (classOf B N x) (classOf B N x) = 0 at h0
  change polarJ h 1 (classOf B N x) (classOf B N x) = 0 at h1
  change polarJ h 2 (classOf B N x) (classOf B N x) = 0 at h2
  rw [polarJ_classOf] at h0 h1 h2
  obtain ⟨n0, hn0⟩ := (integerClass_zero_iff _).mp h0
  obtain ⟨n1, hn1⟩ := (integerClass_zero_iff _).mp h1
  obtain ⟨n2, hn2⟩ := (integerClass_zero_iff _).mp h2
  -- `q(x) = 0` from `3q = 0` and `2q = polar(x, x) = 0`
  have hq3 := quad_three h (classOf B N x)
  have hq2 : (2 : ℤ) • quadratic B h.symm N h.even (classOf B N x) = 0 := by
    rw [quadratic_apply, halfNorm_classOf, ← map_zsmul]
    apply (integerClass_zero_iff _).mpr
    refine ⟨n0, ?_⟩
    rw [zsmul_eq_mul]
    simp only [Fin.val_zero, Function.iterate_zero, id] at hn0
    push_cast
    linarith
  have hq : quadratic B h.symm N h.even (classOf B N x) = 0 := by
    have : quadratic B h.symm N h.even (classOf B N x) =
        (3 : ℤ) • quadratic B h.symm N h.even (classOf B N x) -
          (2 : ℤ) • quadratic B h.symm N h.even (classOf B N x) := by
      rw [← sub_smul]
      norm_num
    rw [this, hq3, hq2, sub_zero]
  rw [quadratic_apply, halfNorm_classOf] at hq
  obtain ⟨m, hm⟩ := (integerClass_zero_iff _).mp hq
  apply h.max x.val x.2 ⟨m, by linarith⟩
  · exact ⟨n1, by simpa using hn1⟩
  · exact ⟨n2, by simpa using hn2⟩

/-- **`N^# = N`.** -/
theorem dual_le (h : Hyp B ζ N) [FiniteDimensional ℚ E] (hrank : Module.finrank ℚ E = 24)
    (hpos : ∀ x : E, x ≠ 0 → 0 < B x x) (hfg : N.FG)
    (hspan : Submodule.span ℚ (N : Set E) = ⊤) [Finite (Disc B N)] :
    B.dualSubmodule N ≤ N := by
  classical
  let : Fintype (Disc B N) := Fintype.ofFinite _
  -- Milgram
  have hmil := milgram B h.symm hpos N hfg hspan h.int h.even
  rw [hrank] at hmil
  have hz : zeta ^ 24 = 1 := by
    rw [← phase_eighth]
    have : integerClass (((24 : ℕ) : ℚ) / 8) = 0 :=
      (integerClass_zero_iff _).mpr ⟨3, by norm_num⟩
    rw [this, AddChar.map_zero_eq_one]
  rw [hz] at hmil
  have hcard0 : (0 : ℝ) < Fintype.card (Disc B N) := by exact_mod_cast Fintype.card_pos
  have hsq0 : (Real.sqrt (Fintype.card (Disc B N)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hcard0).ne'
  have hgauss : gauss (quadratic B h.symm N h.even) = (Real.sqrt (Fintype.card (Disc B N)) : ℂ) := by
    have : normalizedGauss (quadratic B h.symm N h.even) = 1 := hmil
    rw [normalizedGauss, div_eq_one_iff_eq hsq0] at this
    exact this
  -- the counts
  set cnt : ZMod 3 → ℕ := fun g => (Finset.univ.filter (fun d : Disc B N => key h d = g)).card
  set cnt' : ZMod 3 → ℕ := fun g =>
    (Finset.univ.filter (fun d : Disc B N => d ≠ 0 ∧ key h d = g)).card
  have hsplit : ∀ g, cnt g = cnt' g + if g = 0 then 1 else 0 := by
    intro g
    simp only [cnt, cnt']
    rw [← Finset.card_filter_add_card_filter_not (fun d : Disc B N => d ≠ 0)]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · split_ifs with hg
      · rw [Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_not]
        constructor
        · exact fun hd => hd.2
        · rintro rfl
          exact ⟨key_zero h ▸ hg ▸ rfl, rfl⟩
      · rw [Finset.card_eq_zero]
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.notMem_empty,
          iff_false, not_and]
        intro hd hdz
        rw [hdz, key_zero] at hd
        exact hg hd.symm
  have htotal : Fintype.card (Disc B N) = cnt 0 + cnt 1 + cnt 2 := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := key h) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hgauss2 : gauss (quadratic B h.symm N h.even) =
      (cnt 0 : ℂ) + cnt 1 * phase (third 1) + cnt 2 * phase (third 1) ^ 2 := by
    rw [gauss, ← Finset.sum_fiberwise Finset.univ (key h)]
    have hfib : ∀ g, ∑ d ∈ Finset.univ.filter (fun d => key h d = g),
        phase (quadratic B h.symm N h.even d) = cnt g * phase (third g) := by
      intro g
      rw [Finset.sum_congr rfl (g := fun _ => phase (third g)) (fun d hd => by
        rw [key_spec h, (Finset.mem_filter.mp hd).2]), Finset.sum_const, nsmul_eq_mul]
    simp only [hfib]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      map_zero, AddChar.map_zero_eq_one, mul_one, phase_third_two]
    ring
  rw [hgauss] at hgauss2
  obtain ⟨hbc, hab⟩ := eq_of_cube_root (cnt 0) (cnt 1) (cnt 2) _ (phase (third 1))
    phase_third_one_pow phase_third_one_ne hgauss2.symm
  -- |D| = 3^k with k ≤ 6
  let : Module (ZMod 3) (Disc B N) := AddCommGroup.zmodModule (three_smul_disc h)
  have : Module.Finite (ZMod 3) (Disc B N) := Module.Finite.of_finite
  set k := Module.finrank (ZMod 3) (Disc B N)
  have hcardk : Fintype.card (Disc B N) = 3 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hk : k ≤ 6 := by
    have := card_le h
    rw [hcardk] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hsqrt : ((cnt 0 : ℝ) - cnt 1) ^ 2 = 3 ^ k := by
    rw [hab, Real.sq_sqrt (Nat.cast_nonneg _), hcardk]
    push_cast
    ring
  have hle : cnt 1 ≤ cnt 0 := by
    have : (0 : ℝ) ≤ (cnt 0 : ℝ) - cnt 1 := by rw [hab]; exact Real.sqrt_nonneg _
    exact_mod_cast (sub_nonneg.mp this)
  have h0 := hsplit 0
  have h1 := hsplit 1
  simp only [ite_true, show (1 : ZMod 3) ≠ 0 by decide, ite_false, add_zero] at h0 h1
  have hk0 : k = 0 := by
    apply arith (cnt' 0) (cnt 1) k hk
    · rw [← hcardk, htotal, h0, ← hbc]
      ring
    · have : (((cnt 0 : ℤ) - cnt 1) : ℝ) ^ 2 = ((3 ^ k : ℤ) : ℝ) := by push_cast; exact hsqrt
      have h' : ((cnt 0 : ℤ) - cnt 1) ^ 2 = 3 ^ k := by exact_mod_cast this
      rw [h0] at h'
      push_cast at h'
      linarith
    · omega
    · exact five_dvd h 0
    · rw [h1]
      exact five_dvd h 1
  rw [hk0, pow_zero] at hcardk
  intro x hx
  have hsub : Subsingleton (Disc B N) := Fintype.card_le_one_iff_subsingleton.mp hcardk.le
  have : classOf B N ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  exact (classOf_zero_iff B N _).mp this

end Main

end SRG88O5O11.ZetaMax
