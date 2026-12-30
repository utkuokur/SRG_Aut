import IntegralLattices.SignedPerm

/-!
# The root subsystem `A₄ ⊕ A₂` of `D₁₆`: normal form under signed permutations

The roots of `D₁₆` are `a eᵢ + b eⱼ` (`i ≠ j`, `a, b = ±1`; `IsRootD`).  Six roots with the Gram
matrix of `A₄ ⊕ A₂` lie on eight distinct coordinates as two linear chains:

  `rₖ = εₖ e_{cₖ} − εₖ₊₁ e_{cₖ₊₁}` (`k = 0, …, 3`),  `r₄ = ε₅ e_{c₅} − ε₆ e_{c₆}`,  `r₅ = ε₆ e_{c₆} − ε₇ e_{c₇}`,

so a signed permutation moves them to `stdD = (e₀ − e₁, e₁ − e₂, e₂ − e₃, e₃ − e₄, e₅ − e₆, e₆ − e₇)`
(`exists_sp_A4A2`).

Proof.  A root has two non-zero coordinates, so three distinct coordinates cannot all be non-zero
(`IsRootD.three`).  Two roots at inner product `−1` share exactly one coordinate (`a2_form`).  A root
orthogonal to `r₀` and at `−1` with `r₁` either continues the chain on a new coordinate or is
`−ε₀ e_{c₀} − ε₁ e_{c₁}` (`ext2`, the `D₃` position); in the second case no fourth root exists
(`noD3`: it would need `2λ = 1`).  After that the chain continues (`ext3`), and roots orthogonal to
the `A₄` chain vanish on its five coordinates (`orth4`).
-/

namespace SRG88O5O11.A4A2InD16

open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.SignedPerm

/-- A sign `±1`. -/
def IsSgn (a : ℚ) : Prop := a = 1 ∨ a = -1

theorem IsSgn.mul_self {a : ℚ} (h : IsSgn a) : a * a = 1 := by rcases h with rfl | rfl <;> norm_num

theorem IsSgn.ne_zero {a : ℚ} (h : IsSgn a) : a ≠ 0 := by rcases h with rfl | rfl <;> norm_num

theorem IsSgn.neg {a : ℚ} (h : IsSgn a) : IsSgn (-a) := by
  rcases h with rfl | rfl
  · right; rfl
  · left; norm_num

/-- `x = e (e x)` for a sign `e`. -/
theorem IsSgn.eq_of_mul {a x : ℚ} (h : IsSgn a) (hx : a * x = 1) : x = a := by
  rcases h with rfl | rfl <;> linarith

/-- A root of `D₁₆`. -/
def IsRootD (x : E 16) : Prop :=
  ∃ i j : Fin 16, i ≠ j ∧ ∃ a b : ℚ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    x = a • e i + b • e j

/-- The inner product with `α e_p − β e_q`. -/
theorem dot_lin (α β : ℚ) (p q : Fin 16) (x : E 16) :
    dotForm 16 (α • e p - β • e q) x = α * x p - β * x q := by
  rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, dotForm_e_left, dotForm_e_left, smul_eq_mul, smul_eq_mul]

theorem lin_apply (α β : ℚ) (p q c : Fin 16) :
    (α • e p - β • e q) c = (if c = p then α else 0) - (if c = q then β else 0) := by
  simp [e_apply]

namespace IsRootD

variable {x : E 16} (hx : IsRootD x)
include hx

theorem val (c : Fin 16) : x c = 0 ∨ x c = 1 ∨ x c = -1 := by
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
  simp only [Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul]
  by_cases hi : c = i
  · subst hi
    rw [ite_eq_left rfl, ite_eq_right hij]
    rcases ha with rfl | rfl <;> simp
  · by_cases hj : c = j
    · subst hj
      rw [ite_eq_right hi, ite_eq_left rfl]
      rcases hb with rfl | rfl <;> simp
    · rw [ite_eq_right hi, ite_eq_right hj]
      simp

theorem sgn_of_ne (c : Fin 16) (hc : x c ≠ 0) : IsSgn (x c) := by
  rcases val hx c with h | h | h
  · exact absurd h hc
  · exact Or.inl h
  · exact Or.inr h

/-- Three distinct coordinates are not all non-zero. -/
theorem three (p q r : Fin 16) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hp : x p ≠ 0)
    (hq : x q ≠ 0) (hr : x r ≠ 0) : False := by
  obtain ⟨i, j, hij, a, b, -, -, rfl⟩ := hx
  have hmem : ∀ c, (a • e i + b • e j : E 16) c ≠ 0 → c = i ∨ c = j := by
    intro c hc
    by_contra h
    push Not at h
    exact hc (by simp [e_apply, h.1, h.2])
  rcases hmem p hp with rfl | rfl <;> rcases hmem q hq with rfl | rfl <;>
    rcases hmem r hr with rfl | rfl <;> simp_all

/-- A second non-zero coordinate. -/
theorem other (p : Fin 16) (hp : x p ≠ 0) : ∃ q, q ≠ p ∧ x q ≠ 0 := by
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
  have hai : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hbj : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  by_cases hpi : p = i
  · subst hpi
    exact ⟨j, hij.symm, by simp [e_apply, hij.symm, hbj]⟩
  · refine ⟨i, Ne.symm hpi, by simp [e_apply, hij, hai]⟩

/-- A root is determined by its two non-zero coordinates. -/
theorem eq_two (p q : Fin 16) (hpq : p ≠ q) (hp : x p ≠ 0) (hq : x q ≠ 0) :
    x = x p • e p + x q • e q := by
  funext c
  by_cases hcp : c = p
  · subst hcp
    simp [e_apply, hpq]
  · by_cases hcq : c = q
    · subst hcq
      simp [e_apply, hcp]
    · have hc : x c = 0 := by
        by_contra hc
        exact three hx p q c hpq (Ne.symm hcp) (Ne.symm hcq) hp hq hc
      simp [e_apply, hcp, hcq, hc]

end IsRootD

/-! ### Chains -/

/-- **Two roots at inner product `−1` share one coordinate.** -/
theorem a2_form (x y : E 16) (hx : IsRootD x) (hy : IsRootD y) (hxy : dotForm 16 x y = -1) :
    ∃ c0 c1 c2 : Fin 16, c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧ ∃ e0 e1 e2 : ℚ, IsSgn e0 ∧ IsSgn e1 ∧
      IsSgn e2 ∧ x = e0 • e c0 - e1 • e c1 ∧ y = e1 • e c1 - e2 • e c2 := by
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
  have hdot : a * y i + b * y j = -1 := by
    rw [← hxy, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, dotForm_e_left, dotForm_e_left, smul_eq_mul, smul_eq_mul]
  have hyi := hy.val i
  have hyj := hy.val j
  by_cases hi0 : y i = 0
  · rw [hi0, mul_zero, zero_add] at hdot
    have hj0 : y j ≠ 0 := by intro h; rw [h, mul_zero] at hdot; norm_num at hdot
    have hyjb : y j = -b := by rcases hb with rfl | rfl <;> linarith
    obtain ⟨k, hkj, hk⟩ := hy.other j hj0
    have hki : k ≠ i := by intro h; rw [h] at hk; exact hk hi0
    refine ⟨i, j, k, hij, Ne.symm hki, Ne.symm hkj, a, -b, -y k, ha, IsSgn.neg hb,
      IsSgn.neg (hy.sgn_of_ne k hk), ?_, ?_⟩
    · simp only [neg_smul, sub_neg_eq_add]
    · have he := hy.eq_two j k (Ne.symm hkj) hj0 hk
      rw [hyjb] at he
      conv_lhs => rw [he]
      simp only [neg_smul, sub_neg_eq_add]
  · have hj0 : y j = 0 := by
      by_contra hj0
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hyi with h | h | h <;> rcases hyj with h' | h' | h' <;>
        simp_all <;> linarith
    rw [hj0, mul_zero, add_zero] at hdot
    have hyia : y i = -a := by rcases ha with rfl | rfl <;> linarith
    obtain ⟨k, hki, hk⟩ := hy.other i hi0
    have hkj : k ≠ j := by intro h; rw [h] at hk; exact hk hj0
    refine ⟨j, i, k, Ne.symm hij, Ne.symm hkj, Ne.symm hki, b, -a, -y k, hb, IsSgn.neg ha,
      IsSgn.neg (hy.sgn_of_ne k hk), ?_, ?_⟩
    · simp only [neg_smul, sub_neg_eq_add]
      abel
    · have he := hy.eq_two i k (Ne.symm hki) hi0 hk
      rw [hyia] at he
      conv_lhs => rw [he]
      simp only [neg_smul, sub_neg_eq_add]

/-- The third root of an `A₄` chain: a new coordinate, or the `D₃` position. -/
theorem ext2 (c0 c1 c2 : Fin 16) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) (e0 e1 e2 : ℚ)
    (s0 : IsSgn e0) (s1 : IsSgn e1) (s2 : IsSgn e2) (z : E 16) (hz : IsRootD z)
    (h0 : e0 * z c0 - e1 * z c1 = 0) (h1 : e1 * z c1 - e2 * z c2 = -1) :
    (∃ c3 : Fin 16, c3 ≠ c0 ∧ c3 ≠ c1 ∧ c3 ≠ c2 ∧ ∃ e3 : ℚ, IsSgn e3 ∧
      z = e2 • e c2 - e3 • e c3) ∨ z = (-e0) • e c0 - e1 • e c1 := by
  by_cases hz0 : z c0 = 0
  · left
    have hz1 : z c1 = 0 := by
      rw [hz0, mul_zero, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left s1.ne_zero
    rw [hz1, mul_zero, zero_sub] at h1
    have hz2 : z c2 = e2 := s2.eq_of_mul (by linarith)
    have hz2' : z c2 ≠ 0 := by rw [hz2]; exact s2.ne_zero
    obtain ⟨c3, h32, h3⟩ := hz.other c2 hz2'
    have h30 : c3 ≠ c0 := by intro h; rw [h] at h3; exact h3 hz0
    have h31 : c3 ≠ c1 := by intro h; rw [h] at h3; exact h3 hz1
    refine ⟨c3, h30, h31, h32, -z c3, IsSgn.neg (hz.sgn_of_ne c3 h3), ?_⟩
    have he := hz.eq_two c2 c3 (Ne.symm h32) hz2' h3
    rw [hz2] at he
    conv_lhs => rw [he]
    simp only [neg_smul, sub_neg_eq_add]
  · right
    have hz1 : z c1 ≠ 0 := by
      intro h
      rw [h, mul_zero, sub_zero] at h0
      exact hz0 ((mul_eq_zero.mp h0).resolve_left s0.ne_zero)
    have hz2 : z c2 = 0 := by
      by_contra h
      exact hz.three c0 c1 c2 h01 h02 h12 hz0 hz1 h
    rw [hz2, mul_zero, sub_zero] at h1
    have hz1v : z c1 = -e1 := by
      have : (-e1) * z c1 = 1 := by linarith
      exact s1.neg.eq_of_mul this
    have hz0v : z c0 = -e0 := by
      have : (-e0) * z c0 = 1 := by linarith
      exact s0.neg.eq_of_mul this
    rw [hz.eq_two c0 c1 h01 hz0 hz1, hz0v, hz1v]
    simp only [neg_smul]
    abel

/-- No fourth root after the `D₃` position. -/
theorem noD3 (c0 c1 _ : Fin 16) (e0 e1 _ : ℚ) (s0 : IsSgn e0) (w : E 16) (hw : IsRootD w)
    (h0 : e0 * w c0 - e1 * w c1 = 0) (h2 : -e0 * w c0 - e1 * w c1 = -1) : False := by
  have hl : 2 * (e0 * w c0) = 1 := by linarith
  rcases s0 with rfl | rfl <;> rcases hw.val c0 with h | h | h <;> rw [h] at hl <;> norm_num at hl

/-- The fourth root of an `A₄` chain continues on a new coordinate. -/
theorem ext3 (c0 c1 c2 c3 : Fin 16) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (e0 e1 e2 e3 : ℚ) (s0 : IsSgn e0) (s1 : IsSgn e1) (s2 : IsSgn e2) (s3 : IsSgn e3)
    (w : E 16) (hw : IsRootD w) (h0 : e0 * w c0 - e1 * w c1 = 0)
    (h1 : e1 * w c1 - e2 * w c2 = 0) (h2 : e2 * w c2 - e3 * w c3 = -1) :
    ∃ c4 : Fin 16, c4 ≠ c0 ∧ c4 ≠ c1 ∧ c4 ≠ c2 ∧ c4 ≠ c3 ∧ ∃ e4 : ℚ, IsSgn e4 ∧
      w = e3 • e c3 - e4 • e c4 := by
  have hw0 : w c0 = 0 := by
    by_contra hw0
    have hw1 : w c1 ≠ 0 := by
      intro h; rw [h, mul_zero, sub_zero] at h0
      exact hw0 ((mul_eq_zero.mp h0).resolve_left s0.ne_zero)
    have hw2 : w c2 ≠ 0 := by
      intro h; rw [h, mul_zero, sub_zero] at h1
      exact hw1 ((mul_eq_zero.mp h1).resolve_left s1.ne_zero)
    exact hw.three c0 c1 c2 h01 h02 h12 hw0 hw1 hw2
  have hw1 : w c1 = 0 := by
    rw [hw0, mul_zero, zero_sub, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left s1.ne_zero
  have hw2 : w c2 = 0 := by
    rw [hw1, mul_zero, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left s2.ne_zero
  rw [hw2, mul_zero, zero_sub] at h2
  have hw3 : w c3 = e3 := s3.eq_of_mul (by linarith)
  have hw3' : w c3 ≠ 0 := by rw [hw3]; exact s3.ne_zero
  obtain ⟨c4, h43, h4⟩ := hw.other c3 hw3'
  refine ⟨c4, fun h => h4 (h ▸ hw0), fun h => h4 (h ▸ hw1), fun h => h4 (h ▸ hw2), h43,
    -w c4, IsSgn.neg (hw.sgn_of_ne c4 h4), ?_⟩
  have he := hw.eq_two c3 c4 (Ne.symm h43) hw3' h4
  rw [hw3] at he
  conv_lhs => rw [he]
  simp only [neg_smul, sub_neg_eq_add]

/-- A root orthogonal to an `A₄` chain vanishes on its five coordinates. -/
theorem orth4 (c0 c1 c2 : Fin 16) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (c3 c4 : Fin 16) (e0 e1 e2 e3 e4 : ℚ) (s0 : IsSgn e0) (s1 : IsSgn e1) (s2 : IsSgn e2)
    (s3 : IsSgn e3) (s4 : IsSgn e4) (x : E 16) (hx : IsRootD x)
    (h0 : e0 * x c0 - e1 * x c1 = 0) (h1 : e1 * x c1 - e2 * x c2 = 0)
    (h2 : e2 * x c2 - e3 * x c3 = 0) (h3 : e3 * x c3 - e4 * x c4 = 0) :
    x c0 = 0 ∧ x c1 = 0 ∧ x c2 = 0 ∧ x c3 = 0 ∧ x c4 = 0 := by
  have hx0 : x c0 = 0 := by
    by_contra hx0
    have hx1 : x c1 ≠ 0 := by
      intro h; rw [h, mul_zero, sub_zero] at h0
      exact hx0 ((mul_eq_zero.mp h0).resolve_left s0.ne_zero)
    have hx2 : x c2 ≠ 0 := by
      intro h; rw [h, mul_zero, sub_zero] at h1
      exact hx1 ((mul_eq_zero.mp h1).resolve_left s1.ne_zero)
    exact hx.three c0 c1 c2 h01 h02 h12 hx0 hx1 hx2
  have hx1 : x c1 = 0 := by
    rw [hx0, mul_zero, zero_sub, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left s1.ne_zero
  have hx2 : x c2 = 0 := by
    rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left s2.ne_zero
  have hx3 : x c3 = 0 := by
    rw [hx2, mul_zero, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left s3.ne_zero
  have hx4 : x c4 = 0 := by
    rw [hx3, mul_zero, zero_sub, neg_eq_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left s4.ne_zero
  exact ⟨hx0, hx1, hx2, hx3, hx4⟩

/-! ### Integer vectors of norm 2 -/

theorem isRootD_of_int (x : E 16) (hint : ∀ c, ∃ k : ℤ, x c = k) (hn : dotForm 16 x x = 2) :
    IsRootD x := by
  obtain ⟨i, j, hij, a, b, rfl⟩ := int_norm_two_rat x hint hn
  refine ⟨i, j, hij, sgn a, sgn b, ?_, ?_, rfl⟩
  · rcases Int.units_eq_one_or a with rfl | rfl <;> simp [sgn]
  · rcases Int.units_eq_one_or b with rfl | rfl <;> simp [sgn]

/-! ### The normal form -/

/-- The Gram matrix of `A₄ ⊕ A₂`. -/
def gramA4A2 : Fin 6 → Fin 6 → ℚ :=
  ![![2, -1, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0], ![0, -1, 2, -1, 0, 0], ![0, 0, -1, 2, 0, 0],
    ![0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, -1, 2]]

/-- `A₄ ⊕ A₂` in standard position in `D₁₆`. -/
def stdD : Fin 6 → E 16 := ![e 0 - e 1, e 1 - e 2, e 2 - e 3, e 3 - e 4, e 5 - e 6, e 6 - e 7]

theorem lin_at_p (α β : ℚ) (p q : Fin 16) (hpq : p ≠ q) : (α • e p - β • e q) p = α := by
  rw [lin_apply, ite_eq_left rfl, ite_eq_right hpq, sub_zero]

theorem lin_at_q (α β : ℚ) (p q : Fin 16) (hpq : p ≠ q) : (α • e p - β • e q) q = -β := by
  rw [lin_apply, ite_eq_right (Ne.symm hpq), ite_eq_left rfl, zero_sub]

/-- **Six roots of `D₁₆` with the Gram matrix of `A₄ ⊕ A₂` lie on eight coordinates as two linear
chains.** -/
theorem exists_chains (r : Fin 6 → E 16) (hr : ∀ k, IsRootD (r k))
    (hg : ∀ k l, dotForm 16 (r k) (r l) = gramA4A2 k l) :
    ∃ c : Fin 8 → Fin 16, Function.Injective c ∧ ∃ ε : Fin 8 → ℚ, (∀ k, IsSgn (ε k)) ∧
      r 0 = ε 0 • e (c 0) - ε 1 • e (c 1) ∧ r 1 = ε 1 • e (c 1) - ε 2 • e (c 2) ∧
      r 2 = ε 2 • e (c 2) - ε 3 • e (c 3) ∧ r 3 = ε 3 • e (c 3) - ε 4 • e (c 4) ∧
      r 4 = ε 5 • e (c 5) - ε 6 • e (c 6) ∧ r 5 = ε 6 • e (c 6) - ε 7 • e (c 7) := by
  obtain ⟨c0, c1, c2, h01, h02, h12, e0, e1, e2, s0, s1, s2, hr0, hr1⟩ :=
    a2_form (r 0) (r 1) (hr 0) (hr 1) (hg 0 1)
  have dl : ∀ (i j : Fin 6) (α β : ℚ) (p q : Fin 16), r i = α • e p - β • e q →
      dotForm 16 (r i) (r j) = gramA4A2 i j → α * r j p - β * r j q = gramA4A2 i j := by
    intro i j α β p q hi hij
    rw [← hij, hi, dot_lin]
  have g02 := dl 0 2 _ _ _ _ hr0 (hg 0 2)
  have g12 := dl 1 2 _ _ _ _ hr1 (hg 1 2)
  have g03 := dl 0 3 _ _ _ _ hr0 (hg 0 3)
  have g13 := dl 1 3 _ _ _ _ hr1 (hg 1 3)
  rcases ext2 c0 c1 c2 h01 h02 h12 e0 e1 e2 s0 s1 s2 (r 2) (hr 2) g02 g12 with
    ⟨c3, h30, h31, h32, e3, s3, hr2⟩ | hD3
  swap
  · exfalso
    have g23 := dl 2 3 _ _ _ _ hD3 (hg 2 3)
    exact noD3 c0 c1 c2 e0 e1 e2 s0 (r 3) (hr 3) g03 (g23.trans rfl)
  have g23 := dl 2 3 _ _ _ _ hr2 (hg 2 3)
  obtain ⟨c4, h40, h41, h42, h43, e4, s4, hr3⟩ :=
    ext3 c0 c1 c2 c3 h01 h02 h12 e0 e1 e2 e3 s0 s1 s2 s3 (r 3) (hr 3) g03 g13 g23
  have z4 := orth4 c0 c1 c2 h01 h02 h12 c3 c4 e0 e1 e2 e3 e4 s0 s1 s2 s3 s4 (r 4) (hr 4)
    (dl 0 4 _ _ _ _ hr0 (hg 0 4)) (dl 1 4 _ _ _ _ hr1 (hg 1 4)) (dl 2 4 _ _ _ _ hr2 (hg 2 4))
    (dl 3 4 _ _ _ _ hr3 (hg 3 4))
  have z5 := orth4 c0 c1 c2 h01 h02 h12 c3 c4 e0 e1 e2 e3 e4 s0 s1 s2 s3 s4 (r 5) (hr 5)
    (dl 0 5 _ _ _ _ hr0 (hg 0 5)) (dl 1 5 _ _ _ _ hr1 (hg 1 5)) (dl 2 5 _ _ _ _ hr2 (hg 2 5))
    (dl 3 5 _ _ _ _ hr3 (hg 3 5))
  obtain ⟨c5, c6, c7, h56, h57, h67, e5, e6, e7, s5, s6, s7, hr4, hr5⟩ :=
    a2_form (r 4) (r 5) (hr 4) (hr 5) (hg 4 5)
  have v5 : r 4 c5 ≠ 0 := by rw [hr4, lin_at_p _ _ _ _ h56]; exact s5.ne_zero
  have v6 : r 4 c6 ≠ 0 := by rw [hr4, lin_at_q _ _ _ _ h56]; exact neg_ne_zero.mpr s6.ne_zero
  have v7 : r 5 c7 ≠ 0 := by rw [hr5, lin_at_q _ _ _ _ h67]; exact neg_ne_zero.mpr s7.ne_zero
  obtain ⟨z40, z41, z42, z43, z44⟩ := z4
  obtain ⟨z50, z51, z52, z53, z54⟩ := z5
  have n5 : ∀ d, r 4 d = 0 → c5 ≠ d := fun d hd h => v5 (h ▸ hd)
  have n6 : ∀ d, r 4 d = 0 → c6 ≠ d := fun d hd h => v6 (h ▸ hd)
  have n7 : ∀ d, r 5 d = 0 → c7 ≠ d := fun d hd h => v7 (h ▸ hd)
  have d50 := n5 c0 z40
  have d51 := n5 c1 z41
  have d52 := n5 c2 z42
  have d53 := n5 c3 z43
  have d54 := n5 c4 z44
  have d60 := n6 c0 z40
  have d61 := n6 c1 z41
  have d62 := n6 c2 z42
  have d63 := n6 c3 z43
  have d64 := n6 c4 z44
  have d70 := n7 c0 z50
  have d71 := n7 c1 z51
  have d72 := n7 c2 z52
  have d73 := n7 c3 z53
  have d74 := n7 c4 z54
  refine ⟨![c0, c1, c2, c3, c4, c5, c6, c7], ?_, ![e0, e1, e2, e3, e4, e5, e6, e7], ?_,
    hr0, hr1, hr2, hr3, hr4, hr5⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; first | exact h01 hab | exact h01 hab.symm | exact h02 hab | exact h02 hab.symm | exact h12 hab | exact h12 hab.symm | exact h30 hab | exact h30 hab.symm | exact h31 hab | exact h31 hab.symm | exact h32 hab | exact h32 hab.symm | exact h40 hab | exact h40 hab.symm | exact h41 hab | exact h41 hab.symm | exact h42 hab | exact h42 hab.symm | exact h43 hab | exact h43 hab.symm | exact d50 hab | exact d50 hab.symm | exact d51 hab | exact d51 hab.symm | exact d52 hab | exact d52 hab.symm | exact d53 hab | exact d53 hab.symm | exact d54 hab | exact d54 hab.symm | exact d60 hab | exact d60 hab.symm | exact d61 hab | exact d61 hab.symm | exact d62 hab | exact d62 hab.symm | exact d63 hab | exact d63 hab.symm | exact d64 hab | exact d64 hab.symm | exact d70 hab | exact d70 hab.symm | exact d71 hab | exact d71 hab.symm | exact d72 hab | exact d72 hab.symm | exact d73 hab | exact d73 hab.symm | exact d74 hab | exact d74 hab.symm | exact h56 hab | exact h56 hab.symm | exact h57 hab | exact h57 hab.symm | exact h67 hab | exact h67 hab.symm)
  · intro k
    fin_cases k
    exacts [s0, s1, s2, s3, s4, s5, s6, s7]

/-- A permutation of `Fin 16` sending eight given distinct coordinates to `0, …, 7`. -/
theorem exists_perm (c : Fin 8 → Fin 16) (hc : Function.Injective c) :
    ∃ π : Equiv.Perm (Fin 16), ∀ k : Fin 8, π (c k) = Fin.castLE (by norm_num) k := by
  classical
  let f : Fin 8 ≃ {x : Fin 16 // x.val < 8} :=
    { toFun := fun k => ⟨Fin.castLE (by norm_num) k, by simp⟩
      invFun := fun x => ⟨x.1.val, x.2⟩
      left_inv := fun k => by ext; simp
      right_inv := fun x => by ext; simp }
  let g : {x // x ∈ Set.range c} ≃ {x : Fin 16 // x.val < 8} :=
    (Equiv.ofInjective c hc).symm.trans f
  refine ⟨g.extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem g (c k) ⟨k, rfl⟩]
  have h : (Equiv.ofInjective c hc).symm ⟨c k, ⟨k, rfl⟩⟩ = k := Equiv.ofInjective_symm_apply hc k
  simp only [g, Equiv.trans_apply, h]
  rfl

/-- A rational sign `±1` as a unit of `ℤ`. -/
def toUnit (a : ℚ) : ℤˣ := if a = -1 then -1 else 1

theorem IsSgn.sgn_toUnit {a : ℚ} (h : IsSgn a) : sgn (toUnit a) = a := by
  rcases h with rfl | rfl
  · rw [toUnit, ite_eq_right (by norm_num), sgn_one]
  · rw [toUnit, ite_eq_left rfl, sgn_neg_one]

/-- **Normal form of `A₄ ⊕ A₂` in `D₁₆`**: a signed permutation moves the six roots to `stdD`. -/
theorem exists_sp_A4A2 (r : Fin 6 → E 16) (hr : ∀ k, IsRootD (r k))
    (hg : ∀ k l, dotForm 16 (r k) (r l) = gramA4A2 k l) :
    ∃ (π : Equiv.Perm (Fin 16)) (s : Fin 16 → ℤˣ), ∀ k, signedPerm π s (r k) = stdD k := by
  obtain ⟨c, hc, ε, hε, hr0, hr1, hr2, hr3, hr4, hr5⟩ := exists_chains r hr hg
  obtain ⟨π, hπ⟩ := exists_perm c hc
  let s : Fin 16 → ℤˣ := fun i => if h : i.val < 8 then toUnit (ε ⟨i.val, h⟩) else 1
  have hsk : ∀ k : Fin 8, sgn (s (Fin.castLE (by norm_num) k)) = ε k := by
    intro k
    simp only [s, Fin.val_castLE]
    rw [dite_eq_left k.isLt]
    exact (hε k).sgn_toUnit
  have hlin : ∀ k l : Fin 8, signedPerm π s (ε k • e (c k) - ε l • e (c l)) =
      e (Fin.castLE (by norm_num) k) - e (Fin.castLE (by norm_num) l) := by
    intro k l
    rw [map_sub, signedPerm_smul_e, signedPerm_smul_e, hπ, hπ, hsk, hsk, (hε k).mul_self,
      (hε l).mul_self, one_smul, one_smul]
  refine ⟨π, s, fun k => ?_⟩
  fin_cases k
  · show signedPerm π s (r 0) = stdD 0
    rw [hr0, hlin 0 1]; rfl
  · show signedPerm π s (r 1) = stdD 1
    rw [hr1, hlin 1 2]; rfl
  · show signedPerm π s (r 2) = stdD 2
    rw [hr2, hlin 2 3]; rfl
  · show signedPerm π s (r 3) = stdD 3
    rw [hr3, hlin 3 4]; rfl
  · show signedPerm π s (r 4) = stdD 4
    rw [hr4, hlin 5 6]; rfl
  · show signedPerm π s (r 5) = stdD 5
    rw [hr5, hlin 6 7]; rfl

end SRG88O5O11.A4A2InD16
