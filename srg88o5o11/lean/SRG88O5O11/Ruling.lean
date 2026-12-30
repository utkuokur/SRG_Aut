import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# The two rulings of the quadric `x₁ y₁ + x₂ y₂ = 0`

Points of `K⁴` are written `(x₁, x₂, y₁, y₂)` (`Pt K`); `q v = x₁ y₁ + x₂ y₂` is the determinant of
the matrix `[[x₁, x₂], [−y₂, y₁]]` and `b` its polar form.  The points of the quadric are the
matrices of rank at most 1; they lie on the lines `LeftP k` (the matrices with `k` in the left
kernel) and `RightP k` (with `k` in the right kernel), `k` a point of the projective line.

* `left_or_right` (any field): if `q v = q w = 0` and `b v w = 0`, then the left kernel vectors
  `(−y₂, −x₁)`, `(y₁, −x₂)` of `v` annihilate `w`, or the right kernel vectors `(x₂, −x₁)`,
  `(y₁, y₂)` of `v` do (sixteen polynomial identities).
* `exists_line` (the field with 5 elements): a family of points of the quadric that are pairwise
  orthogonal for `b` lies on one of the 12 lines `LeftP (dir k)`, `RightP (dir k)`, `k : Fin 6`.

This describes the pieces of the census search: modulo 5 the orbit vectors
are pairwise orthogonal isotropic vectors of a space `⟨p⟩ ⊕ H` with `H` a hyperbolic 4-space.
-/

namespace SRG88O5O11.Ruling

/-- A point `(x₁, x₂, y₁, y₂)` of `K⁴`. -/
structure Pt (K : Type*) where
  x1 : K
  x2 : K
  y1 : K
  y2 : K

variable {K : Type*} [Field K]

/-- The quadratic form `x₁ y₁ + x₂ y₂`. -/
def q (v : Pt K) : K := v.x1 * v.y1 + v.x2 * v.y2

/-- The polar form of `q`. -/
def b (v w : Pt K) : K := v.x1 * w.y1 + v.y1 * w.x1 + v.x2 * w.y2 + v.y2 * w.x2

/-- `k` is in the left kernel of the matrix `[[x₁, x₂], [−y₂, y₁]]`. -/
def LeftP (k : K × K) (v : Pt K) : Prop :=
  k.1 * v.x1 - k.2 * v.y2 = 0 ∧ k.1 * v.x2 + k.2 * v.y1 = 0

/-- `k` is in the right kernel of the matrix `[[x₁, x₂], [−y₂, y₁]]`. -/
def RightP (k : K × K) (v : Pt K) : Prop :=
  v.x1 * k.1 + v.x2 * k.2 = 0 ∧ -v.y2 * k.1 + v.y1 * k.2 = 0

/-- **Two orthogonal points of the quadric lie on a common line of one of the two rulings.** -/
theorem left_or_right (v w : Pt K) (hv : q v = 0) (hw : q w = 0) (hvw : b v w = 0) :
    (LeftP (-v.y2, -v.x1) w ∧ LeftP (v.y1, -v.x2) w) ∨
      (RightP (v.x2, -v.x1) w ∧ RightP (v.y1, v.y2) w) := by
  obtain ⟨x0, x1, x2, x3⟩ := v
  obtain ⟨y0, y1, y2, y3⟩ := w
  have hqx : x0 * x2 + x1 * x3 = 0 := hv
  have hqy : y0 * y2 + y1 * y3 = 0 := hw
  have hb : x0 * y2 + x2 * y0 + x1 * y3 + x3 * y1 = 0 := hvw
  have hLaRa : (-x3 * y0 - -x0 * y3) * (y0 * x1 + y1 * -x0) = 0 := by
    linear_combination (x0*y0) * hb + (-y0^2) * hqx + (-x0^2) * hqy
  have hLaRb : (-x3 * y0 - -x0 * y3) * (-y3 * x1 + y2 * -x0) = 0 := by
    linear_combination (-x0*y3) * hb + (y0*y3) * hqx + (x0*x3) * hqy
  have hLbRa : (-x3 * y1 + -x0 * y2) * (y0 * x1 + y1 * -x0) = 0 := by
    linear_combination (x0*y1) * hb + (-y0*y1) * hqx + (-x0*x1) * hqy
  have hLbRb : (-x3 * y1 + -x0 * y2) * (-y3 * x1 + y2 * -x0) = 0 := by
    linear_combination (x0*y2) * hb + (-y0*y2) * hqx + (x1*x3) * hqy
  have hLaRc : (-x3 * y0 - -x0 * y3) * (y0 * x2 + y1 * x3) = 0 := by
    linear_combination (-x3*y0) * hb + (y0*y3) * hqx + (x0*x3) * hqy
  have hLaRd : (-x3 * y0 - -x0 * y3) * (-y3 * x2 + y2 * x3) = 0 := by
    linear_combination (x3*y3) * hb + (-y3^2) * hqx + (-x3^2) * hqy
  have hLbRc : (-x3 * y1 + -x0 * y2) * (y0 * x2 + y1 * x3) = 0 := by
    linear_combination (-x3*y1) * hb + (-y0*y2) * hqx + (x1*x3) * hqy
  have hLbRd : (-x3 * y1 + -x0 * y2) * (-y3 * x2 + y2 * x3) = 0 := by
    linear_combination (-x3*y2) * hb + (y2*y3) * hqx + (x2*x3) * hqy
  have hLcRa : (x2 * y0 - -x1 * y3) * (y0 * x1 + y1 * -x0) = 0 := by
    linear_combination (x1*y0) * hb + (-y0*y1) * hqx + (-x0*x1) * hqy
  have hLcRb : (x2 * y0 - -x1 * y3) * (-y3 * x1 + y2 * -x0) = 0 := by
    linear_combination (-x1*y3) * hb + (-y0*y2) * hqx + (x1*x3) * hqy
  have hLdRa : (x2 * y1 + -x1 * y2) * (y0 * x1 + y1 * -x0) = 0 := by
    linear_combination (x1*y1) * hb + (-y1^2) * hqx + (-x1^2) * hqy
  have hLdRb : (x2 * y1 + -x1 * y2) * (-y3 * x1 + y2 * -x0) = 0 := by
    linear_combination (x1*y2) * hb + (-y1*y2) * hqx + (-x1*x2) * hqy
  have hLcRc : (x2 * y0 - -x1 * y3) * (y0 * x2 + y1 * x3) = 0 := by
    linear_combination (x2*y0) * hb + (-y0*y2) * hqx + (x1*x3) * hqy
  have hLcRd : (x2 * y0 - -x1 * y3) * (-y3 * x2 + y2 * x3) = 0 := by
    linear_combination (-x2*y3) * hb + (y2*y3) * hqx + (x2*x3) * hqy
  have hLdRc : (x2 * y1 + -x1 * y2) * (y0 * x2 + y1 * x3) = 0 := by
    linear_combination (x2*y1) * hb + (-y1*y2) * hqx + (-x1*x2) * hqy
  have hLdRd : (x2 * y1 + -x1 * y2) * (-y3 * x2 + y2 * x3) = 0 := by
    linear_combination (x2*y2) * hb + (-y2^2) * hqx + (-x2^2) * hqy
  change ((-x3 * y0 - -x0 * y3) = 0 ∧ (-x3 * y1 + -x0 * y2) = 0) ∧ ((x2 * y0 - -x1 * y3) = 0 ∧ (x2 * y1 + -x1 * y2) = 0) ∨
    ((y0 * x1 + y1 * -x0) = 0 ∧ (-y3 * x1 + y2 * -x0) = 0) ∧ ((y0 * x2 + y1 * x3) = 0 ∧ (-y3 * x2 + y2 * x3) = 0)
  by_cases h1 : (-x3 * y0 - -x0 * y3) = 0
  · by_cases h2 : (-x3 * y1 + -x0 * y2) = 0
    · by_cases h3 : (x2 * y0 - -x1 * y3) = 0
      · by_cases h4 : (x2 * y1 + -x1 * y2) = 0
        · exact Or.inl ⟨⟨h1, h2⟩, h3, h4⟩
        · exact Or.inr ⟨⟨(mul_eq_zero.mp hLdRa).resolve_left h4, (mul_eq_zero.mp hLdRb).resolve_left h4⟩,
            (mul_eq_zero.mp hLdRc).resolve_left h4, (mul_eq_zero.mp hLdRd).resolve_left h4⟩
      · exact Or.inr ⟨⟨(mul_eq_zero.mp hLcRa).resolve_left h3, (mul_eq_zero.mp hLcRb).resolve_left h3⟩,
          (mul_eq_zero.mp hLcRc).resolve_left h3, (mul_eq_zero.mp hLcRd).resolve_left h3⟩
    · exact Or.inr ⟨⟨(mul_eq_zero.mp hLbRa).resolve_left h2, (mul_eq_zero.mp hLbRb).resolve_left h2⟩,
        (mul_eq_zero.mp hLbRc).resolve_left h2, (mul_eq_zero.mp hLbRd).resolve_left h2⟩
  · exact Or.inr ⟨⟨(mul_eq_zero.mp hLaRa).resolve_left h1, (mul_eq_zero.mp hLaRb).resolve_left h1⟩,
      (mul_eq_zero.mp hLaRc).resolve_left h1, (mul_eq_zero.mp hLaRd).resolve_left h1⟩

/-- The kernel vectors of a point of the quadric annihilate it. -/
theorem self_left (v : Pt K) (hv : q v = 0) :
    LeftP (-v.y2, -v.x1) v ∧ LeftP (v.y1, -v.x2) v := by
  obtain ⟨x0, x1, x2, x3⟩ := v
  have hq : x0 * x2 + x1 * x3 = 0 := hv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change -x3 * x0 - -x0 * x3 = 0
    ring
  · change -x3 * x1 + -x0 * x2 = 0
    linear_combination -hq
  · change x2 * x0 - -x1 * x3 = 0
    linear_combination hq
  · change x2 * x1 + -x1 * x2 = 0
    ring

theorem self_right (v : Pt K) (hv : q v = 0) :
    RightP (v.x2, -v.x1) v ∧ RightP (v.y1, v.y2) v := by
  obtain ⟨x0, x1, x2, x3⟩ := v
  have hq : x0 * x2 + x1 * x3 = 0 := hv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change x0 * x1 + x1 * -x0 = 0
    ring
  · change -x3 * x1 + x2 * -x0 = 0
    linear_combination -hq
  · change x0 * x2 + x1 * x3 = 0
    exact hq
  · change -x3 * x2 + x2 * x3 = 0
    ring

theorem leftP_of_smul (c : K) (hc : c ≠ 0) (k : K × K) (w : Pt K)
    (h : LeftP (c * k.1, c * k.2) w) : LeftP k w := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have h3 : c * (k.1 * w.x1 - k.2 * w.y2) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left hc
  · have h3 : c * (k.1 * w.x2 + k.2 * w.y1) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left hc

theorem rightP_of_smul (c : K) (hc : c ≠ 0) (k : K × K) (w : Pt K)
    (h : RightP (c * k.1, c * k.2) w) : RightP k w := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have h3 : c * (w.x1 * k.1 + w.x2 * k.2) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left hc
  · have h3 : c * (-w.y2 * k.1 + w.y1 * k.2) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left hc

/-! ### The field with 5 elements -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The six points of the projective line over `F₅`. -/
def dir : Fin 6 → ZMod 5 × ZMod 5 := ![(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)]

/-- The zero point. -/
def IsZero (v : Pt (ZMod 5)) : Prop := v.x1 = 0 ∧ v.x2 = 0 ∧ v.y1 = 0 ∧ v.y2 = 0

theorem left_dir : ∀ x0 x1 x2 x3 : ZMod 5, x0 * x2 + x1 * x3 = 0 →
    ¬(x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0) →
    ∃ k : Fin 6, ∃ c : ZMod 5, c ≠ 0 ∧
      ((-x3 = c * (dir k).1 ∧ -x0 = c * (dir k).2) ∨
        (x2 = c * (dir k).1 ∧ -x1 = c * (dir k).2)) := by
  decide +kernel

theorem right_dir : ∀ x0 x1 x2 x3 : ZMod 5, x0 * x2 + x1 * x3 = 0 →
    ¬(x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0) →
    ∃ k : Fin 6, ∃ c : ZMod 5, c ≠ 0 ∧
      ((x1 = c * (dir k).1 ∧ -x0 = c * (dir k).2) ∨
        (x2 = c * (dir k).1 ∧ x3 = c * (dir k).2)) := by
  decide +kernel

theorem left_unique : ∀ x0 x1 x2 x3 : ZMod 5, ¬(x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0) →
    ∀ k k' : Fin 6,
      ((dir k).1 * x0 - (dir k).2 * x3 = 0 ∧ (dir k).1 * x1 + (dir k).2 * x2 = 0) →
      ((dir k').1 * x0 - (dir k').2 * x3 = 0 ∧ (dir k').1 * x1 + (dir k').2 * x2 = 0) →
      k = k' := by
  decide +kernel

theorem right_unique : ∀ x0 x1 x2 x3 : ZMod 5, ¬(x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0) →
    ∀ k k' : Fin 6,
      (x0 * (dir k).1 + x1 * (dir k).2 = 0 ∧ -x3 * (dir k).1 + x2 * (dir k).2 = 0) →
      (x0 * (dir k').1 + x1 * (dir k').2 = 0 ∧ -x3 * (dir k').1 + x2 * (dir k').2 = 0) →
      k = k' := by
  decide +kernel

/-- A nonzero point of the quadric and a point annihilated by its left kernel lie on a common
line `LeftP (dir k)`. -/
theorem exists_left (v w : Pt (ZMod 5)) (hv : q v = 0) (hne : ¬IsZero v)
    (h : LeftP (-v.y2, -v.x1) w ∧ LeftP (v.y1, -v.x2) w) :
    ∃ k : Fin 6, LeftP (dir k) v ∧ LeftP (dir k) w := by
  obtain ⟨k, c, hc, hcase⟩ := left_dir v.x1 v.x2 v.y1 v.y2 hv hne
  have hs := self_left v hv
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨k, leftP_of_smul c hc _ v ?_, leftP_of_smul c hc _ w ?_⟩
    · rw [← h1, ← h2]
      exact hs.1
    · rw [← h1, ← h2]
      exact h.1
  · refine ⟨k, leftP_of_smul c hc _ v ?_, leftP_of_smul c hc _ w ?_⟩
    · rw [← h1, ← h2]
      exact hs.2
    · rw [← h1, ← h2]
      exact h.2

theorem exists_right (v w : Pt (ZMod 5)) (hv : q v = 0) (hne : ¬IsZero v)
    (h : RightP (v.x2, -v.x1) w ∧ RightP (v.y1, v.y2) w) :
    ∃ k : Fin 6, RightP (dir k) v ∧ RightP (dir k) w := by
  obtain ⟨k, c, hc, hcase⟩ := right_dir v.x1 v.x2 v.y1 v.y2 hv hne
  have hs := self_right v hv
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨k, rightP_of_smul c hc _ v ?_, rightP_of_smul c hc _ w ?_⟩
    · rw [← h1, ← h2]
      exact hs.1
    · rw [← h1, ← h2]
      exact h.1
  · refine ⟨k, rightP_of_smul c hc _ v ?_, rightP_of_smul c hc _ w ?_⟩
    · rw [← h1, ← h2]
      exact hs.2
    · rw [← h1, ← h2]
      exact h.2

theorem leftP_zero (k : ZMod 5 × ZMod 5) (v : Pt (ZMod 5)) (h : IsZero v) : LeftP k v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [LeftP, h1, h2, h3, h4]

theorem rightP_zero (k : ZMod 5 × ZMod 5) (v : Pt (ZMod 5)) (h : IsZero v) : RightP k v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [RightP, h1, h2, h3, h4]

/-- **A family of pairwise orthogonal points of the quadric over `F₅` lies on one of the 12
lines.** -/
theorem exists_line {ι : Type*} (x : ι → Pt (ZMod 5)) (hq : ∀ t, q (x t) = 0)
    (hb : ∀ s t, b (x s) (x t) = 0) :
    (∃ k : Fin 6, ∀ t, LeftP (dir k) (x t)) ∨ (∃ k : Fin 6, ∀ t, RightP (dir k) (x t)) := by
  by_cases hall : ∀ t, IsZero (x t)
  · exact Or.inl ⟨0, fun t => leftP_zero _ _ (hall t)⟩
  · push Not at hall
    obtain ⟨t₀, h0⟩ := hall
    obtain ⟨k0, hk0, -⟩ := exists_left (x t₀) (x t₀) (hq t₀) h0 (self_left _ (hq t₀))
    obtain ⟨k0', hk0', -⟩ := exists_right (x t₀) (x t₀) (hq t₀) h0 (self_right _ (hq t₀))
    have pair : ∀ s t, ¬IsZero (x s) →
        (∃ k, LeftP (dir k) (x s) ∧ LeftP (dir k) (x t)) ∨
          (∃ k, RightP (dir k) (x s) ∧ RightP (dir k) (x t)) := by
      intro s t hs
      rcases left_or_right (x s) (x t) (hq s) (hq t) (hb s t) with h | h
      · exact Or.inl (exists_left _ _ (hq s) hs h)
      · exact Or.inr (exists_right _ _ (hq s) hs h)
    by_cases hL : ∀ t, LeftP (dir k0) (x t)
    · exact Or.inl ⟨k0, hL⟩
    · right
      refine ⟨k0', fun t => ?_⟩
      by_contra hR
      push Not at hL
      obtain ⟨t₁, h1⟩ := hL
      have hne1 : ¬IsZero (x t₁) := fun hz => h1 (leftP_zero _ _ hz)
      have hne2 : ¬IsZero (x t) := fun hz => hR (rightP_zero _ _ hz)
      have hR1 : RightP (dir k0') (x t₁) := by
        rcases pair t₀ t₁ h0 with ⟨k, ha, hb'⟩ | ⟨k, ha, hb'⟩
        · have hk := left_unique _ _ _ _ h0 k k0 ha hk0
          rw [hk] at hb'
          exact absurd hb' h1
        · have hk := right_unique _ _ _ _ h0 k k0' ha hk0'
          rw [hk] at hb'
          exact hb'
      have hL2 : LeftP (dir k0) (x t) := by
        rcases pair t₀ t h0 with ⟨k, ha, hb'⟩ | ⟨k, ha, hb'⟩
        · have hk := left_unique _ _ _ _ h0 k k0 ha hk0
          rw [hk] at hb'
          exact hb'
        · have hk := right_unique _ _ _ _ h0 k k0' ha hk0'
          rw [hk] at hb'
          exact absurd hb' hR
      rcases pair t₁ t hne1 with ⟨k, ha, hb'⟩ | ⟨k, ha, hb'⟩
      · have hk := left_unique _ _ _ _ hne2 k k0 hb' hL2
        rw [hk] at ha
        exact h1 ha
      · have hk := right_unique _ _ _ _ hne1 k k0' ha hR1
        rw [hk] at hb'
        exact hR hb'

end SRG88O5O11.Ruling
