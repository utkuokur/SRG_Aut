import KovalSRG69.Catalogue.Checks

/-!
# Generic tests

A test `t = (q0, conds)` on a vector `x` with norm `q` says `q = q0` and `∑_a x_a h_a = s` for every condition
`(h, s) ∈ conds` (`TestSem`).  Linear tests of the chain and key tests are both of this form.  `packTest` packs a test
for `linFast`; `linFast_iff` says that the packed test on the packed vector of `x` is exactly `TestSem`.
-/

namespace KovalSRG69.Catalogue

open Finset

namespace RowData

variable (R : RowData)

/-- `∑_{a<n} x_a h_a`. -/
def condVal (h : List ℤ) (x : ℕ → ℤ) : ℤ := ∑ a ∈ range R.n, x a * h.getD a 0

/-- The meaning of a test. -/
def TestSem (t : ℕ × List (List ℤ × ℤ)) (x : ℕ → ℤ) (q : ℕ) : Prop :=
  q = t.1 ∧ ∀ c ∈ t.2, R.condVal c.1 x = c.2

/-- A packed condition `(M, cpos, cneg)`: `M = packRev (h + OFF2)`, `cpos - cneg = s + OFF ∑ h`. -/
def packCond (c : List ℤ × ℤ) : ℕ × ℕ × ℕ :=
  (R.toSetup.packRev fun a => (c.1.getD a 0 + R.OFF2).toNat,
    (c.2 + R.OFF * ∑ a ∈ range R.n, c.1.getD a 0).toNat, (-(c.2 + R.OFF * ∑ a ∈ range R.n, c.1.getD a 0)).toNat)

/-- A packed test. -/
def packTest (t : ℕ × List (List ℤ × ℤ)) : ℕ × List (ℕ × ℕ × ℕ) := (t.1, t.2.map R.packCond)

/-- The entries of a condition are in `[-OFF2, OFF2)`. -/
def CondBounded (c : List ℤ × ℤ) : Prop := ∀ a < R.n, 0 ≤ c.1.getD a 0 + R.OFF2 ∧ c.1.getD a 0 + R.OFF2 < 2 * R.OFF2

variable {R}

/-- The packed field of a condition: `∑ (x_a + OFF)(h_a + OFF2) = ∑ x_a h_a + OFF2 σ + OFF ∑ h_a`. -/
theorem fieldCond_eq (hs : R.StaticOK) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) (c : List ℤ × ℤ)
    (hc : R.CondBounded c) :
    ((R.fieldOf (R.packCond c).1 (R.toSetup.packFrom 0 x) : ℕ) : ℤ) =
      R.condVal c.1 x + R.OFF2 * ((R.fieldOf R.ONES (R.toSetup.packFrom 0 x) : ℕ) : ℤ) +
        R.OFF * ∑ a ∈ range R.n, c.1.getD a 0 := by
  have h := Setup.dot_packFrom (S := R.toSetup) x hx (fun a => (c.1.getD a 0 + R.OFF2).toNat) (2 * R.OFF2)
    (fun a ha => by have := hc a ha; omega) hs.carry2
  simp only [toSetup_n, toSetup_F, toSetup_OFF] at h
  rw [fieldOf_eq, packCond, h, sigma_eq hs x hx]
  push_cast
  rw [Nat.Ico_zero_eq_range, condVal, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hb := hc a (by simpa using ha)
  have hxa := (hx a (by simpa using ha)).1
  simp only [toSetup_OFF] at hxa
  rw [Int.toNat_of_nonneg hxa.le, Int.toNat_of_nonneg hb.1]
  ring

theorem condFast_iff (hs : R.StaticOK) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) (c : List ℤ × ℤ)
    (hc : R.CondBounded c) :
    Nat.add (Nat.mod (Nat.div (Nat.mul (R.toSetup.packFrom 0 x) (R.packCond c).1) (2 ^ (R.F * (R.n - 1))))
        (2 ^ R.F)) (R.packCond c).2.2 =
      Nat.add (Nat.mul R.OFF2 (R.fieldOf R.ONES (R.toSetup.packFrom 0 x))) (R.packCond c).2.1 ↔
      R.condVal c.1 x = c.2 := by
  have hf := fieldCond_eq hs x hx c hc
  have hcc : (((R.packCond c).2.1 : ℕ) : ℤ) - ((R.packCond c).2.2 : ℕ) =
      c.2 + R.OFF * ∑ a ∈ range R.n, c.1.getD a 0 := Int.toNat_sub_toNat_neg _
  have hfo : R.fieldOf (R.packCond c).1 (R.toSetup.packFrom 0 x) =
      Nat.mod (Nat.div (Nat.mul (R.toSetup.packFrom 0 x) (R.packCond c).1) (2 ^ (R.F * (R.n - 1)))) (2 ^ R.F) := rfl
  rw [← hfo]
  constructor
  · intro h
    have h' : ((R.fieldOf (R.packCond c).1 (R.toSetup.packFrom 0 x) + (R.packCond c).2.2 : ℕ) : ℤ) =
        ((R.OFF2 * R.fieldOf R.ONES (R.toSetup.packFrom 0 x) + (R.packCond c).2.1 : ℕ) : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq] at h; rw [h]
    push_cast at h'
    linarith
  · intro h
    have : ((R.fieldOf (R.packCond c).1 (R.toSetup.packFrom 0 x) + (R.packCond c).2.2 : ℕ) : ℤ) =
        ((R.OFF2 * R.fieldOf R.ONES (R.toSetup.packFrom 0 x) + (R.packCond c).2.1 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this

/-- The packed test is exactly the test. -/
theorem linFast_iff (hs : R.StaticOK) (hO : R.ONESv = R.ONES) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x)
    (t : ℕ × List (List ℤ × ℤ)) (ht : ∀ c ∈ t.2, R.CondBounded c) (q : ℕ) :
    linFast (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv (R.packTest t) (R.toSetup.packFrom 0 x) q = true ↔
      R.TestSem t x q := by
  rw [hO]
  simp only [linFast, packTest, Bool.and_eq_true, Nat.beq_eq, condsOK, List.all_map, List.all_eq_true,
    Function.comp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => (condFast_iff hs x hx c (ht c hc)).1 (h2 c hc)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => (condFast_iff hs x hx c (ht c hc)).2 (h2 c hc)⟩

end RowData

end KovalSRG69.Catalogue
