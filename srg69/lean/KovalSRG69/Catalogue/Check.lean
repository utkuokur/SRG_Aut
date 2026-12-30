import KovalSRG69.Catalogue.RowData

/-!
# The tests on packed records

For a row `R`, the base vectors `b_j` (rows of `R.base`) with `h_j = G b_j` (rows of `R.hvec`) are packed as
`M j = packRev (h_j + OFF2)`.  For the packed vector `P` of `v` (with all coordinates in `(-OFF, OFF)`),
`fieldOf (M j) P = Bf v b_j + OFF2 σ(P) + OFF H_j`, where `σ(P) = ∑ (v_a + OFF)` is read off with `ONES`
(`field_eq`).  So the linear test of level `i` (`linOK`), a comparison of natural numbers, says exactly
`Q v = q_i` and `Bf v b_j = Bf b_i b_j` for `j < i` (`linOK_iff`).
-/

namespace KovalSRG69.Catalogue

open Finset

namespace RowData

variable (R : RowData)

/-- `(X * M / 2^(F (n-1))) % 2^F`. -/
def fieldOf (M X : ℕ) : ℕ := Nat.mod (Nat.div (Nat.mul X M) (2 ^ (R.F * (R.n - 1)))) (2 ^ R.F)

theorem fieldOf_eq (M X : ℕ) : R.fieldOf M X = X * M / 2 ^ (R.F * (R.n - 1)) % 2 ^ R.F := rfl

/-- The packed reversed all-ones vector (`σ`). -/
def ONES : ℕ := R.toSetup.packRev fun _ => 1

/-- The packed reversed `h_j + OFF2`. -/
def Mvec (j : ℕ) : ℕ := R.toSetup.packRev fun a => (lget R.hvec j a + R.OFF2).toNat

/-- `H_j = ∑_a h_j a`. -/
def Hsum (j : ℕ) : ℤ := ∑ a ∈ range R.n, lget R.hvec j a

/-- `β i j = ∑_a b_i a h_j a`. -/
def beta (i j : ℕ) : ℤ := ∑ a ∈ range R.n, lget R.base i a * lget R.hvec j a

/-- The target of the condition `Bf v b_j = β i j`: `cpos - cneg = β i j + OFF H_j`. -/
def cpos (i j : ℕ) : ℕ := (R.beta i j + R.OFF * R.Hsum j).toNat

def cneg (i j : ℕ) : ℕ := (-(R.beta i j + R.OFF * R.Hsum j)).toNat

/-- One condition: `fieldOf (M j) P + cneg = OFF2 σ + cpos`. -/
def condOK (i j P σ : ℕ) : Bool :=
  Nat.beq (Nat.add (R.fieldOf (R.Mvec j) P) (R.cneg i j)) (Nat.add (Nat.mul R.OFF2 σ) (R.cpos i j))

/-- The linear test of level `i` for the packed vector `P` of norm `q`. -/
def linOK (i P q : ℕ) : Bool :=
  Nat.beq q (R.beta i i).toNat && (List.range i).all fun j => R.condOK i j P (R.fieldOf R.ONES P)

/-- The vector `v` of `x` (`ℕ`-indexed) as a vector over `Fin n`. -/
def vecOf (x : ℕ → ℤ) : Fin R.n → ℤ := fun a => x a

/-- The base vector `b_i`. -/
def b (i : ℕ) : Fin R.n → ℤ := fun a => lget R.base i a

/-- The facts which the static check provides. -/
structure StaticOK : Prop where
  valid : R.toSetup.Valid
  represents : R.toSetup.Represents R.G
  hvec : ∀ j < R.n, ∀ a : Fin R.n, lget R.hvec j a = (R.G.mulVec (R.b j)) a
  hvecBound : ∀ j < R.n, ∀ a < R.n, 0 ≤ lget R.hvec j a + R.OFF2 ∧ lget R.hvec j a + R.OFF2 < 2 * R.OFF2
  carry2 : R.n * (2 * R.OFF) * (2 * R.OFF2) < 2 ^ R.F
  offPos : 0 < R.OFF

variable {R}

theorem bf_eq (hs : R.StaticOK) (x : ℕ → ℤ) (j : ℕ) (hj : j < R.n) :
    Bf R.G (R.vecOf x) (R.b j) = ∑ a ∈ range R.n, x a * lget R.hvec j a := by
  unfold Bf
  rw [← Fin.sum_univ_eq_sum_range (fun a => x a * lget R.hvec j a)]
  simp only [dotProduct, vecOf]
  exact Finset.sum_congr rfl fun a _ => by rw [hs.hvec j hj a]

/-- The digit sum `σ` of a packed vector. -/
theorem sigma_eq (hs : R.StaticOK) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) :
    ((R.fieldOf R.ONES (R.toSetup.packFrom 0 x) : ℕ) : ℤ) = ∑ a ∈ range R.n, (x a + R.OFF) := by
  have h := Setup.dot_packFrom (S := R.toSetup) x hx (fun _ => 1) 1 (fun _ _ => le_rfl)
    (by have := hs.carry2; have : 1 ≤ 2 * R.OFF2 := by
          have := hs.hvecBound 0 hs.valid.npos 0 hs.valid.npos; omega
        calc R.n * (2 * R.OFF) * 1 ≤ R.n * (2 * R.OFF) * (2 * R.OFF2) := Nat.mul_le_mul_left _ this
          _ < 2 ^ R.F := hs.carry2)
  simp only [toSetup_n, toSetup_F, toSetup_OFF] at h
  rw [fieldOf_eq, ONES, h]
  push_cast
  rw [Nat.Ico_zero_eq_range]
  exact Finset.sum_congr rfl fun a ha => by
    have hxa := (hx a (by simpa using ha)).1
    simp only [toSetup_OFF] at hxa
    rw [mul_one, Int.toNat_of_nonneg hxa.le]

/-- The field of the base vector `b_j`. -/
theorem field_eq (hs : R.StaticOK) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) (j : ℕ) (hj : j < R.n) :
    ((R.fieldOf (R.Mvec j) (R.toSetup.packFrom 0 x) : ℕ) : ℤ) =
      Bf R.G (R.vecOf x) (R.b j) + R.OFF2 * ((R.fieldOf R.ONES (R.toSetup.packFrom 0 x) : ℕ) : ℤ) +
        R.OFF * R.Hsum j := by
  have h := Setup.dot_packFrom (S := R.toSetup) x hx (fun a => (lget R.hvec j a + R.OFF2).toNat) (2 * R.OFF2)
    (fun a ha => by have := hs.hvecBound j hj a ha; omega) hs.carry2
  simp only [toSetup_n, toSetup_F, toSetup_OFF] at h
  rw [fieldOf_eq, Mvec, h, sigma_eq hs x hx, bf_eq hs x j hj]
  push_cast
  rw [Nat.Ico_zero_eq_range, Hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hb := hs.hvecBound j hj a (by simpa using ha)
  have hxa := (hx a (by simpa using ha)).1
  simp only [toSetup_OFF] at hxa
  rw [Int.toNat_of_nonneg hxa.le, Int.toNat_of_nonneg hb.1]
  ring

theorem condOK_iff (hs : R.StaticOK) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) (i j : ℕ) (hj : j < R.n) :
    R.condOK i j (R.toSetup.packFrom 0 x) (R.fieldOf R.ONES (R.toSetup.packFrom 0 x)) = true ↔
      Bf R.G (R.vecOf x) (R.b j) = R.beta i j := by
  unfold condOK
  rw [Nat.beq_eq]
  have hf := field_eq hs x hx j hj
  have hc : ((R.cpos i j : ℕ) : ℤ) - (R.cneg i j : ℕ) = R.beta i j + R.OFF * R.Hsum j :=
    Int.toNat_sub_toNat_neg _
  constructor
  · intro h
    have h' : ((R.fieldOf (R.Mvec j) (R.toSetup.packFrom 0 x) + R.cneg i j : ℕ) : ℤ) =
        ((R.OFF2 * R.fieldOf R.ONES (R.toSetup.packFrom 0 x) + R.cpos i j : ℕ) : ℤ) := by
      simp only [Nat.add_eq, Nat.mul_eq] at h; rw [h]
    push_cast at h'
    linarith
  · intro h
    have : ((R.fieldOf (R.Mvec j) (R.toSetup.packFrom 0 x) + R.cneg i j : ℕ) : ℤ) =
        ((R.OFF2 * R.fieldOf R.ONES (R.toSetup.packFrom 0 x) + R.cpos i j : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this

/-- The linear test of level `i` on the record of `x`: the norm is `q_i` and the inner products with
`b_0, …, b_{i-1}` are those of `b_i`. -/
theorem linOK_iff (hs : R.StaticOK) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) (i : ℕ) (hi : i ≤ R.n)
    (hβ : 0 ≤ R.beta i i) (q : ℕ) (hq : (q : ℤ) = Q R.G (R.vecOf x)) :
    R.linOK i (R.toSetup.packFrom 0 x) q = true ↔
      Q R.G (R.vecOf x) = R.beta i i ∧ ∀ j < i, Bf R.G (R.vecOf x) (R.b j) = R.beta i j := by
  unfold linOK
  rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← hq, h1, Int.toNat_of_nonneg hβ], fun j hj => ?_⟩
    exact (condOK_iff hs x hx i j (by omega)).1 (h2 j (List.mem_range.2 hj))
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1] at hq; omega, fun j hj => ?_⟩
    exact (condOK_iff hs x hx i j (by have := List.mem_range.1 hj; omega)).2 (h2 j (List.mem_range.1 hj))

end RowData

end KovalSRG69.Catalogue
