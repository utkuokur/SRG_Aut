import KovalSRG69.Catalogue.Keys

/-!
# Integrality tests

An automorphism `g` fixing `b_0, …, b_{i-1}` is an integer matrix.  If `d y = ∑_{j ≤ i} c_j b_j` for an integer vector
`y`, then `d (g y) = ∑_{j < i} c_j b_j + c_i (g b_i)`, so `d` divides every coordinate of
`∑_{j < i} c_j b_j + c_i (g b_i)` (`smul_intOK`).  A candidate `u` for `g b_i` which fails this is not in the orbit of
`b_i`.  Such tests exist when `b_0, …, b_i` span a sublattice which is not saturated, for instance at the last level
when the base has index `d > 1` (the rows whose vectors of norm at most 3 span a sublattice of index `> 1`).
-/

namespace KovalSRG69.Catalogue

open Finset Matrix

namespace RowData

variable (R : RowData)

/-- The integrality tests of level `i`. -/
def intsOf (i : ℕ) : List (List ℤ × ℕ) := ((R.ints.find? fun e => e.1 == i).map Prod.snd).getD []

/-- The integrality condition of a vector `v` at level `i`. -/
def IntOK (i : ℕ) (v : Fin R.n → ℤ) : Prop :=
  ∀ t ∈ R.intsOf i, ∀ a : Fin R.n, (t.2 : ℤ) ∣ (∑ j ∈ range i, t.1.getD j 0 * lget R.base j a) + t.1.getD i 0 * v a

/-- The integrality condition of the list `v` (for the kernel). -/
def intOKL (i : ℕ) (v : List ℤ) : Bool :=
  (R.intsOf i).all fun t => (List.range R.n).all fun a =>
    decide ((t.2 : ℤ) ∣ Int.add (dotN i t.1 (col R.base a)) (Int.mul (t.1.getD i 0) (v.getD a 0)))

/-- The check of the tests: `d > 0` and `d ∣ ∑_{j ≤ i} c_j b_j`. -/
def intsB : Bool :=
  R.ints.all fun e => decide (e.1 < R.n) && e.2.all fun t =>
    decide (0 < t.2) && (List.range R.n).all fun a => decide ((t.2 : ℤ) ∣ dotN (e.1 + 1) t.1 (col R.base a))

variable {R}

theorem dotN_col (i : ℕ) (c : List ℤ) (a : ℕ) :
    dotN i c (col R.base a) = ∑ j ∈ range i, c.getD j 0 * lget R.base j a := by
  rw [dotN_eq, lsum_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [col_getD]

theorem intOKL_iff (i : ℕ) (v : List ℤ) :
    R.intOKL i v = true ↔ ∀ t ∈ R.intsOf i, ∀ a : Fin R.n,
      (t.2 : ℤ) ∣ (∑ j ∈ range i, t.1.getD j 0 * lget R.base j a) + t.1.getD i 0 * v.getD a 0 := by
  simp only [intOKL, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h t ht a
    have := h t ht a a.2
    rwa [show Int.add (dotN i t.1 (col R.base a)) (Int.mul (t.1.getD i 0) (v.getD a 0)) =
      dotN i t.1 (col R.base a) + t.1.getD i 0 * v.getD a 0 from rfl, dotN_col] at this
  · intro h t ht a ha
    have := h t ht ⟨a, ha⟩
    rwa [show Int.add (dotN i t.1 (col R.base a)) (Int.mul (t.1.getD i 0) (v.getD a 0)) =
      dotN i t.1 (col R.base a) + t.1.getD i 0 * v.getD a 0 from rfl, dotN_col]

/-- The tests of a level hold for `b_i`. -/
theorem intsOf_spec (h : R.intsB = true) (i : ℕ) :
    ∀ t ∈ R.intsOf i, ∀ a : Fin R.n, (t.2 : ℤ) ∣ ∑ j ∈ range (i + 1), t.1.getD j 0 * lget R.base j a := by
  intro t ht a
  unfold intsOf at ht
  cases hf : R.ints.find? (fun e => e.1 == i) with
  | none => simp [hf] at ht
  | some e =>
    simp only [hf, Option.map_some, Option.getD_some] at ht
    have he := List.mem_of_find?_eq_some hf
    have hei : e.1 = i := by simpa using List.find?_some hf
    simp only [intsB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
    have := (h e he).2 t ht
    rw [← dotN_col, ← hei]
    exact this.2 a a.2

/-- **The orbit of `b_i` passes the integrality tests.** -/
theorem smul_intOK (h : R.intsB = true) (i : ℕ) (g : autGroup R.G)
    (hg : g ∈ stabUpTo (G := autGroup R.G) R.b i) : R.IntOK i (g • R.b i) := by
  intro t ht a
  set A := ((g : GL (Fin R.n) ℤ) : Matrix (Fin R.n) (Fin R.n) ℤ) with hA
  set s : Fin R.n → ℤ := ∑ j ∈ range (i + 1), t.1.getD j 0 • R.b j with hsdef
  have hsa : ∀ a, s a = ∑ j ∈ range (i + 1), t.1.getD j 0 * lget R.base j a := fun a => by
    simp [hsdef, Finset.sum_apply, b]
  have hdiv : ∀ a, (t.2 : ℤ) ∣ s a := fun a => by rw [hsa]; exact intsOf_spec h i t ht a
  set y : Fin R.n → ℤ := fun a => s a / t.2 with hy
  have hsy : s = (t.2 : ℤ) • y := by
    funext a; simp only [hy, Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (hdiv a)).symm
  have hAs : A *ᵥ s = (∑ j ∈ range i, t.1.getD j 0 • R.b j) + t.1.getD i 0 • (g • R.b i) := by
    rw [hsdef, Matrix.mulVec_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Matrix.mulVec_smul]
      have := hg j (Finset.mem_range.1 hj)
      rw [aut_smul_def] at this
      rw [this]
    · rw [Matrix.mulVec_smul, aut_smul_def]
  have hcoord := congrFun hAs a
  rw [hsy, Matrix.mulVec_smul] at hcoord
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply] at hcoord
  have : (∑ j ∈ range i, t.1.getD j 0 * lget R.base j a) + t.1.getD i 0 * (g • R.b i) a =
      (t.2 : ℤ) * (A *ᵥ y) a := by
    rw [hcoord]; simp [b]
  rw [this]
  exact Dvd.intro _ rfl

end RowData

end KovalSRG69.Catalogue
