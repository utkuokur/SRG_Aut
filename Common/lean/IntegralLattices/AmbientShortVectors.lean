import IntegralLattices.D16Overlattice

/-!
# Short vectors of `E8 ⊕ E8` and `D16⁺`

* `E8 ⊕ E8` (`e8e8` with the form `e8e8Form`): a vector of norm 2 is a root of one factor
  (`roots_prod`).
* `D16⁺`: every vector lies in `D16` or in `half + D16` (`d16plus_decomp`); the vectors of the
  second kind have norm at least 4 (`half_norm_ge_four`), so the roots are those of `D16`
  (`mem_dLattice_of_d16plus_root`).
-/

namespace IntegralLattices.AmbientShortVectors

open LinearMap (BilinForm)
open RootLatticeD E8Lattice IntegerSphereTwo IntegralLatticeRoots
open scoped BigOperators

/-! ### Integer vectors and their casts -/

section IntegerVectors

variable {ι : Type*}

/-- The rational vector with the same entries as an integer vector. -/
def castVec (y : ι → ℤ) : ι → ℚ := fun i => (y i : ℚ)

theorem castVec_apply (y : ι → ℤ) (i : ι) : castVec y i = y i := rfl

end IntegerVectors

/-! ### Half-integer vectors: the norm bound -/

section HalfInteger

theorem quarter_le_half_sq (k : ℤ) : (1/4 : ℚ) ≤ ((k : ℚ) + 1/2) * (k + 1/2) := by
  have h0 : (0 : ℤ) ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h <;> nlinarith
  have h0q : (0 : ℚ) ≤ k * (k + 1) := by exact_mod_cast h0
  nlinarith

variable {ι : Type*} [Fintype ι]

/-- A half-integer vector on `ι` has norm at least `|ι| / 4`. -/
theorem half_norm_ge (x : ι → ℚ) (k : ι → ℤ) (hk : ∀ i, x i = k i + 1/2) :
    (Fintype.card ι : ℚ) / 4 ≤ ∑ i, x i * x i := by
  have h : ∑ _i : ι, (1/4 : ℚ) ≤ ∑ i, x i * x i :=
    Finset.sum_le_sum (fun i _ => by rw [hk i]; exact quarter_le_half_sq (k i))
  simpa [Finset.sum_const, Finset.card_univ, div_eq_mul_inv] using h

end HalfInteger

/-! ### Rational vectors of the lattices -/

section LatticeVectors

variable {n : ℕ}

theorem dotForm_self_nonneg (x : E n) : 0 ≤ dotForm n x x := by
  rw [dotForm_apply]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem eq_zero_of_dotForm_self (x : E n) (h : dotForm n x x = 0) : x = 0 := by
  rw [dotForm_apply] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h
  funext i
  exact mul_self_eq_zero.mp (h' i (Finset.mem_univ i))

end LatticeVectors

/-! ### Roots of `E8 ⊕ E8` -/

section TwoE8

/-- The concrete `E8 ⊕ E8`: the product lattice inside `E 8 × E 8`. -/
abbrev e8e8 : Submodule ℤ (E 8 × E 8) := e8Lattice.prod e8Lattice

/-- The block form `dotForm 8 ⊕ dotForm 8` on `E 8 × E 8`. -/
abbrev e8e8Form : BilinForm ℚ (E 8 × E 8) := LatticeProduct.prodForm (dotForm 8) (dotForm 8)

theorem mem_e8e8 (x : E 8 × E 8) : x ∈ e8e8 ↔ x.1 ∈ e8Lattice ∧ x.2 ∈ e8Lattice :=
  Submodule.mem_prod

theorem e8e8Form_apply (x y : E 8 × E 8) :
    e8e8Form x y = dotForm 8 x.1 y.1 + dotForm 8 x.2 y.2 := rfl

theorem e8e8Form_self (x : E 8 × E 8) :
    e8e8Form x x = dotForm 8 x.1 x.1 + dotForm 8 x.2 x.2 := rfl

theorem e8e8Form_isSymm : e8e8Form.IsSymm :=
  LatticeProduct.prodForm_isSymm _ _ (dotForm_isSymm 8) (dotForm_isSymm 8)

theorem e8e8Form_comm (x y : E 8 × E 8) : e8e8Form x y = e8e8Form y x := e8e8Form_isSymm.eq x y

/-- `E_8 ⊕ E_8` is integral. -/
theorem e8e8_integral : e8e8 ≤ e8e8Form.dualSubmodule e8e8 :=
  LatticeProduct.prod_le_dual _ _ _ _ E8Lattice.e8Lattice_integral E8Lattice.e8Lattice_integral

/-- The form of two vectors of `E_8 ⊕ E_8` is an integer. -/
theorem e8e8Form_int {x y : E 8 × E 8} (hx : x ∈ e8e8) (hy : y ∈ e8e8) :
    ∃ n : ℤ, e8e8Form x y = n := by
  obtain ⟨n1, h1⟩ := E8Lattice.dotForm_int ((mem_e8e8 x).mp hx).1 ((mem_e8e8 y).mp hy).1
  obtain ⟨n2, h2⟩ := E8Lattice.dotForm_int ((mem_e8e8 x).mp hx).2 ((mem_e8e8 y).mp hy).2
  exact ⟨n1 + n2, by rw [e8e8Form_apply, h1, h2]; push_cast; rfl⟩

/-- Two even nonnegative rationals summing to `2`. -/
theorem even_split_two {a b : ℚ} (ha : ∃ n : ℤ, a = 2 * n) (hb : ∃ n : ℤ, b = 2 * n)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (h : a + b = 2) : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  have h1 : n + m = 1 := by
    have : ((n + m : ℤ) : ℚ) = 1 := by push_cast; linarith
    exact_mod_cast this
  have h2 : 0 ≤ n := by
    have : (0 : ℚ) ≤ n := by linarith
    exact_mod_cast this
  have h3 : 0 ≤ m := by
    have : (0 : ℚ) ≤ m := by linarith
    exact_mod_cast this
  rcases (show n = 1 ∧ m = 0 ∨ n = 0 ∧ m = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- The roots of `E8 ⊕ E8` are `(r, 0)` and `(0, r)` with `r` a root of `E8`. -/
theorem roots_prod (x : E 8 × E 8) (hx : x ∈ e8e8) :
    e8e8Form x x = 2 ↔ (x.1 ∈ roots (dotForm 8) e8Lattice ∧ x.2 = 0) ∨
      (x.1 = 0 ∧ x.2 ∈ roots (dotForm 8) e8Lattice) := by
  rw [mem_e8e8] at hx
  rw [e8e8Form_self]
  constructor
  · intro h
    rcases even_split_two (e8Lattice_even _ hx.1) (e8Lattice_even _ hx.2) (dotForm_self_nonneg _)
      (dotForm_self_nonneg _) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨hx.1, h1⟩, eq_zero_of_dotForm_self _ h2⟩
    · exact Or.inr ⟨eq_zero_of_dotForm_self _ h1, ⟨hx.2, h2⟩⟩
  · rintro (⟨⟨-, h1⟩, h2⟩ | ⟨h1, ⟨-, h2⟩⟩)
    · rw [h1, h2]
      simp
    · rw [h1, h2]
      simp

end TwoE8

/-! ### Roots of `D16⁺` -/

section D16Plus

open D16Overlattice

/-- Every vector of `D16⁺` lies in `D_16` or in `half + D_16`. -/
theorem d16plus_decomp (x : E 16) (hx : x ∈ d16plus) :
    x ∈ dLattice 16 ∨ x - half 16 ∈ dLattice 16 := by
  have hdual : x ∈ (dotForm 16).dualSubmodule (dLattice 16) :=
    le_dual_dLattice dLattice_le_d16plus d16plus_unimodular hx
  rcases (mem_dual_iff x).mp hdual with hint | hhalf
  · exact Or.inl (mem_dLattice_of_integer d16plus_even hx hint)
  · exact Or.inr (sub_mem_dLattice_of_half d16plus_even hx half_mem_d16plus hhalf
      (fun _ => ⟨0, by simp [half_apply]⟩))

theorem half_coords (x : E 16) (h : x - half 16 ∈ dLattice 16) :
    ∀ i, ∃ k : ℤ, x i = k + 1/2 := fun i => by
  obtain ⟨k, hk⟩ := h.1 i
  rw [Pi.sub_apply, half_apply] at hk
  exact ⟨k, by linarith⟩

/-- Half-integer vectors of `E 16` have norm at least four. -/
theorem half_norm_ge_four (x : E 16) (hh : ∀ i, ∃ k : ℤ, x i = k + 1/2) :
    4 ≤ dotForm 16 x x := by
  choose k hk using hh
  have h := half_norm_ge x k hk
  rw [Fintype.card_fin] at h
  norm_num at h
  rwa [dotForm_apply]

/-- The roots of `D16⁺` lie in `D_16`. -/
theorem mem_dLattice_of_d16plus_root (x : E 16) (hx : x ∈ d16plus) (hn : dotForm 16 x x = 2) :
    x ∈ dLattice 16 := by
  rcases d16plus_decomp x hx with h | h
  · exact h
  · have := half_norm_ge_four x (half_coords x h)
    linarith

end D16Plus

end IntegralLattices.AmbientShortVectors
