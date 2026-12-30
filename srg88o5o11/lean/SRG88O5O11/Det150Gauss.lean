import SRG88O5O11.CensusConfig150

/-!
# Determinant 150 is impossible: a Gauss sum at 5

Let `(m, a, u)` be a census configuration of determinant 150 (`IsConfig150`) in an even unimodular
lattice `Λ₀` of rank 16 with a reduction map `red : Λ₀ → F₅¹⁶` (the doubled coordinates modulo 5,
`B₅(x, y) = 4 Σ xᵢ yᵢ`, `q₅ = 3 B₅`), and let `s₀, …, s₆` be the images of the basis of
`A₄ ⊕ A₂ ⊕ ⟨10⟩`.

* `I = span(ū_t, z̄, v̄)` (`z = s₀ + 2s₁ + 3s₂ + 4s₃`, `v = s₆`) is totally isotropic modulo 5.
* (frame identity) `I^⊥ = I + span(s̄₀, …, s̄₅, ā₀, ā₁, ā₂)`: a vector orthogonal to `I` is corrected by
  `s`- and `a`-multiples, projected orthogonally to the `s_j` (the denominators of the inverse Gram
  matrix of `A₄ ⊕ A₂ ⊕ ⟨10⟩` at a vector of `5ℤ⁷` divide 6), and the frame identity
  `9b = Σ⟨aᵢ,b⟩aᵢ + (1/5)Σ⟨u_t,b⟩u_t − (5/2)⟨m,b⟩m` puts it into `Ū` modulo 5.
* (Gauss sums, `χ(k) = e(k/5)`, `g = Σ χ(y²)`, `g² = 5`) `Σ_{F₅¹⁶} χ(q₅) = Σ_{I^⊥} χ(q₅)`; counting the
  surjection `I × F₅⁴ × F₅² × F₅³ → I^⊥` gives `|ker| · 5⁸ = |I| · γ(A₄) γ(A₂) γ(⟨4,4,4⟩)
  = |I| · (−25g)(−5)(−5g) = −3125 |I|`: impossible.

(For determinant 6 the same computation gives `+3125`.)  This replaces a search for such configurations
by a proof.  This file: the finite Gauss sums over `F₅`.
-/

namespace SRG88O5O11.Det150

open SRG88O5O11.FivePlane

/-! ### Gauss sums over `F₅` -/

local notation "ω" => FivePlane.chi 1

theorem chi_eq_pow (k : ZMod 5) : FivePlane.chi k = ω ^ k.val := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_one, ZMod.natCast_zmod_val]

theorem omega_pow_five : ω ^ 5 = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have : (5 : ℕ) • (1 : ZMod 5) = 0 := by decide
  rw [this, AddChar.map_zero_eq_one]

theorem omega_sum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one chi_ne_one
  have h5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [h5, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [chi_eq_pow 0, chi_eq_pow 2, chi_eq_pow 3, chi_eq_pow 4] at h
  have v0 : (0 : ZMod 5).val = 0 := rfl
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  rw [v0, v2, v3, v4, pow_zero] at h
  linear_combination h

/-- A sum of characters by the sizes of the fibres. -/
theorem sum_chi_fibres {X : Type*} [Fintype X] (f : X → ZMod 5) :
    ∑ x, FivePlane.chi (f x) = ∑ k : ZMod 5, ((Finset.univ.filter fun x => f x = k).card : ℂ) *
      FivePlane.chi k := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (g := fun _ => FivePlane.chi k), Finset.sum_const, nsmul_eq_mul]
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

theorem sum_five (N : ZMod 5 → ℂ) :
    ∑ k : ZMod 5, N k * FivePlane.chi k =
      N 0 + N 1 * ω + N 2 * ω ^ 2 + N 3 * ω ^ 3 + N 4 * ω ^ 4 := by
  have h5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [h5, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [chi_eq_pow 0, chi_eq_pow 2, chi_eq_pow 3, chi_eq_pow 4]
  have v0 : (0 : ZMod 5).val = 0 := rfl
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  rw [v0, v2, v3, v4, pow_zero, mul_one]
  ring

/-- `g = Σ χ(y²)`. -/
noncomputable def g : ℂ := 1 + 2 * ω + 2 * ω ^ 4

theorem g_sq : g ^ 2 = 5 := by
  unfold g
  linear_combination (4 * ω ^ 3 + 8) * omega_pow_five + 4 * omega_sum

/-! Quadratic forms of `A₄`, `A₂`, `⟨4, 4, 4⟩` (the `aᵢ`) and of the coordinate space, as `q = 3 B`. -/

def qA3 (c : Fin 3 → ZMod 5) : ZMod 5 :=
  3 * (2 * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2) - 2 * (c 0 * c 1 + c 1 * c 2))

def qA2 (c : Fin 2 → ZMod 5) : ZMod 5 := 3 * (2 * (c 0 * c 0 + c 1 * c 1) - 2 * (c 0 * c 1))

def qA (d : Fin 3 → ZMod 5) : ZMod 5 := 3 * (4 * (d 0 * d 0 + d 1 * d 1 + d 2 * d 2))

set_option maxRecDepth 20000 in
theorem cardA3 : ∀ k : ZMod 5, (Finset.univ.filter fun c => qA3 c = k).card =
    ![25, 20, 30, 30, 20] k := by
  intro k
  fin_cases k <;> decide

set_option maxRecDepth 20000 in
theorem cardA2 : ∀ k : ZMod 5, (Finset.univ.filter fun c => qA2 c = k).card = ![1, 6, 6, 6, 6] k := by
  intro k
  fin_cases k <;> decide

set_option maxRecDepth 20000 in
theorem cardA : ∀ k : ZMod 5, (Finset.univ.filter fun d => qA d = k).card =
    ![25, 20, 30, 30, 20] k := by
  intro k
  fin_cases k <;> decide

theorem card12 : ∀ k : ZMod 5, (Finset.univ.filter fun y : ZMod 5 => 12 * (y * y) = k).card =
    ![1, 0, 2, 2, 0] k := by
  intro k
  fin_cases k <;> decide

theorem gammaA3 : ∑ c, FivePlane.chi (qA3 c) = -5 * g := by
  rw [sum_chi_fibres, sum_five]
  simp only [cardA3]
  unfold g
  push_cast
  linear_combination 30 * omega_sum

theorem gammaA2 : ∑ c, FivePlane.chi (qA2 c) = -5 := by
  rw [sum_chi_fibres, sum_five]
  simp only [cardA2]
  push_cast
  linear_combination 6 * omega_sum

theorem gammaA : ∑ d, FivePlane.chi (qA d) = -5 * g := by
  rw [sum_chi_fibres, sum_five]
  simp only [cardA]
  unfold g
  push_cast
  linear_combination 30 * omega_sum

theorem gamma12 : ∑ y : ZMod 5, FivePlane.chi (12 * (y * y)) = -g := by
  rw [sum_chi_fibres, sum_five]
  simp only [card12]
  unfold g
  push_cast
  linear_combination 2 * omega_sum

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 5) :
    FivePlane.chi (∑ i ∈ s, f i) = ∏ i ∈ s, FivePlane.chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The form `q₅ = 3 B₅`, `B₅(x, y) = 4 Σ xᵢ yᵢ`, on `F₅¹⁶`. -/
def B5 (x y : Fin 16 → ZMod 5) : ZMod 5 := 4 * ∑ i, x i * y i

def q5 (x : Fin 16 → ZMod 5) : ZMod 5 := 3 * B5 x x

/-- **The Gauss sum of `F₅¹⁶` is `5⁸`.** -/
theorem gammaV : ∑ x, FivePlane.chi (q5 x) = 5 ^ 8 := by
  have hq : ∀ x : Fin 16 → ZMod 5, q5 x = ∑ i, 12 * (x i * x i) := by
    intro x
    unfold q5 B5
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h : ∀ x : Fin 16 → ZMod 5, FivePlane.chi (q5 x) = ∏ i, FivePlane.chi (12 * (x i * x i)) :=
    fun x => by rw [hq, chi_sum]
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  have hp := Fintype.prod_sum (fun (_ : Fin 16) (y : ZMod 5) => FivePlane.chi (12 * (y * y)))
  rw [← hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, gamma12]
  have h16 : (-g) ^ 16 = (g ^ 2) ^ 8 := by ring
  rw [h16, g_sq]

end SRG88O5O11.Det150
