import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Block form of a shift-invariant strongly regular graph

Vertices `ι × Γ` (`ι` the orbits, `Γ` a finite abelian group acting by translation on the second
coordinate) and a graph `G` invariant under the shifts `(i, a) ↦ (i, a + c)`.  For a function
`χ : Γ → K` into a commutative ring with `χ (a + b) = χ a * χ b`, `χ 0 = 1` and `Σ χ = 0` (a
non-trivial character) the block matrix

  `blockHat G χ i j = Σ_d [(i, 0) ~ (j, d)] χ d`

satisfies the quadratic equation of the graph without its all-ones term (`blockHat_sq`): if `G`
is strongly regular with parameters `(n, k, ℓ, μ)`, then

  `B * B + μ • 1 + μ • B = k • 1 + ℓ • B`.

Proof: the matrix `U = eigMat χ` of the `χ`-eigenvectors of the shift satisfies `A U = U B` for
the adjacency matrix `A`, the all-ones matrix kills `U`, and `U` has the left inverse `selMat`.
No division is used, so this holds over any commutative ring, in particular over `ZMod 67`.
-/

namespace SRG88O5O11

open Matrix Finset

variable {ι Γ K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  [CommRing K]

/-- `G` is invariant under the shifts `(i, a) ↦ (i, a + c)` of the second coordinate. -/
def ShiftInvariant (G : SimpleGraph (ι × Γ)) : Prop :=
  ∀ (i j : ι) (a b c : Γ), G.Adj (i, a + c) (j, b + c) ↔ G.Adj (i, a) (j, b)

/-- A character of `Γ` with values in `K` whose values sum to zero. -/
structure NontrivialChar (χ : Γ → K) : Prop where
  map_add : ∀ a b, χ (a + b) = χ a * χ b
  map_zero : χ 0 = 1
  sum_eq_zero : ∑ a, χ a = 0

/-- The block matrix `B i j = Σ_d [(i, 0) ~ (j, d)] χ d`. -/
def blockHat (G : SimpleGraph (ι × Γ)) [DecidableRel G.Adj] (χ : Γ → K) : Matrix ι ι K :=
  fun i j => ∑ d : Γ, if G.Adj (i, 0) (j, d) then χ d else 0

/-- The `χ`-eigenvectors of the shift, one column per orbit. -/
def eigMat (χ : Γ → K) : Matrix (ι × Γ) ι K := fun v j => if v.1 = j then χ v.2 else 0

/-- Selects the base point `(j, 0)` of every orbit. -/
def selMat (ι Γ K : Type*) [DecidableEq ι] [DecidableEq Γ] [Zero Γ] [Zero K] [One K] :
    Matrix ι (ι × Γ) K := fun j v => if v = (j, 0) then 1 else 0

theorem selMat_mul_eigMat (χ : Γ → K) (h0 : χ 0 = 1) :
    selMat ι Γ K * eigMat χ = (1 : Matrix ι ι K) := by
  ext j j'
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, (0 : Γ))]
  · simp [selMat, eigMat, Matrix.one_apply, h0]
  · intro v _ hv
    simp [selMat, hv]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (G : SimpleGraph (ι × Γ)) [DecidableRel G.Adj] (χ : Γ → K)

omit [DecidableEq Γ] in
/-- Both `A U` and `U B` have the entry `Σ_b [(i, a) ~ (j, b)] χ b` at `((i, a), j)`. -/
theorem adjMatrix_mul_eigMat (hG : ShiftInvariant G) (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    G.adjMatrix K * eigMat χ = eigMat χ * blockHat G χ := by
  ext v j
  obtain ⟨i, a⟩ := v
  have hL : (G.adjMatrix K * eigMat χ : Matrix (ι × Γ) ι K) (i, a) j =
      ∑ b : Γ, if G.Adj (i, a) (j, b) then χ b else 0 := by
    simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, eigMat]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hR : (eigMat χ * blockHat G χ : Matrix (ι × Γ) ι K) (i, a) j =
      ∑ b : Γ, if G.Adj (i, a) (j, b) then χ b else 0 := by
    simp only [Matrix.mul_apply, eigMat, blockHat]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun d => ?_
      have h := hG i j 0 d a
      rw [zero_add] at h
      show χ a * (if G.Adj (i, 0) (j, d) then χ d else 0) =
        if G.Adj (i, a) (j, d + a) then χ (d + a) else 0
      by_cases hd : G.Adj (i, 0) (j, d)
      · rw [ite_eq_left hd, ite_eq_left (h.2 hd), add_comm d a, hχ]
      · rw [ite_eq_right hd, ite_eq_right (fun h' => hd (h.1 h')), mul_zero]
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hL, hR]

omit [DecidableEq Γ] in
/-- **The quadratic equation of the block matrix.** -/
theorem blockHat_sq (hG : ShiftInvariant G) (hχ : NontrivialChar χ) {n k ℓ μ : ℕ}
    (hsrg : G.IsSRGWith n k ℓ μ) :
    blockHat G χ * blockHat G χ + μ • (1 : Matrix ι ι K) + μ • blockHat G χ =
      k • (1 : Matrix ι ι K) + ℓ • blockHat G χ := by
  classical
  set A := G.adjMatrix K with hA
  set Ac := Gᶜ.adjMatrix K with hAc
  set U : Matrix (ι × Γ) ι K := eigMat χ with hU
  set B := blockHat G χ with hB
  have hAU : A * U = U * B := adjMatrix_mul_eigMat G χ hG hχ.map_add
  have hones : (1 + A + Ac) * U = 0 := by
    ext v j
    have hrow : ∀ w, (1 + A + Ac) v w = 1 := by
      intro w
      simp only [Matrix.add_apply, Matrix.one_apply, hA, hAc, SimpleGraph.adjMatrix_apply,
        SimpleGraph.compl_adj]
      by_cases hvw : v = w
      · subst hvw
        simp
      · by_cases hadj : G.Adj v w <;> simp [hvw, hadj]
    simp only [Matrix.mul_apply, hrow, one_mul, Matrix.zero_apply, hU, eigMat]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simpa using hχ.sum_eq_zero
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hsq : A * A = k • (1 : Matrix (ι × Γ) (ι × Γ) K) + ℓ • A + μ • Ac := by
    have h := hsrg.matrix_eq (α := K)
    rwa [pow_two] at h
  have h1 : U * (B * B) = A * A * U :=
    calc U * (B * B) = U * B * B := (Matrix.mul_assoc _ _ _).symm
      _ = A * U * B := by rw [hAU]
      _ = A * (U * B) := Matrix.mul_assoc _ _ _
      _ = A * (A * U) := by rw [hAU]
      _ = A * A * U := (Matrix.mul_assoc _ _ _).symm
  have h2 : Ac * U = -(U + U * B) := by
    have h := hones
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, hAU] at h
    exact eq_neg_of_add_eq_zero_right h
  have key : U * (B * B + μ • (1 : Matrix ι ι K) + μ • B) =
      U * (k • (1 : Matrix ι ι K) + ℓ • B) := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, h1, hsq]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hAU, h2, smul_neg, smul_add]
    abel
  have hSU : selMat ι Γ K * U = 1 := selMat_mul_eigMat χ hχ.map_zero
  have h3 : selMat ι Γ K * (U * (B * B + μ • (1 : Matrix ι ι K) + μ • B)) =
      selMat ι Γ K * (U * (k • (1 : Matrix ι ι K) + ℓ • B)) := by rw [key]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSU, Matrix.one_mul, Matrix.one_mul] at h3
  exact h3

end SRG88O5O11
