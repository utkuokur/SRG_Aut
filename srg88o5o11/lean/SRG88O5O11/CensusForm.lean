import SRG88O5O11.Hoffman
import Mathlib.Tactic.NoncommRing

/-!
# The form `3 − A + J` behind the census of orbit matrices

For a strongly regular graph with parameters `(88, 27, 6, 9)` put `T = 3 − A + J` (`A` the adjacency
matrix, `J` the all-ones matrix).  Its entries are 4 on the diagonal, 0 for adjacent and 1 for
non-adjacent vertices, and

  `T² = 9 T + 40 J`      (`censusForm_mul_self`),

so `T` has the eigenvalues 64 (on the all-ones vector), 9 (on the eigenspace of −6) and 0 (on the
eigenspace of 3).  The vertices are thereby vectors of norm 4 in a lattice of rank 33, and the orbit
sums of an automorphism span the lattice of rank 9 that carries the census of orbit matrices
.  This file is the graph side of that construction.
-/

namespace SRG88O5O11

open Finset

section CensusForm

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The all-ones matrix. -/
def allOnes : Matrix V V ℤ := Matrix.of fun _ _ => 1

omit [Fintype V] [DecidableEq V] in
@[simp] theorem allOnes_apply (x y : V) : (allOnes : Matrix V V ℤ) x y = 1 := rfl

/-- `3 − A + J`: the Gram matrix of the vertex vectors of the census lattice. -/
def censusForm : Matrix V V ℤ := 3 • (1 : Matrix V V ℤ) - G.adjMatrix ℤ + allOnes

omit [Fintype V] in
/-- The entries: 4 on the diagonal, 0 for adjacent, 1 for non-adjacent vertices. -/
theorem censusForm_apply (x y : V) :
    censusForm G x y = if x = y then 4 else if G.Adj x y then 0 else 1 := by
  simp only [censusForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, allOnes_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · by_cases hadj : G.Adj x y <;> simp [hxy, hadj]

omit [Fintype V] in
theorem censusForm_isSymm : (censusForm G).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, censusForm_apply]
  by_cases hxy : x = y
  · subst hxy
    rfl
  · have hyx : ¬y = x := fun h => hxy h.symm
    simp [hxy, hyx, G.adj_comm y x]

variable {G}

/-- **The quadratic equation of the form**: `T² = 9 T + 40 J`. -/
theorem censusForm_mul_self (hG : G.IsSRGWith 88 27 6 9) :
    censusForm G * censusForm G = 9 • censusForm G + 40 • (allOnes : Matrix V V ℤ) := by
  set A := G.adjMatrix ℤ with hA
  set Ac := Gᶜ.adjMatrix ℤ with hAc
  set J : Matrix V V ℤ := allOnes with hJ
  have hones : (1 : Matrix V V ℤ) + A + Ac = J := by
    ext v w
    simp only [Matrix.add_apply, Matrix.one_apply, hA, hAc, hJ, SimpleGraph.adjMatrix_apply,
      SimpleGraph.compl_adj, allOnes_apply]
    by_cases hvw : v = w
    · subst hvw
      simp
    · by_cases hadj : G.Adj v w <;> simp [hvw, hadj]
  have hsq : A * A = 27 • (1 : Matrix V V ℤ) + 6 • A + 9 • Ac := by
    have h := hG.matrix_eq (α := ℤ)
    rwa [pow_two] at h
  have hAJ : A * J = 27 • J := by
    ext v w
    simp only [Matrix.mul_apply, hA, hJ, SimpleGraph.adjMatrix_apply, allOnes_apply, mul_one,
      Matrix.smul_apply]
    rw [sum_adj_const hG v 1]
    norm_num
  have hJA : J * A = 27 • J := by
    ext v w
    simp only [Matrix.mul_apply, hA, hJ, SimpleGraph.adjMatrix_apply, allOnes_apply, one_mul,
      Matrix.smul_apply]
    have h := sum_adj_const hG w 1
    simp only [G.adj_comm w] at h
    rw [h]
    norm_num
  have hJJ : J * J = 88 • J := by
    ext v w
    simp [Matrix.mul_apply, hJ, Finset.card_univ, hG.card]
  have hAc' : Ac = J - 1 - A := by
    rw [← hones]
    abel
  have hT : censusForm G = 3 • (1 : Matrix V V ℤ) - A + J := rfl
  have expand : (3 • (1 : Matrix V V ℤ) - A + J) * (3 • (1 : Matrix V V ℤ) - A + J) =
      9 • (1 : Matrix V V ℤ) - 6 • A + A * A + 6 • J - A * J - J * A + J * J := by
    noncomm_ring
  rw [hT, expand, hsq, hAJ, hJA, hJJ, hAc']
  ext v w
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [nsmul_eq_mul]
  push_cast
  ring

variable (G)

/-- **The form is even**: `xᵀ T x` is even for every integer vector `x` (the diagonal is 4 and the
matrix is symmetric). -/
theorem censusForm_even (x : V → ℤ) : Even (x ⬝ᵥ (censusForm G).mulVec x) := by
  have key : ((x ⬝ᵥ (censusForm G).mulVec x : ℤ) : ZMod 2) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      have hs : censusForm G p.2 p.1 = censusForm G p.1 p.2 := (censusForm_isSymm G).apply p.1 p.2
      simp only [Prod.fst_swap, Prod.snd_swap, hs]
      have h2 : ((x p.2 : ℤ) : ZMod 2) * (((censusForm G p.1 p.2 : ℤ) : ZMod 2) * ((x p.1 : ℤ) : ZMod 2)) =
          ((x p.1 : ℤ) : ZMod 2) * (((censusForm G p.1 p.2 : ℤ) : ZMod 2) * ((x p.2 : ℤ) : ZMod 2)) := by
        ring
      rw [h2]
      exact CharTwo.add_self_eq_zero _
    · intro p _ hp hswap
      apply hp
      have h12 : p.1 = p.2 := by
        have h := congrArg Prod.snd hswap
        simpa using h
      have h4 : ((censusForm G p.1 p.2 : ℤ) : ZMod 2) = 0 := by
        rw [censusForm_apply, ite_eq_left h12]
        exact ZMod.intCast_eq_zero_iff_even.mpr ⟨2, by norm_num⟩
      rw [h4]
      ring
    · intro p _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro p _
      exact Prod.swap_swap p
  exact ZMod.intCast_eq_zero_iff_even.mp key

omit [Fintype V] in
/-- The sum of the form over a block `S × S'` is `3 |S ∩ S'| − e(S, S') + |S| |S'|`.  For two orbits
of an automorphism this is the entry `n_i (3 δ_ij − Q_ij) + n_i n_j` of the Gram matrix of the orbit
sums. -/
theorem sum_censusForm (S S' : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S', censusForm G x y =
      3 * ((S ∩ S').card : ℤ) - ∑ x ∈ S, (nbrIn G S' x : ℤ) + (S.card : ℤ) * (S'.card : ℤ) := by
  have e : ∀ x y, censusForm G x y =
      3 * (if x = y then (1 : ℤ) else 0) - (if G.Adj x y then (1 : ℤ) else 0) + 1 := by
    intro x y
    simp only [censusForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply, allOnes_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · by_cases hadj : G.Adj x y <;> simp [hxy, hadj]
  have h1 : ∑ x ∈ S, ∑ y ∈ S', (if x = y then (1 : ℤ) else 0) = ((S ∩ S').card : ℤ) := by
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have h2 : ∑ x ∈ S, ∑ y ∈ S', (if G.Adj x y then (1 : ℤ) else 0) = ∑ x ∈ S, (nbrIn G S' x : ℤ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [nbrIn]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  simp

variable {G}

/-- The all-ones vector is an eigenvector with eigenvalue 64. -/
theorem censusForm_mulVec_one (hG : G.IsSRGWith 88 27 6 9) :
    (censusForm G).mulVec (fun _ => (1 : ℤ)) = fun _ => 64 := by
  funext v
  simp only [Matrix.mulVec, dotProduct, censusForm, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, allOnes_apply, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ w : V, (3 • (if v = w then (1 : ℤ) else 0)) = 3 := by
    simp
  have h2 : ∑ w : V, (if G.Adj v w then (1 : ℤ) else 0) = 27 := by
    simpa using sum_adj_const hG v 1
  have h3 : ∑ _w : V, (1 : ℤ) = 88 := by
    simp [Finset.card_univ, hG.card]
  rw [h1, h2, h3]
  norm_num

end CensusForm

end SRG88O5O11
