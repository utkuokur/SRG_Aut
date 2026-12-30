import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant of `1 - 2E` for an idempotent matrix `E`

`det_one_sub_two_smul_of_idem`: over any field, an idempotent matrix `E` satisfies
`det (1 - 2E) = (-1) ^ rank E`.  Proof: write `E = A B` with `A` the columns of a basis of the range
of `E` and `B` the coordinates of `E v` in that basis; then `B A = 1`, and Sylvester's identity
`det (1 + A B) = det (1 + B A)` gives `det (1 - 2E) = det (-1 : rank E × rank E)`.

Use: the determinant of `1 - 2E` is preserved by reduction modulo a prime
where the entries are integral, so the parity of the rank of a reduced idempotent is read off from
the rank in characteristic 0.
-/

namespace SRG88O5O11.IdempotentDet

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem det_one_sub_two_smul_of_idem (E : Matrix n n K) (h : E * E = E) :
    (1 - (2 : K) • E).det = (-1) ^ E.rank := by
  classical
  set V := LinearMap.range E.mulVecLin with hV
  have hr : Module.finrank K V = E.rank := rfl
  set r := Module.finrank K V
  let b : Module.Basis (Fin r) K V := Module.finBasis K V
  -- `A`: the basis vectors as columns.
  let A : Matrix n (Fin r) K := Matrix.of fun i j => (b j : n → K) i
  -- `B`: the coordinates of `E v` in the basis.
  let f : (n → K) →ₗ[K] (Fin r → K) := b.equivFun.toLinearMap ∘ₗ E.mulVecLin.rangeRestrict
  let B : Matrix (Fin r) n K := LinearMap.toMatrix' f
  have hA (c : Fin r → K) : A *ᵥ c = ((∑ k, c k • b k : V) : n → K) := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hB (v : n → K) : B *ᵥ v = b.equivFun ⟨E *ᵥ v, LinearMap.mem_range_self _ v⟩ := by
    simp only [B, LinearMap.toMatrix'_mulVec, f, LinearMap.comp_apply]
    rfl
  have hAB : A * B = E := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hB, hA, b.sum_equivFun]
  have hfix (w : n → K) (hw : w ∈ V) : E *ᵥ w = w := by
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    change E *ᵥ (E *ᵥ v) = E *ᵥ v
    rw [Matrix.mulVec_mulVec, h]
  have hBA : B * A = 1 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun c => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hA, hB, Matrix.one_mulVec]
    have hmem : ((∑ k, c k • b k : V) : n → K) ∈ V := Submodule.coe_mem _
    have : (⟨E *ᵥ ((∑ k, c k • b k : V) : n → K), LinearMap.mem_range_self _ _⟩ : V) =
        ∑ k, c k • b k := Subtype.ext (hfix _ hmem)
    rw [this, ← b.equivFun_symm_apply]
    exact b.equivFun.apply_symm_apply c
  calc (1 - (2 : K) • E).det = (1 + ((-2 : K) • A) * B).det := by
        rw [Matrix.smul_mul, hAB, sub_eq_add_neg, neg_smul]
    _ = (1 + B * ((-2 : K) • A)).det := Matrix.det_one_add_mul_comm _ _
    _ = ((-1 : K) • (1 : Matrix (Fin r) (Fin r) K)).det := by
        rw [Matrix.mul_smul, hBA]
        congr 1
        rw [smul_one_eq_diagonal, smul_one_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_add]
        congr 1
        ext
        norm_num
    _ = (-1) ^ E.rank := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hr]

end SRG88O5O11.IdempotentDet
