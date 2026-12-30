import IntegralLattices.EvenUnimodular
import IntegralLattices.IntegralLatticeRoots
import Mathlib.Algebra.Star.Rat
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Gram matrix of a positive definite even unimodular lattice

For a positive definite even unimodular lattice of rank `n`: `basis` is a `ℤ`-basis, `gram` its Gram
matrix; it is integral with even diagonal (`gram_int`, `gram_diag_even`) and positive definite
(`gram_posDef`).  The dual basis lies in the lattice (`dualVec_mem`), which gives `G⁻¹ = Pᵀ G P`
with an integral matrix `P` (`exists_dual_change`), hence `det G = 1` (`gram_det_eq_one`).  In the
coordinates `coords` the norm is the quadratic form of `gram` (`quadratic_coords`), and the roots
are the integer vectors of Gram norm 2 (`rootEquiv`, `norm_two_count`).
-/

namespace IntegralLattices.LatticeGramBasis

open LinearMap (BilinForm)
open EvenUnimodular EvenExtension IntegralLatticeRoots
open scoped Matrix

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
  {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}

/-- An integer basis of the lattice. -/
noncomputable def basis (h : PositiveEvenUnimodular B L n) : Module.Basis (Fin n) ℤ L :=
  Classical.choice h.has_integer_basis

/-- The same vectors as a rational basis of the ambient space. -/
noncomputable def qbasis (h : PositiveEvenUnimodular B L n) : Module.Basis (Fin n) ℚ E :=
  letI := h.1
  (basis h).extendOfIsFullLattice ℚ

theorem qbasis_apply (h : PositiveEvenUnimodular B L n) (i : Fin n) :
    qbasis h i = (basis h i : E) :=
  letI := h.1
  Module.Basis.extendOfIsFullLattice_apply ℚ (basis h) i

theorem symm_eq (h : PositiveEvenUnimodular B L n) (x y : E) : B x y = B y x :=
  h.2.1.eq x y

/-- The Gram matrix of the integer basis. -/
noncomputable def gram (h : PositiveEvenUnimodular B L n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => B (basis h i) (basis h j)

theorem gram_apply (h : PositiveEvenUnimodular B L n) (i j : Fin n) :
    gram h i j = B (basis h i) (basis h j) := rfl

theorem gram_symm (h : PositiveEvenUnimodular B L n) : (gram h).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => symm_eq h _ _

theorem gram_int (h : PositiveEvenUnimodular B L n) (i j : Fin n) :
    ∃ z : ℤ, gram h i j = z := by
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (h.integral (basis h i).2 _ (basis h j).2)
  exact ⟨z, hz.symm⟩

theorem gram_diag_even (h : PositiveEvenUnimodular B L n) (i : Fin n) :
    ∃ z : ℤ, gram h i i = 2 * z :=
  h.2.2.2.1 _ (basis h i).2

theorem sum_smul_pair (h : PositiveEvenUnimodular B L n) (x : Fin n → ℚ) (v : E) :
    B (∑ i, x i • (basis h i : E)) v = ∑ i, x i * B (basis h i) v := by
  simp only [BilinForm.sum_left, BilinForm.smul_left]

theorem pair_sum_smul (h : PositiveEvenUnimodular B L n) (v : E) (y : Fin n → ℚ) :
    B v (∑ j, y j • (basis h j : E)) = ∑ j, y j * B v (basis h j) := by
  simp only [BilinForm.sum_right, BilinForm.smul_right]

/-- The bilinear form on rational coordinates is the Gram quadratic form. -/
theorem pair_sum (h : PositiveEvenUnimodular B L n) (x y : Fin n → ℚ) :
    B (∑ i, x i • (basis h i : E)) (∑ j, y j • (basis h j : E)) =
      ∑ i, ∑ j, x i * gram h i j * y j := by
  rw [sum_smul_pair]
  simp only [pair_sum_smul, gram_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dotProduct_gram_mulVec (h : PositiveEvenUnimodular B L n) (x y : Fin n → ℚ) :
    x ⬝ᵥ (gram h *ᵥ y) = ∑ i, ∑ j, x i * gram h i j * y j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem sum_smul_basis_ne_zero (h : PositiveEvenUnimodular B L n) {x : Fin n → ℚ}
    (hx : x ≠ 0) : ∑ i, x i • (basis h i : E) ≠ 0 := by
  intro h0
  apply hx
  have h1 : ∑ i, x i • qbasis h i = 0 := by simpa only [qbasis_apply] using h0
  funext i
  exact Fintype.linearIndependent_iff.mp (qbasis h).linearIndependent x h1 i

theorem gram_quadratic_pos (h : PositiveEvenUnimodular B L n) {x : Fin n → ℚ}
    (hx : x ≠ 0) : 0 < ∑ i, ∑ j, x i * gram h i j * x j := by
  rw [← pair_sum]
  exact h.2.2.1 _ (sum_smul_basis_ne_zero h hx)

theorem gram_posDef (h : PositiveEvenUnimodular B L n) : (gram h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact Matrix.IsHermitian.ext fun i j => by rw [star_trivial]; exact symm_eq h _ _
  · rw [star_trivial, dotProduct_gram_mulVec]
    exact gram_quadratic_pos h hx

theorem gram_det_isUnit (h : PositiveEvenUnimodular B L n) : IsUnit (gram h).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (gram_posDef h).isUnit

theorem span_range_basis (h : PositiveEvenUnimodular B L n) :
    Submodule.span ℤ (Set.range fun i => (basis h i : E)) = L := by
  have hspan := congrArg (Submodule.map L.subtype) (basis h).span_eq
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at hspan

theorem pair_sum_basis (h : PositiveEvenUnimodular B L n) (x : Fin n → ℚ) (j : Fin n) :
    B (∑ i, x i • (basis h i : E)) (basis h j) = ∑ i, x i * gram h i j :=
  sum_smul_pair h x _

/-- The dual basis, expanded in the integer basis through the inverse Gram matrix. -/
noncomputable def dualVec (h : PositiveEvenUnimodular B L n) (i : Fin n) : E :=
  ∑ k, (gram h)⁻¹ i k • (basis h k : E)

theorem pair_dualVec_basis (h : PositiveEvenUnimodular B L n) (i j : Fin n) :
    B (dualVec h i) (basis h j) = if i = j then 1 else 0 := by
  rw [dualVec, pair_sum_basis, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (gram_det_isUnit h),
    Matrix.one_apply]

theorem pair_basis_dualVec (h : PositiveEvenUnimodular B L n) (i j : Fin n) :
    B (basis h i) (dualVec h j) = if j = i then 1 else 0 := by
  rw [symm_eq h, pair_dualVec_basis]

theorem pair_dualVec_dualVec (h : PositiveEvenUnimodular B L n) (i j : Fin n) :
    B (dualVec h i) (dualVec h j) = (gram h)⁻¹ i j := by
  rw [show dualVec h i = ∑ k, (gram h)⁻¹ i k • (basis h k : E) from rfl, sum_smul_pair]
  simp only [pair_basis_dualVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem dualVec_mem_dual (h : PositiveEvenUnimodular B L n) (i : Fin n) :
    dualVec h i ∈ B.dualSubmodule L := by
  have hmem := RootSaturation.mem_dual_of_generators B (Set.range fun k => (basis h k : E))
    (dualVec h i) ?_
  · rwa [span_range_basis h] at hmem
  · rintro _ ⟨j, rfl⟩
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [pair_dualVec_basis]
    split_ifs <;> simp

/-- Self-duality puts the dual basis inside the lattice. -/
theorem dualVec_mem (h : PositiveEvenUnimodular B L n) (i : Fin n) : dualVec h i ∈ L :=
  h.2.2.2.2.1.le (dualVec_mem_dual h i)

/-- Integer coordinates in the basis. -/
noncomputable def coords (h : PositiveEvenUnimodular B L n) : L ≃ₗ[ℤ] (Fin n → ℤ) :=
  (basis h).equivFun

theorem coe_coords_symm (h : PositiveEvenUnimodular B L n) (x : Fin n → ℤ) :
    ((coords h).symm x : E) = ∑ i, x i • (basis h i : E) := by
  simp only [coords, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]

theorem sum_coords_smul (h : PositiveEvenUnimodular B L n) (v : L) :
    ∑ i, coords h v i • (basis h i : E) = v := by
  rw [← coe_coords_symm, LinearEquiv.symm_apply_apply]

/-- Column `i` holds the coordinates of the `i`-th dual basis vector. -/
noncomputable def dualChange (h : PositiveEvenUnimodular B L n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i => coords h ⟨dualVec h i, dualVec_mem h i⟩ j

theorem dualVec_eq_sum (h : PositiveEvenUnimodular B L n) (i : Fin n) :
    dualVec h i = ∑ j, ((dualChange h j i : ℤ) : ℚ) • (basis h j : E) := by
  simp only [Int.cast_smul_eq_zsmul]
  exact (sum_coords_smul h ⟨dualVec h i, dualVec_mem h i⟩).symm

/-- The inverse Gram matrix is the Gram matrix of the dual basis. -/
theorem gram_inv_eq (h : PositiveEvenUnimodular B L n) :
    (gram h)⁻¹ = ((dualChange h).map (Int.cast : ℤ → ℚ))ᵀ * gram h *
      (dualChange h).map Int.cast := by
  ext i j
  rw [← pair_dualVec_dualVec, dualVec_eq_sum h i, dualVec_eq_sum h j, pair_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The integer Gram matrix. -/
noncomputable def gramInt (h : PositiveEvenUnimodular B L n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => Classical.choose (gram_int h i j)

theorem gram_eq_map (h : PositiveEvenUnimodular B L n) :
    gram h = (gramInt h).map (Int.cast : ℤ → ℚ) := by
  ext i j
  exact Classical.choose_spec (gram_int h i j)

theorem det_map_int (P : Matrix (Fin n) (Fin n) ℤ) :
    (P.map (Int.cast : ℤ → ℚ)).det = (P.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) P).symm

/-- Both the change of basis and the integer Gram matrix have unit determinant. -/
theorem det_unit (h : PositiveEvenUnimodular B L n) :
    IsUnit (dualChange h).det ∧ IsUnit (gramInt h).det := by
  have h1 := Matrix.det_nonsing_inv_mul_det _ (gram_det_isUnit h)
  rw [gram_inv_eq h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_int,
    gram_eq_map, det_map_int] at h1
  have h2 : (dualChange h).det * (gramInt h).det * ((dualChange h).det * (gramInt h).det) = 1 := by
    have h3 : ((dualChange h).det : ℚ) * (gramInt h).det *
        (((dualChange h).det : ℚ) * (gramInt h).det) = 1 := by
      linear_combination h1
    exact_mod_cast h3
  have hu := IsUnit.of_mul_eq_one _ h2
  exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩

theorem exists_dual_change (h : PositiveEvenUnimodular B L n) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧
      (gram h)⁻¹ = (P.map (Int.cast : ℤ → ℚ))ᵀ * gram h * P.map Int.cast :=
  ⟨dualChange h, (det_unit h).1, gram_inv_eq h⟩

theorem gram_eq_toMatrix (h : PositiveEvenUnimodular B L n) :
    gram h = LinearMap.BilinForm.toMatrix (qbasis h) B := by
  ext i j
  rw [gram_apply, LinearMap.BilinForm.toMatrix_apply, qbasis_apply, qbasis_apply]

/-- Positivity of the determinant, via an orthogonal rational basis. -/
theorem gram_det_pos (h : PositiveEvenUnimodular B L n) : 0 < (gram h).det := by
  have : FiniteDimensional ℚ E := Module.Finite.of_basis (qbasis h)
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    ((LinearMap.BilinForm.isSymm_iff (B := B)).mp h.2.1)
  have hfin : Module.finrank ℚ E = n := by
    rw [Module.finrank_eq_card_basis (qbasis h), Fintype.card_fin]
  let c' : Module.Basis (Fin n) ℚ E := c.reindex (finCongr hfin)
  have hc' : ∀ i j, i ≠ j → B (c' i) (c' j) = 0 := by
    intro i j hij
    simp only [c', Module.Basis.reindex_apply]
    exact hc ((finCongr hfin).symm.injective.ne hij)
  have hdiag : LinearMap.BilinForm.toMatrix c' B = Matrix.diagonal fun i => B (c' i) (c' i) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · exact hc' i j hij
  have hpos : 0 < (LinearMap.BilinForm.toMatrix c' B).det := by
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => h.2.2.1 _ (c'.ne_zero i)
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (qbasis h) c' B, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, ← gram_eq_toMatrix] at hpos
  have hM : ((qbasis h).toMatrix c').det ≠ 0 := by
    let := (qbasis h).invertibleToMatrix c'
    exact (Matrix.isUnit_det_of_invertible _).ne_zero
  have hsq : 0 < ((qbasis h).toMatrix c').det ^ 2 := by positivity
  nlinarith

theorem gram_det_eq_one (h : PositiveEvenUnimodular B L n) : (gram h).det = 1 := by
  have hu := (det_unit h).2
  rw [Int.isUnit_iff] at hu
  have hpos := gram_det_pos h
  rw [gram_eq_map, det_map_int] at hpos ⊢
  rcases hu with hu | hu
  · rw [hu, Int.cast_one]
  · rw [hu] at hpos
    norm_num at hpos

/-- Integer coordinates give the Gram quadratic form. -/
theorem gram_quadratic_eq (h : PositiveEvenUnimodular B L n) (x : Fin n → ℤ) :
    B (∑ i, x i • (basis h i : E)) (∑ i, x i • (basis h i : E)) =
      ∑ i, ∑ j, x i * gram h i j * x j := by
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact pair_sum h _ _

theorem quadratic_coords (h : PositiveEvenUnimodular B L n) (v : L) :
    B v v = ∑ i, ∑ j, coords h v i * gram h i j * coords h v j := by
  rw [← gram_quadratic_eq, sum_coords_smul]

/-- Norm-two lattice vectors are the integer coordinate vectors of Gram norm two. -/
noncomputable def rootEquiv (h : PositiveEvenUnimodular B L n) :
    Root B L ≃ {x : Fin n → ℤ // ∑ i, ∑ j, x i * gram h i j * x j = 2} where
  toFun r := ⟨coords h ⟨r.1, r.2.1⟩, by rw [← quadratic_coords]; exact r.2.2⟩
  invFun x := ⟨(coords h).symm x.1, ((coords h).symm x.1).2, by
    rw [coe_coords_symm, gram_quadratic_eq]; exact x.2⟩
  left_inv r := by
    apply Subtype.ext
    change ((coords h).symm (coords h ⟨r.1, r.2.1⟩) : E) = r.1
    rw [LinearEquiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    exact (coords h).apply_symm_apply x.1

theorem norm_two_count (h : PositiveEvenUnimodular B L n) :
    Nat.card (Root B L) =
      Nat.card {x : Fin n → ℤ // ∑ i, ∑ j, x i * gram h i j * x j = 2} :=
  Nat.card_congr (rootEquiv h)

end IntegralLattices.LatticeGramBasis
