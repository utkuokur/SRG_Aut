import IntegralLattices.E8Lattice
import IntegralLattices.LatticeGramBasis

/-! Transport of an exact integer Gram model to an overlattice. If `R ≤ Λ`,
`Λ` is integral, `R` spans the ambient space rationally and has an exact
integer Gram model `G` with unit determinant, then `Λ = R`. The `E8` lattice
is unimodular and its Cartan matrix has determinant one; hence an even
unimodular lattice containing two orthogonal `E8` sublattices of full rank is
their orthogonal sum, with the block-diagonal Cartan model. -/

namespace IntegralLattices.RootOverlatticeTransport

open LinearMap (BilinForm)
open IntegralGramCoordinates EvenUnimodular
open scoped BigOperators Matrix

/-! ### Generic transport -/

section Transport

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E)
  {R : Submodule ℤ E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The model vectors: images of the standard integer basis vectors. -/
def modelVec (e : (ι → ℤ) ≃ₗ[ℤ] R) (i : ι) : E := (e (Pi.single i 1) : E)

omit [Module ℚ E] [Fintype ι] in
theorem modelVec_mem (e : (ι → ℤ) ≃ₗ[ℤ] R) (i : ι) : modelVec e i ∈ R :=
  (e (Pi.single i 1)).2

omit [Module ℚ E] in
theorem coe_apply_eq_sum (e : (ι → ℤ) ≃ₗ[ℤ] R) (z : ι → ℤ) :
    (e z : E) = ∑ i, z i • modelVec e i := by
  conv_lhs => rw [pi_eq_sum_univ' z]
  simp only [map_sum, map_zsmul, Submodule.coe_sum, Submodule.coe_smul, modelVec]

omit [Module ℚ E] [Fintype ι] in
theorem span_modelVec [Finite ι] (e : (ι → ℤ) ≃ₗ[ℤ] R) :
    Submodule.span ℤ (Set.range (modelVec e)) = R := by
  let := Fintype.ofFinite ι
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact modelVec_mem e i
  · intro x hx
    have hx' : x = (e (e.symm ⟨x, hx⟩) : E) := by rw [LinearEquiv.apply_symm_apply]
    rw [hx', coe_apply_eq_sum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

omit [Module ℚ E] [Fintype ι] in
theorem modelVec_linearIndependent_int [Finite ι] (e : (ι → ℤ) ≃ₗ[ℤ] R) :
    LinearIndependent ℤ (modelVec e) := by
  have h := (Pi.basisFun ℤ ι).linearIndependent.map' (R.subtype ∘ₗ e.toLinearMap)
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.injective))
  convert h using 1
  funext i
  simp [modelVec, Pi.basisFun_apply]

omit [Fintype ι] in
/-- Rational independence of the model vectors, from integer independence. -/
theorem modelVec_linearIndependent [Finite ι] (e : (ι → ℤ) ≃ₗ[ℤ] R) :
    LinearIndependent ℚ (modelVec e) :=
  (LinearIndependent.iff_fractionRing ℤ ℚ).mp (modelVec_linearIndependent_int e)

omit [Fintype ι] in
theorem top_le_span_modelVec [Finite ι] (e : (ι → ℤ) ≃ₗ[ℤ] R)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) :
    ⊤ ≤ Submodule.span ℚ (Set.range (modelVec e)) := by
  rw [← Submodule.span_span_of_tower ℤ ℚ, span_modelVec, hspan]

/-- The model vectors as a rational basis of the ambient space. -/
noncomputable def modelBasis (e : (ι → ℤ) ≃ₗ[ℤ] R)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) : Module.Basis ι ℚ E :=
  Module.Basis.mk (modelVec_linearIndependent e) (top_le_span_modelVec e hspan)

theorem modelBasis_apply (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (i : ι) : modelBasis e hspan i = modelVec e i :=
  Module.Basis.mk_apply _ _ i

/-- Rational coordinates in the model basis. -/
noncomputable def coords (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤) :
    E ≃ₗ[ℚ] (ι → ℚ) :=
  (modelBasis e hspan).equivFun

theorem coords_symm_apply (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (c : ι → ℚ) : (coords e hspan).symm c = ∑ i, c i • modelVec e i := by
  simp only [coords, Module.Basis.equivFun_symm_apply, modelBasis_apply]

theorem sum_coords_smul (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (x : E) : ∑ i, coords e hspan x i • modelVec e i = x := by
  rw [← coords_symm_apply e hspan, LinearEquiv.symm_apply_apply]

theorem coords_sum_smul (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (c : ι → ℚ) : coords e hspan (∑ i, c i • modelVec e i) = c := by
  rw [← coords_symm_apply e hspan, LinearEquiv.apply_symm_apply]

theorem coords_coe (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (z : ι → ℤ) : coords e hspan (e z : E) = fun i => (z i : ℚ) := by
  have h : (e z : E) = ∑ i, ((z i : ℤ) : ℚ) • modelVec e i := by
    rw [coe_apply_eq_sum]
    simp only [Int.cast_smul_eq_zsmul]
  rw [h, coords_sum_smul]

theorem coords_modelVec (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (i : ι) : coords e hspan (modelVec e i) = Pi.single i 1 := by
  rw [modelVec, coords_coe]
  funext j
  simp [Pi.single_apply]

/-- Integer coordinates characterize the model lattice. -/
theorem mem_R_iff (e : (ι → ℤ) ≃ₗ[ℤ] R) (hspan : Submodule.span ℚ (R : Set E) = ⊤)
    (x : E) : x ∈ R ↔ ∀ i, ∃ z : ℤ, coords e hspan x i = z := by
  constructor
  · intro hx i
    refine ⟨e.symm ⟨x, hx⟩ i, ?_⟩
    have h := coords_coe e hspan (e.symm ⟨x, hx⟩)
    rw [LinearEquiv.apply_symm_apply] at h
    exact congrFun h i
  · intro h
    choose z hz using h
    have hx : x = (e z : E) := by
      rw [coe_apply_eq_sum, ← sum_coords_smul e hspan x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz i, Int.cast_smul_eq_zsmul]
    rw [hx]
    exact (e z).2

theorem pairing_single (C : Matrix ι ι ℚ) (a b : ι) :
    pairing C (Pi.single a 1) (Pi.single b 1) = C a b := by
  simp [pairing, Pi.single_apply]

theorem pair_modelVec (e : (ι → ℤ) ≃ₗ[ℤ] R) {C : Matrix ι ι ℚ}
    (he : ∀ x y, B (e x : E) (e y : E) = pairing C x y) (i j : ι) :
    B (modelVec e i) (modelVec e j) = C i j := by
  rw [modelVec, modelVec, he, pairing_single]

theorem pair_sum_smul (e : (ι → ℤ) ≃ₗ[ℤ] R) {C : Matrix ι ι ℚ}
    (he : ∀ x y, B (e x : E) (e y : E) = pairing C x y) (a b : ι → ℚ) :
    B (∑ i, a i • modelVec e i) (∑ j, b j • modelVec e j) =
      ∑ i, ∑ j, a i * C i j * b j := by
  simp only [BilinForm.sum_left, BilinForm.smul_left, BilinForm.sum_right, BilinForm.smul_right,
    pair_modelVec B e he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The bilinear form in model coordinates is the Gram quadratic form. -/
theorem pairing_coords (e : (ι → ℤ) ≃ₗ[ℤ] R) {C : Matrix ι ι ℚ}
    (he : ∀ x y, B (e x : E) (e y : E) = pairing C x y)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (x y : E) :
    B x y = ∑ i, ∑ j, coords e hspan x i * C i j * coords e hspan y j := by
  conv_lhs => rw [← sum_coords_smul e hspan x, ← sum_coords_smul e hspan y]
  exact pair_sum_smul B e he _ _

theorem pair_modelVec_left (e : (ι → ℤ) ≃ₗ[ℤ] R) {C : Matrix ι ι ℚ}
    (he : ∀ x y, B (e x : E) (e y : E) = pairing C x y)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (i : ι) (x : E) :
    B (modelVec e i) x = ∑ j, C i j * coords e hspan x j := by
  rw [pairing_coords B e he hspan, coords_modelVec]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- Membership in the dual of the model lattice: integer pairings with the
model vectors. -/
theorem mem_dualR_iff (hsym : B.IsSymm) (e : (ι → ℤ) ≃ₗ[ℤ] R) {C : Matrix ι ι ℚ}
    (he : ∀ x y, B (e x : E) (e y : E) = pairing C x y)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (x : E) :
    x ∈ B.dualSubmodule R ↔ ∀ i, ∃ z : ℤ, ∑ j, C i j * coords e hspan x j = z := by
  constructor
  · intro hx i
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp (hx _ (modelVec_mem e i))
    refine ⟨z, ?_⟩
    rw [← pair_modelVec_left B e he hspan, hsym.eq]
    exact hz.symm
  · intro h
    rw [← span_modelVec e]
    apply RootSaturation.mem_dual_of_generators
    rintro _ ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := h i
    exact ⟨z, by rw [hsym.eq, pair_modelVec_left B e he hspan, hz]⟩

/-- An integral overlattice of `R` lies in the dual of `R`. -/
theorem Λ_le_dualR {Λ : Submodule ℤ E} (hR : R ≤ Λ) (hΛ : Λ ≤ B.dualSubmodule Λ) :
    Λ ≤ B.dualSubmodule R :=
  fun _ hx y hy => hΛ hx y (hR hy)

theorem map_inv_mul_map (G : Matrix ι ι ℤ) (hdet : IsUnit G.det) :
    G⁻¹.map (Int.cast : ℤ → ℚ) * G.map (Int.cast : ℤ → ℚ) = 1 := by
  have h := congrArg (Int.castRingHom ℚ).mapMatrix (Matrix.nonsing_inv_mul G hdet)
  rwa [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at h

/-- With a unit-determinant integer Gram matrix, dual vectors have integer
coordinates. -/
theorem coords_int_of_mem_dual (hsym : B.IsSymm) (e : (ι → ℤ) ≃ₗ[ℤ] R) (G : Matrix ι ι ℤ)
    (he : ∀ x y, B (e x : E) (e y : E) = pairing (G.map (Int.cast : ℤ → ℚ)) x y)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (hdet : IsUnit G.det) (x : E)
    (hx : x ∈ B.dualSubmodule R) (i : ι) : ∃ z : ℤ, coords e hspan x i = z := by
  rw [mem_dualR_iff B hsym e he hspan] at hx
  choose w hw using hx
  have hG : G.map (Int.cast : ℤ → ℚ) *ᵥ coords e hspan x = fun i => (w i : ℚ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    exact hw i
  have hc : coords e hspan x = G⁻¹.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (w i : ℚ) := by
    rw [← hG, Matrix.mulVec_mulVec, map_inv_mul_map G hdet, Matrix.one_mulVec]
  refine ⟨∑ j, G⁻¹ i j * w j, ?_⟩
  rw [hc]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

/-- Transport: an integral overlattice of a full-rank unimodular model lattice
is the model lattice itself. -/
theorem eq_of_isUnit_det (hsym : B.IsSymm) {Λ : Submodule ℤ E} (hR : R ≤ Λ)
    (hΛ : Λ ≤ B.dualSubmodule Λ) (e : (ι → ℤ) ≃ₗ[ℤ] R) (G : Matrix ι ι ℤ)
    (he : ∀ x y, B (e x : E) (e y : E) = pairing (G.map (Int.cast : ℤ → ℚ)) x y)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (hdet : IsUnit G.det) : Λ = R := by
  refine le_antisymm (fun x hx => ?_) hR
  rw [mem_R_iff e hspan]
  exact coords_int_of_mem_dual B hsym e G he hspan hdet x (Λ_le_dualR B hR hΛ hx)

/-- The same statement from a `HasModel` hypothesis. -/
theorem eq_of_hasModel (hsym : B.IsSymm) {Λ : Submodule ℤ E} (hR : R ≤ Λ)
    (hΛ : Λ ≤ B.dualSubmodule Λ) (G : Matrix ι ι ℤ)
    (hmodel : HasModel B R (G.map (Int.cast : ℤ → ℚ)))
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (hdet : IsUnit G.det) : Λ = R := by
  obtain ⟨e, he⟩ := hmodel
  exact eq_of_isUnit_det B hsym hR hΛ e G he hspan hdet

end Transport

/-! ### Gram determinants of integer bases of a unimodular lattice -/

section GramDet

open LatticeGramBasis

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {n : ℕ}

/-- Every integer basis of a positive even unimodular lattice has Gram
determinant one: it differs from `LatticeGramBasis.basis` by a unimodular
change of basis. -/
theorem gram_det_basis (h : PositiveEvenUnimodular B L n) (b : Module.Basis (Fin n) ℤ L) :
    (Matrix.of fun i j => B (b i) (b j)).det = 1 := by
  have hb : ∀ j, (b j : E) =
      ∑ k, (((basis h).toMatrix b k j : ℤ) : ℚ) • (basis h k : E) := by
    intro j
    conv_lhs => rw [← (basis h).sum_toMatrix_smul_self b j]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  have hgram : Matrix.of (fun i j => B (b i) (b j)) =
      (((basis h).toMatrix b).map (Int.cast : ℤ → ℚ))ᵀ * gram h *
        ((basis h).toMatrix b).map Int.cast := by
    ext i j
    rw [Matrix.of_apply, hb i, hb j, pair_sum h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hu : IsUnit ((basis h).toMatrix b).det := by
    have h1 := congrArg Matrix.det ((basis h).toMatrix_mul_toMatrix_flip b)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_int,
    gram_det_eq_one h]
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] <;> norm_num

end GramDet

/-! ### The `E8` lattice is unimodular -/

section E8

open RootLatticeD E8Lattice ThreeArmCartan

theorem dual_e8_le : (dotForm 8).dualSubmodule e8Lattice ≤ e8Lattice := by
  intro x hx
  have hxD : x ∈ (dotForm 8).dualSubmodule (dLattice 8) := fun y hy => hx y (dLattice_le_e8 hy)
  obtain ⟨c, hc, hk⟩ := dual_integer_shift 8 (by norm_num) x hxD
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ half8_mem)
  change (m : ℚ) = dotForm 8 x (half 8) at hm
  rw [dotForm_half_right] at hm
  refine ⟨?_, m, by linarith⟩
  rcases hc with rfl | rfl
  · exact Or.inl fun i => by simpa using hk i
  · refine Or.inr fun i => ?_
    obtain ⟨k, hk⟩ := hk i
    refine ⟨k, ?_⟩
    simp only [Pi.sub_apply, one_smul, half_apply] at hk
    linarith

/-- The `E8` lattice is self-dual. -/
theorem e8_dual : (dotForm 8).dualSubmodule e8Lattice = e8Lattice :=
  le_antisymm dual_e8_le e8Lattice_integral

theorem e8_isLattice : Submodule.IsFullLattice ℚ e8Lattice := by
  refine
    { toIsLattice := Submodule.IsLattice.of_fg ℚ ?_,
      span_eq_top := ?_ }
  · rw [← e8Simple_span]
    exact Submodule.fg_span (Set.finite_range _)
  · apply top_unique
    rw [← e8Simple_span_rat]
    apply Submodule.span_mono
    rintro _ ⟨v, rfl⟩
    exact e8Simple_mem v

theorem e8_finrank : Module.finrank ℤ e8Lattice = 8 := by
  rw [← e8Coordinates.finrank_eq, Module.finrank_fintype_fun_eq_card, vertex_card]

theorem e8_positiveEvenUnimodular : PositiveEvenUnimodular (dotForm 8) e8Lattice 8 :=
  ⟨e8_isLattice, dotForm_isSymm 8, dotForm_posDef 8, e8Lattice_even,
    e8_dual, e8_finrank⟩

/-- The vertices of the `E8` diagram enumerated by `Fin 8`. -/
noncomputable def vertexFin : Vertex ![1, 2, 4] ≃ Fin 8 := Fintype.equivFinOfCardEq vertex_card

/-- The simple-root integer basis of `E8`, indexed by `Fin 8`. -/
noncomputable def e8Basis : Module.Basis (Fin 8) ℤ e8Lattice :=
  ((Pi.basisFun ℤ (Vertex ![1, 2, 4])).map e8Coordinates).reindex vertexFin

theorem e8Basis_apply (i : Fin 8) :
    e8Basis i = e8Coordinates (Pi.single (vertexFin.symm i) 1) := by
  simp [e8Basis, Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basisFun_apply]

theorem e8Basis_gram (i j : Fin 8) :
    dotForm 8 (e8Basis i) (e8Basis j) =
      matrix ![1, 2, 4] (vertexFin.symm i) (vertexFin.symm j) := by
  rw [e8Basis_apply, e8Basis_apply, e8Coordinates_pairing, pairing_single]

/-- The `E8` Cartan matrix has determinant one. -/
theorem e8_det_one : (matrix ![1, 2, 4]).det = 1 := by
  have hdet := gram_det_basis e8_positiveEvenUnimodular e8Basis
  rw [← Matrix.det_submatrix_equiv_self vertexFin.symm]
  convert hdet using 2
  ext i j
  rw [Matrix.submatrix_apply, Matrix.of_apply, e8Basis_gram]

/-- The three-arm Cartan matrix with integer entries. -/
def cartanInt (len : Fin 3 → ℕ) : Matrix (Vertex len) (Vertex len) ℤ
  | none, none => 2
  | none, some a => if a.2.val = 0 then -1 else 0
  | some a, none => if a.2.val = 0 then -1 else 0
  | some a, some b => if a.1 = b.1 then
      (if a.2.val = b.2.val then 2 else 0) -
      (if b.2.val = a.2.val+1 then 1 else 0) -
      (if b.2.val+1 = a.2.val then 1 else 0) else 0

theorem cartanInt_map (len : Fin 3 → ℕ) :
    (cartanInt len).map (Int.cast : ℤ → ℚ) = matrix len := by
  ext i j
  rcases i with _ | a <;> rcases j with _ | b <;>
    simp only [Matrix.map_apply, cartanInt, matrix] <;> push_cast <;> rfl

theorem e8_cartanInt_det : (cartanInt ![1, 2, 4]).det = 1 := by
  have h : (((cartanInt ![1, 2, 4]).det : ℤ) : ℚ) = 1 := by
    rw [← e8_det_one, ← cartanInt_map]
    exact RingHom.map_det (Int.castRingHom ℚ) _
  exact_mod_cast h

end E8

/-! ### Two orthogonal `E8` sublattices of an even unimodular rank-16 lattice -/

section TwoE8

open ThreeArmCartan E8Lattice

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}

/-- The block-diagonal integer Cartan matrix of `E8 ⊕ E8`. -/
def e8e8Int : Matrix (Vertex ![1, 2, 4] ⊕ Vertex ![1, 2, 4])
    (Vertex ![1, 2, 4] ⊕ Vertex ![1, 2, 4]) ℤ :=
  Matrix.fromBlocks (cartanInt ![1, 2, 4]) 0 0 (cartanInt ![1, 2, 4])

theorem e8e8Int_map :
    e8e8Int.map (Int.cast : ℤ → ℚ) =
      Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4]) := by
  rw [e8e8Int, Matrix.fromBlocks_map, cartanInt_map, Matrix.map_zero _ Int.cast_zero]

theorem e8e8Int_det : e8e8Int.det = 1 := by
  rw [e8e8Int, Matrix.det_fromBlocks_zero₂₁, e8_cartanInt_det, one_mul]

/-- An even unimodular lattice of rank sixteen containing two orthogonal
`E8` model sublattices whose sum has full rank is their orthogonal sum, and
it has the block-diagonal Cartan model. -/
theorem eq_sup_of_two_e8 {Λ R₁ R₂ : Submodule ℤ E} (hΛ : PositiveEvenUnimodular B Λ 16)
    (h₁ : R₁ ≤ Λ) (h₂ : R₂ ≤ Λ)
    (m₁ : HasModel B R₁ (matrix ![1, 2, 4])) (m₂ : HasModel B R₂ (matrix ![1, 2, 4]))
    (horth : ∀ x ∈ R₁, ∀ y ∈ R₂, B x y = 0)
    (hspan : Submodule.span ℚ ((R₁ ⊔ R₂ : Submodule ℤ E) : Set E) = ⊤) :
    Λ = R₁ ⊔ R₂ ∧
      HasModel B Λ (Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4])) := by
  obtain ⟨e₁, he₁⟩ := m₁
  obtain ⟨e₂, he₂⟩ := m₂
  set v : Vertex ![1, 2, 4] ⊕ Vertex ![1, 2, 4] → E := Sum.elim (modelVec e₁) (modelVec e₂)
    with hv
  have hspanZ : Submodule.span ℤ (Set.range v) = R₁ ⊔ R₂ := by
    rw [hv, Set.Sum.elim_range, Submodule.span_union, span_modelVec, span_modelVec]
  have hfin : Module.finrank ℚ E = 16 := (integer_finrank Λ hΛ.1).symm.trans hΛ.2.2.2.2.2
  have hli : LinearIndependent ℚ v := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [← Submodule.span_span_of_tower ℤ ℚ, hspanZ, hspan]
    · rw [Fintype.card_sum, vertex_card, hfin]
  have hmodel := span_hasModel B v hli
  have hgram : (fun i j => B (v i) (v j)) =
      Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4]) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact pair_modelVec B e₁ he₁ i j
    · exact horth _ (modelVec_mem e₁ i) _ (modelVec_mem e₂ j)
    · rw [hv, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        hΛ.2.1.eq]
      exact horth _ (modelVec_mem e₁ j) _ (modelVec_mem e₂ i)
    · exact pair_modelVec B e₂ he₂ i j
  rw [hspanZ, hgram] at hmodel
  have heq : Λ = R₁ ⊔ R₂ :=
    eq_of_hasModel B hΛ.2.1 (sup_le h₁ h₂) hΛ.integral e8e8Int (e8e8Int_map ▸ hmodel) hspan
      (e8e8Int_det ▸ isUnit_one)
  exact ⟨heq, heq ▸ hmodel⟩

end TwoE8

end IntegralLattices.RootOverlatticeTransport
