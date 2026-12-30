import KovalSRG69.Det8.Bijection
import IntegralLattices.LatticeThetaAnalytic
import SMSFormula.Statements

/-!
# From an odd unimodular lattice to a Gram matrix

The catalogue of the 665 odd unimodular lattices of rank 25 (`Catalogue/`) and its completeness `typeI_complete`
(from the mass formula `mass_typeI 25` of the SMS library) are stated for integer Gram matrices `G` with
`IsPosDefGram G ∧ IsTypeI G`.  The lattices of Kovaľ's argument are `ℤ`-submodules of a rational space with a form
(`OddUnimodular`).  The bridge:

* `exists_gram`: an odd unimodular lattice `U` of rank `n` has a `ℤ`-basis; its Gram matrix `G` is a symmetric
  integer matrix, positive definite over `ℝ`, of determinant 1 (the dual basis lies in `U^# = U`, so `G P = 1` with
  an integer matrix `P`), with a vector of odd norm; and the coordinates `φ : U ≃ ℤⁿ` are an isometry:
  `B x y = φ(x)ᵀ G φ(y)`.
* `exists_coords_of_isometric`: if `G` is isometric to `G'` (`Isometric G G'`: `Mᵀ G' M = G`, `M ∈ GLₙ(ℤ)`), the
  coordinates can be changed to an isometry onto `(ℤⁿ, G')`.

So for an odd unimodular `U` of rank 25 with a root `t`, `typeI_complete` gives a row `G_k` and coordinates
`ψ : U ≃ ℤ²⁵` with `B x y = ψ(x)ᵀ G_k ψ(y)`; in particular `ψ(t)ᵀ G_k ψ(t) = 2`.
-/

namespace KovalSRG69.Det8

open LinearMap (BilinForm)
open IntegralLattices EvenUnimodular EvenExtension
open scoped Matrix

variable {E' : Type*} [AddCommGroup E'] [Module ℚ E'] {B' : BilinForm ℚ E'} {U : Submodule ℤ E'} {n : ℕ}

theorem OddUnimodular.isFullLattice (hU : OddUnimodular B' U n) : Submodule.IsFullLattice ℚ U :=
  { toIsLattice := Submodule.IsLattice.of_fg ℚ hU.fg, span_eq_top := hU.span }

theorem OddUnimodular.exists_basis (hU : OddUnimodular B' U n) : Nonempty (Module.Basis (Fin n) ℤ U) := by
  let := hU.isFullLattice
  have := Submodule.IsLattice.free ℚ U
  have := Submodule.IsLattice.finite ℚ U
  exact ⟨Module.finBasisOfFinrankEq ℤ U (by rw [integer_finrank U hU.isFullLattice, hU.rank])⟩

namespace GramBridge

/-- The same vectors as a rational basis of the space. -/
noncomputable def qbasis (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) : Module.Basis (Fin n) ℚ E' :=
  letI := hU.isFullLattice
  b.extendOfIsFullLattice ℚ

theorem qbasis_apply (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (i : Fin n) :
    qbasis hU b i = (b i : E') :=
  letI := hU.isFullLattice
  Module.Basis.extendOfIsFullLattice_apply ℚ b i

variable (B') in
/-- The rational Gram matrix of a basis. -/
noncomputable def gramQ (b : Module.Basis (Fin n) ℤ U) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => B' (b i) (b j)

theorem gramQ_apply (b : Module.Basis (Fin n) ℤ U) (i j : Fin n) : gramQ B' b i j = B' (b i) (b j) := rfl

theorem gramQ_int (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (i j : Fin n) :
    ∃ z : ℤ, gramQ B' b i j = z :=
  int_of_mem_one (hU.integral (b i).2 _ (b j).2)

/-- The integer Gram matrix. -/
noncomputable def gramZ (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => Classical.choose (gramQ_int hU b i j)

theorem gramQ_eq_map (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) :
    gramQ B' b = (gramZ hU b).map (Int.cast : ℤ → ℚ) := by
  ext i j
  exact Classical.choose_spec (gramQ_int hU b i j)

theorem gramZ_cast (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (i j : Fin n) :
    ((gramZ hU b i j : ℤ) : ℚ) = B' (b i) (b j) := by
  rw [← gramQ_apply, gramQ_eq_map hU b, Matrix.map_apply]

theorem pair_sum (b : Module.Basis (Fin n) ℤ U) (x y : Fin n → ℚ) :
    B' (∑ i, x i • (b i : E')) (∑ j, y j • (b j : E')) = ∑ i, ∑ j, x i * gramQ B' b i j * y j := by
  simp only [BilinForm.sum_left, BilinForm.smul_left]
  simp only [BilinForm.sum_right, BilinForm.smul_right, gramQ_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_smul_basis_ne_zero (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) {x : Fin n → ℚ}
    (hx : x ≠ 0) : ∑ i, x i • (b i : E') ≠ 0 := by
  intro h0
  apply hx
  have h1 : ∑ i, x i • qbasis hU b i = 0 := by simpa only [qbasis_apply] using h0
  funext i
  exact Fintype.linearIndependent_iff.mp (qbasis hU b).linearIndependent x h1 i

theorem gramQ_posDef (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) : (gramQ B' b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact Matrix.IsHermitian.ext fun i j => by rw [star_trivial, gramQ_apply, gramQ_apply, hU.symm.eq]
  · rw [star_trivial, LatticeThetaAnalytic.dotProduct_mulVec_eq, ← pair_sum]
    exact hU.pos _ (sum_smul_basis_ne_zero hU b hx)

theorem gramQ_det_isUnit (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) : IsUnit (gramQ B' b).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (gramQ_posDef hU b).isUnit

omit [Module ℚ E'] in
theorem span_range_basis (b : Module.Basis (Fin n) ℤ U) : Submodule.span ℤ (Set.range fun i => (b i : E')) = U := by
  have hspan := congrArg (Submodule.map U.subtype) b.span_eq
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at hspan

variable (B') in
/-- The dual basis, expanded in the basis through the inverse Gram matrix. -/
noncomputable def dualVec (b : Module.Basis (Fin n) ℤ U) (i : Fin n) : E' := ∑ k, (gramQ B' b)⁻¹ i k • (b k : E')

theorem pair_dualVec_basis (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (i j : Fin n) :
    B' (dualVec B' b i) (b j) = if i = j then 1 else 0 := by
  rw [dualVec]
  simp only [BilinForm.sum_left, BilinForm.smul_left]
  rw [show (∑ k, (gramQ B' b)⁻¹ i k * B' (b k) (b j)) = ((gramQ B' b)⁻¹ * gramQ B' b) i j from rfl,
    Matrix.nonsing_inv_mul _ (gramQ_det_isUnit hU b), Matrix.one_apply]

theorem dualVec_mem (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (i : Fin n) : dualVec B' b i ∈ U := by
  apply hU.unimodular
  have hmem := RootSaturation.mem_dual_of_generators B' (Set.range fun k => (b k : E')) (dualVec B' b i) ?_
  · rwa [span_range_basis b] at hmem
  · rintro _ ⟨j, rfl⟩
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [pair_dualVec_basis hU]
    split_ifs <;> simp

/-- Column `i` holds the coordinates of the `i`-th dual basis vector. -/
noncomputable def dualChange (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i => b.equivFun ⟨dualVec B' b i, dualVec_mem hU b i⟩ j

omit [Module ℚ E'] in
theorem sum_coords_smul (b : Module.Basis (Fin n) ℤ U) (v : U) : ∑ i, b.equivFun v i • (b i : E') = v := by
  have h := congrArg Subtype.val (b.sum_equivFun v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using h

theorem dualVec_eq_sum (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (i : Fin n) :
    dualVec B' b i = ∑ j, ((dualChange hU b j i : ℤ) : ℚ) • (b j : E') := by
  simp only [Int.cast_smul_eq_zsmul]
  exact (sum_coords_smul b ⟨dualVec B' b i, dualVec_mem hU b i⟩).symm

/-- `G P = 1` over `ℤ`: the dual basis vectors pair `δ_ij` with the basis. -/
theorem gramZ_mul_dualChange (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) :
    gramZ hU b * dualChange hU b = 1 := by
  have hQ : (gramZ hU b * dualChange hU b).map (Int.cast : ℤ → ℚ) = 1 := by
    have hmul : (gramZ hU b * dualChange hU b).map (Int.cast : ℤ → ℚ) =
        (gramZ hU b).map (Int.cast : ℤ → ℚ) * (dualChange hU b).map (Int.cast : ℤ → ℚ) :=
      Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [hmul]
    ext i j
    have hd := pair_dualVec_basis hU b j i
    rw [hU.symm.eq, dualVec_eq_sum hU b j] at hd
    simp only [BilinForm.sum_right, BilinForm.smul_right] at hd
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, gramZ_cast]
    rw [show (if i = j then (1 : ℚ) else 0) = if j = i then 1 else 0 by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, Ne.symm hij], ← hd]
    exact Finset.sum_congr rfl fun k _ => by ring
  ext i j
  have h := congrArg (fun M => M i j) hQ
  simp only [Matrix.map_apply, Matrix.one_apply] at h
  have h' : (((gramZ hU b * dualChange hU b) i j : ℤ) : ℚ) = ((if i = j then 1 else 0 : ℤ) : ℚ) := by
    rw [h]
    split_ifs <;> simp
  rw [Matrix.one_apply]
  exact_mod_cast h'

theorem gramZ_posDef (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) :
    ((gramZ hU b).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [← gramQ_eq_map]
  exact gramQ_posDef hU b

theorem gramZ_det (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) : (gramZ hU b).det = 1 := by
  have h := congrArg Matrix.det (gramZ_mul_dualChange hU b)
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hu : IsUnit (gramZ hU b).det := IsUnit.of_mul_eq_one _ h
  have hpos : (0 : ℚ) < ((gramZ hU b).map (Int.cast : ℤ → ℚ)).det := (gramZ_posDef hU b).det_pos
  rw [LatticeGramBasis.det_map_int] at hpos
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · exact h1
  · rw [h1] at hpos
    norm_num at hpos

/-- The coordinates are an isometry onto `(ℤⁿ, G)`. -/
theorem form_eq_gram (hU : OddUnimodular B' U n) (b : Module.Basis (Fin n) ℤ U) (x y : U) :
    B' x y = ((b.equivFun x ⬝ᵥ gramZ hU b *ᵥ b.equivFun y : ℤ) : ℚ) := by
  rw [LatticeThetaAnalytic.dotProduct_mulVec_eq]
  push_cast
  simp only [gramZ_cast]
  conv_lhs => rw [← sum_coords_smul b x, ← sum_coords_smul b y]
  simp only [← Int.cast_smul_eq_zsmul ℚ]
  rw [pair_sum]
  simp only [gramQ_apply]

end GramBridge

open GramBridge in
/-- **The Gram matrix of an odd unimodular lattice.**  An odd unimodular lattice `U` of rank `n` has coordinates
`φ : U ≃ ℤⁿ` and a Gram matrix `G` with `IsPosDefGram G` and `IsTypeI G` (the conditions of the SMS library and of
`typeI_complete`) such that `B x y = φ(x)ᵀ G φ(y)`. -/
theorem exists_gram (hU : OddUnimodular B' U n) :
    ∃ (G : Matrix (Fin n) (Fin n) ℤ) (φ : U ≃ₗ[ℤ] (Fin n → ℤ)),
      SMSFormula.Statements.IsPosDefGram G ∧ SMSFormula.Statements.IsTypeI G ∧
      ∀ x y : U, B' x y = ((φ x ⬝ᵥ G *ᵥ φ y : ℤ) : ℚ) := by
  obtain ⟨b⟩ := hU.exists_basis
  refine ⟨gramZ hU b, b.equivFun, ⟨LatticeThetaAnalytic.isSymm_of_posDef _ (gramZ_posDef hU b),
    LatticeThetaAnalytic.posDef_real _ (gramZ_posDef hU b)⟩, ⟨gramZ_det hU b, ?_⟩, form_eq_gram hU b⟩
  obtain ⟨x, hx, k, hk⟩ := hU.odd
  refine ⟨b.equivFun ⟨x, hx⟩, k, ?_⟩
  have h := form_eq_gram hU b ⟨x, hx⟩ ⟨x, hx⟩
  change B' x x = _ at h
  rw [hk] at h
  exact_mod_cast h.symm

/-- `(M x)ᵀ G' (M y) = xᵀ (Mᵀ G' M) y`. -/
theorem mulVec_dotProduct_mulVec {R : Type*} [CommRing R] (M G' : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    (M *ᵥ x) ⬝ᵥ G' *ᵥ (M *ᵥ y) = x ⬝ᵥ (Mᵀ * G' * M) *ᵥ y := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Mᵀ, Matrix.vecMul_transpose]

/-- Coordinates of `U` with Gram matrix `G`, and an isometry `G ≅ G'` (`Mᵀ G' M = G`), give coordinates with Gram
matrix `G'`: `x ↦ M φ(x)`. -/
theorem exists_coords_of_isometric {G G' : Matrix (Fin n) (Fin n) ℤ} {φ : U ≃ₗ[ℤ] (Fin n → ℤ)}
    (hφ : ∀ x y : U, B' x y = ((φ x ⬝ᵥ G *ᵥ φ y : ℤ) : ℚ)) (hiso : SMSFormula.Statements.Isometric G G') :
    ∃ ψ : U ≃ₗ[ℤ] (Fin n → ℤ), ∀ x y : U, B' x y = ((ψ x ⬝ᵥ G' *ᵥ ψ y : ℤ) : ℚ) := by
  obtain ⟨M, hM, hMG⟩ := hiso
  have hbij : Function.Bijective (Matrix.mulVecLin M) := by
    obtain ⟨u, rfl⟩ := hM
    refine ⟨fun x y h => ?_, fun y => ⟨(↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ y, ?_⟩⟩
    · have h' := congrArg ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ ·) h
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using h'
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  refine ⟨φ.trans (LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij), fun x y => ?_⟩
  rw [hφ x y]
  change _ = (((M *ᵥ φ x) ⬝ᵥ G' *ᵥ (M *ᵥ φ y) : ℤ) : ℚ)
  rw [mulVec_dotProduct_mulVec, hMG]

/-- **Coordinates in a complete list of Gram matrices.**  If every odd unimodular Gram matrix of rank `n` is isometric
to one of the `G k` (the first conclusion of `typeI_complete`), then every odd unimodular lattice `U` of rank `n` has
coordinates `ψ : U ≃ ℤⁿ` in which its form is some `G k`: `B x y = ψ(x)ᵀ G_k ψ(y)`. -/
theorem exists_row_coords {ι : Type*} (G : ι → Matrix (Fin n) (Fin n) ℤ)
    (hcomplete : ∀ H, SMSFormula.Statements.IsPosDefGram H → SMSFormula.Statements.IsTypeI H →
      ∃ k, SMSFormula.Statements.Isometric H (G k))
    (hU : OddUnimodular B' U n) :
    ∃ (k : ι) (ψ : U ≃ₗ[ℤ] (Fin n → ℤ)), ∀ x y : U, B' x y = ((ψ x ⬝ᵥ G k *ᵥ ψ y : ℤ) : ℚ) := by
  obtain ⟨H, φ, hpos, htype, hφ⟩ := exists_gram hU
  obtain ⟨k, hk⟩ := hcomplete H hpos htype
  obtain ⟨ψ, hψ⟩ := exists_coords_of_isometric hφ hk
  exact ⟨k, ψ, hψ⟩

end KovalSRG69.Det8
