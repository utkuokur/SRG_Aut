import SRG88O5O11.LeechBridge
import SRG88O5O11.LeechRootless
import IntegralLattices.LatticeGramBasis
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# A rootless positive even unimodular lattice of rank 24 is the Leech lattice (rational form)

`exists_leech_basis`: for a lattice `L` in a rational space with a form `B` (`PositiveEvenUnimodular B L 24`
of IntegralLattices) without vectors of norm 2, there are `b₀, …, b₂₃ ∈ L` spanning `L`
over `ℤ` whose Gram matrix is `leechGram = M Mᵀ / 8`, `M` the integer generator matrix of the Leech
lattice of the vendored sphere-packing library.

Route: `LeechBridge.exists_inner_eq` embeds the rational space isometrically into `ℝ²⁴`; the image `L'`
of `L` is the `ℤ`-span of an `ℝ`-basis (its Gram matrix has determinant 1), even, rootless and of
covolume 1 (`|det|² = det Gram = 1`).  `LeechRootless.isometric_leech_of_rootless` gives an isometry
`e` of `ℝ²⁴` with `e '' L' = Leech`; after a translation it is linear (Mazur–Ulam), and the preimages of
the Leech generators are the `bᵢ`.
-/

namespace SRG88O5O11.LeechBridge

open LinearMap (BilinForm)
open MeasureTheory Matrix
open SpherePacking.Dim24 SpherePacking.Dim24.Uniqueness
open IntegralLattices IntegralLattices.EvenUnimodular IntegralLattices.LatticeGramBasis
  IntegralLattices.EvenExtension
open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The Gram matrix of the Leech generators: `M Mᵀ / 8`. -/
def leechGram : Matrix (Fin 24) (Fin 24) ℚ :=
  Matrix.of fun i j => ((∑ k, leechGeneratorMatrixInt i k * leechGeneratorMatrixInt j k : ℤ) : ℚ) / 8

theorem inner_leechGeneratorRows (i j : Fin 24) :
    ⟪leechGeneratorRows i, leechGeneratorRows j⟫ = ((leechGram i j : ℚ) : ℝ) := by
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have h8' : Real.sqrt 8 ≠ 0 := by positivity
  simp only [leechGeneratorRows, leechGeneratorRowsUnscaled, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, leechGram, Matrix.of_apply,
    RCLike.conj_to_real]
  push_cast
  rw [Finset.sum_div]
  rw [← mul_assoc, ← mul_inv, h8, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The standard fundamental domain of `ℝ²⁴` has volume 1 (from the vendored library, where it is
private). -/
theorem volume_real_fundamentalDomain_std :
    (volume : Measure ℝ²⁴).real
        (ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis)) = 1 := by
  let f : ℝ²⁴ ≃L[ℝ] (Fin 24 → ℝ) := EuclideanSpace.equiv (Fin 24) ℝ
  have hf : MeasurePreserving (fun x : ℝ²⁴ => (f x)) volume volume := by
    simpa [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using!
      (PiLp.volume_preserving_ofLp (ι := Fin 24))
  have hb :
      ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis).map f.toLinearEquiv =
        Pi.basisFun ℝ (Fin 24) := by
    rfl
  have himage :
      f.toLinearEquiv '' ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis) =
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 24)) := by
    simpa [hb] using
      (ZSpan.map_fundamentalDomain
        (b := (EuclideanSpace.basisFun (Fin 24) ℝ).toBasis) f.toLinearEquiv)
  have hpre :
      f ⁻¹' (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 24))) =
        ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis) := by
    simpa
        [Set.preimage_image_eq (f := fun x : ℝ²⁴ => f x)
          (s := ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis))
          f.injective]
      using congrArg (fun s => (fun x : ℝ²⁴ => f x) ⁻¹' s) himage.symm
  have hcube :
      (volume : Measure (Fin 24 → ℝ)).real
          (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 24))) = 1 := by
    have hmat : (Matrix.of (Pi.basisFun ℝ (Fin 24)) : Matrix (Fin 24) (Fin 24) ℝ) = 1 := by
      ext i j
      simp [Matrix.of_apply, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    simp [ZSpan.volume_real_fundamentalDomain, hmat]
  have hmeas :
      NullMeasurableSet (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 24))) :=
    (ZSpan.fundamentalDomain_measurableSet (b := (Pi.basisFun ℝ (Fin 24)))).nullMeasurableSet
  have := hf.measureReal_preimage hmeas
  simpa [hpre, hcube] using this

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- **A rootless positive even unimodular lattice of rank 24 has a `ℤ`-spanning family with the Gram
matrix of the Leech generators.** -/
theorem exists_leech_basis {B : BilinForm ℚ E} {L : Submodule ℤ E}
    (h : PositiveEvenUnimodular B L 24) (hroot : ∀ x ∈ L, B x x ≠ 2) :
    ∃ b : Fin 24 → E, (∀ i, b i ∈ L) ∧ Submodule.span ℤ (Set.range b) = L ∧
      ∀ i j, B (b i) (b j) = leechGram i j := by
  classical
  let := h.1
  -- the rational space has dimension 24
  have hfin : FiniteDimensional ℚ E := by
    obtain ⟨S, hS⟩ := h.1.fg
    have hspan : Submodule.span ℚ (S : Set E) = ⊤ := by
      rw [← h.1.span_eq_top, ← hS, Submodule.span_span_of_tower]
    exact Module.Finite.of_fg_top ⟨S, hspan⟩
  have hn : Module.finrank ℚ E = 24 := by
    rw [← integer_finrank L h.1, h.2.2.2.2.2]
  have hBpos : ∀ x : E, x ≠ 0 → 0 < B x x := fun x hx => by simpa using h.2.2.1 x hx
  obtain ⟨φ, hφ⟩ := exists_inner_eq hn h.2.1 h.2.2.1
  have hφinj : ∀ x y, φ x = φ y → x = y := by
    intro x y hxy
    by_contra hne
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
    have h0 : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 := hφ (x - y) (x - y)
    rw [h0, inner_zero_left] at h1
    have h2 : (B (x - y) (x - y) : ℚ) = 0 := by exact_mod_cast h1.symm
    exact (hBpos _ hz).ne' h2
  -- the basis of `L` and its image
  set b0 := LatticeGramBasis.basis h with hb0
  set w : Fin 24 → ℝ²⁴ := fun i => φ (b0 i : E) with hwdef
  have hw : ∀ i j, ⟪w i, w j⟫ = ((LatticeGramBasis.gram h i j : ℚ) : ℝ) := fun i j => by
    rw [LatticeGramBasis.gram_apply]; exact hφ _ _
  have hdet : ((LatticeGramBasis.gram h).map (fun q : ℚ => (q : ℝ))).det = 1 := by
    rw [← Rat.cast_det, LatticeGramBasis.gram_det_eq_one h, Rat.cast_one]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hG : ((LatticeGramBasis.gram h).map (fun q : ℚ => (q : ℝ))) *ᵥ g = 0 := by
      funext j
      have h1 := congrArg (fun v => ⟪w j, v⟫) hg
      simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw j k]
      ring
    have := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; norm_num) hG
    exact congrFun this i
  have hcard : Fintype.card (Fin 24) = Module.finrank ℝ ℝ²⁴ := by simp
  let wb : Module.Basis (Fin 24) ℝ ℝ²⁴ := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hwb : ⇑wb = w := funext fun i => by simp [wb]
  set L' : Submodule ℤ ℝ²⁴ := Submodule.span ℤ (Set.range wb) with hL'
  have : DiscreteTopology L' :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range wb)))
  have hZ : IsZLattice ℝ L' := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range wb)))
  -- membership in `L'`
  have hmem : ∀ v, v ∈ L' ↔ ∃ x ∈ L, φ x = v := by
    intro v
    rw [hL', hwb, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ i, c i • (b0 i : E), L.sum_mem fun i _ => L.smul_mem _ (b0 i).2, ?_⟩
      simp [hwdef, map_sum, map_zsmul]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i => b0.repr ⟨x, hx⟩ i, ?_⟩
      have hsum' : ∑ i, b0.repr ⟨x, hx⟩ i • (b0 i : E) = x := by
        have h2 := congrArg Subtype.val (b0.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at h2
        simpa only [Submodule.coe_smul] using h2
      calc ∑ i, b0.repr ⟨x, hx⟩ i • w i = φ (∑ i, b0.repr ⟨x, hx⟩ i • (b0 i : E)) := by
            simp [hwdef, map_sum, map_zsmul]
        _ = φ x := by rw [hsum']
  -- `L'` is even, rootless and unimodular
  have hEven : EvenNormSq L' := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (hmem v).1 hv
    obtain ⟨m, hm⟩ := h.2.2.2.1 x hx
    have hnn : (0 : ℚ) ≤ B x x := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · exact (hBpos x hx0).le
    have hm0 : 0 ≤ m := by
      have h1 : (0 : ℚ) ≤ 2 * m := hm ▸ hnn
      have h2 : (0 : ℚ) ≤ m := by linarith
      exact_mod_cast h2
    refine ⟨m.toNat, ?_⟩
    have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [← real_inner_self_eq_norm_sq, hφ, hm, hcast]
    push_cast
    ring
  have hRoot : Rootless L' := by
    intro v hv _ hv2
    obtain ⟨x, hx, rfl⟩ := (hmem v).1 hv
    rw [← real_inner_self_eq_norm_sq, hφ] at hv2
    exact hroot x hx (by exact_mod_cast hv2)
  have hUni : Unimodular L' := by
    unfold Unimodular
    rw [ZLattice.covolume_eq_det_mul_measureReal (L := L') (μ := volume) (wb.restrictScalars ℤ)
      ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis), volume_real_fundamentalDomain_std, mul_one]
    have hco : ((↑) ∘ (wb.restrictScalars ℤ) : Fin 24 → ℝ²⁴) = w := by
      funext i
      simp [Module.Basis.restrictScalars_apply, hwb]
    rw [hco, Module.Basis.det_apply]
    set W := ((EuclideanSpace.basisFun (Fin 24) ℝ).toBasis).toMatrix w
    have hWW : Wᵀ * W = (LatticeGramBasis.gram h).map (fun q : ℚ => (q : ℝ)) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.map_apply, ← hw i j, EuclideanSpace.inner_eq_star_dotProduct]
      simp [W, Module.Basis.toMatrix_apply, dotProduct, mul_comm]
    have hsq : W.det ^ 2 = 1 := by
      have h1 := congrArg Matrix.det hWW
      rw [Matrix.det_mul, Matrix.det_transpose, hdet] at h1
      rw [pow_two]
      exact h1
    exact (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).1 (by rw [sq_abs, hsq, one_pow])
  -- the Leech lattice
  obtain ⟨e, he⟩ := LeechRootless.isometric_leech_of_rootless L' hEven hUni hRoot
  have he0 : e 0 ∈ LeechLattice := by
    have h1 : e 0 ∈ e '' (L' : Set ℝ²⁴) := ⟨0, L'.zero_mem, rfl⟩
    rw [he] at h1
    exact h1
  let e' : ℝ²⁴ ≃ᵢ ℝ²⁴ := e.trans (IsometryEquiv.addRight (-(e 0)))
  have he'0 : e' 0 = 0 := by simp [e']
  let f : ℝ²⁴ ≃ₗᵢ[ℝ] ℝ²⁴ := e'.toRealLinearIsometryEquivOfMapZero he'0
  have hf : ∀ x, f x = e x - e 0 := fun x => by simp [f, e', sub_eq_add_neg]
  have hfL : ∀ v, v ∈ L' ↔ f v ∈ LeechLattice := by
    intro v
    rw [hf]
    constructor
    · intro hv
      have h1 : e v ∈ LeechLattice := by
        rw [← SetLike.mem_coe, ← he]
        exact ⟨v, hv, rfl⟩
      exact LeechLattice.sub_mem h1 he0
    · intro hv
      have h1 : e v ∈ LeechLattice := by simpa using LeechLattice.add_mem hv he0
      rw [← SetLike.mem_coe, ← he] at h1
      obtain ⟨u, hu, hue⟩ := h1
      rwa [← e.injective hue]
  have hr : ∀ i, f.symm (leechGeneratorRows i) ∈ L' := by
    intro i
    rw [hfL, LinearIsometryEquiv.apply_symm_apply]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose b hbL hbφ using fun i => (hmem _).1 (hr i)
  refine ⟨b, hbL, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hbL i
    · intro x hx
      have h1 : f (φ x) ∈ LeechLattice := (hfL _).1 ((hmem _).2 ⟨x, hx, rfl⟩)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h1
      have h2 : φ x = φ (∑ i, c i • b i) := by
        apply f.injective
        rw [← hc]
        simp [map_sum, map_zsmul, hbφ]
      rw [hφinj _ _ h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i j
    have h1 := hφ (b i) (b j)
    rw [hbφ i, hbφ j, LinearIsometryEquiv.inner_map_map, inner_leechGeneratorRows] at h1
    exact_mod_cast h1.symm

end SRG88O5O11.LeechBridge
