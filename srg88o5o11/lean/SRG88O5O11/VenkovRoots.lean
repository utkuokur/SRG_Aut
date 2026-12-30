import SRG88O5O11.VenkovFrame
import IntegralLattices.EvenUnimodularRoots
import IntegralLattices.LatticeGramBasis

/-!
# Venkov for the roots of an even unimodular lattice of rank 24

`design_roots`: for a positive even unimodular lattice `L` of rank 24 with root set `R` (vectors of norm 2),
`Σ_{r ∈ R} B(u, r) B(v, r) = (|R| / 12) · B(u, v)` for all `u`, `v` of the rational space.  (The `m = 1` case of
`VenkovFrame.design_coord`, transported along the integer basis of `LatticeGramBasis`.)
-/

namespace SRG88O5O11.VenkovRoots

open LinearMap (BilinForm)
open Matrix IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots
  IntegralLattices.LatticeGramBasis IntegralLattices.LatticeThetaAnalytic SRG88O5O11.VenkovFrame

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E} {n : ℕ}

theorem pair_root (h : PositiveEvenUnimodular B L n) (u : E) (r : Root B L) :
    B u r = ∑ i, ∑ j, (qbasis h).repr u i * gram h i j * ((rootEquiv h r).1 j : ℚ) := by
  have hu : u = ∑ i, (qbasis h).repr u i • (basis h i : E) := by
    conv_lhs => rw [← (qbasis h).sum_repr u]
    simp only [qbasis_apply]
  have hr : (r : E) = ∑ j, (((rootEquiv h r).1 j : ℤ) : ℚ) • (basis h j : E) := by
    simp only [Int.cast_smul_eq_zsmul]
    exact (sum_coords_smul h ⟨r.1, r.2.1⟩).symm
  conv_lhs => rw [hu, hr]
  rw [pair_sum]

theorem gramInt_det (h : PositiveEvenUnimodular B L n) : (gramInt h).det = 1 := by
  have h1 := gram_det_eq_one h
  rw [gram_eq_map, det_map_int] at h1
  exact_mod_cast h1

/-- The integer coordinate vectors of the roots. -/
noncomputable def rootCoords (h : PositiveEvenUnimodular B L n) [Fintype (Root B L)] :
    Finset (Fin n → ℤ) :=
  Finset.univ.image fun r : Root B L => (rootEquiv h r).1

theorem mem_rootCoords (h : PositiveEvenUnimodular B L n) [Fintype (Root B L)] (x : Fin n → ℤ) :
    x ∈ rootCoords h ↔ halfNorm (gramInt h) x = 1 := by
  rw [halfNorm_eq_one_iff _ (gramInt_posDef h) (gramInt_diag_even h), normZ_gramInt_eq_two_iff]
  constructor
  · intro hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
    exact (rootEquiv h r).2
  · intro hx
    refine Finset.mem_image.2 ⟨(rootEquiv h).symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    rw [Equiv.apply_symm_apply]

theorem rootCoords_injective (h : PositiveEvenUnimodular B L n) :
    Function.Injective fun r : Root B L => (rootEquiv h r).1 :=
  fun _ _ hab => (rootEquiv h).injective (Subtype.ext hab)

theorem card_rootCoords (h : PositiveEvenUnimodular B L n) [Fintype (Root B L)] :
    (rootCoords h).card = Fintype.card (Root B L) := by
  rw [rootCoords, Finset.card_image_of_injective _ (rootCoords_injective h), Finset.card_univ]

/-- **The roots form a 2-design** (Venkov). -/
theorem design_roots (h : PositiveEvenUnimodular B L 24) [Fintype (Root B L)] (u v : E) :
    ∑ r : Root B L, B u r * B v r = (Fintype.card (Root B L) / 12 : ℚ) * B u v := by
  set M := gramInt h
  have hd := design_coord M (gramInt_posDef h) (gramInt_diag_even h) (gramInt_det h) rfl 1
    (rootCoords h) (mem_rootCoords h) (fun i => ((qbasis h).repr u i : ℝ))
    (fun i => ((qbasis h).repr v i : ℝ))
  have hcast : ∀ (a : Fin 24 → ℚ) (x : Fin 24 → ℤ),
      (fun i => (a i : ℝ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ)) =
        ((∑ i, ∑ j, a i * gram h i j * (x j : ℚ) : ℚ) : ℝ) := by
    intro a x
    rw [IntegralLattices.LatticeThetaAnalytic.dotProduct_mulVec_eq, gram_eq_map]
    push_cast
    simp only [Matrix.map_apply]
    push_cast
    rfl
  have hcast2 : (fun i => ((qbasis h).repr u i : ℝ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ
      fun i => ((qbasis h).repr v i : ℝ)) = (B u v : ℝ) := by
    have hu : u = ∑ i, (qbasis h).repr u i • (basis h i : E) := by
      conv_lhs => rw [← (qbasis h).sum_repr u]
      simp only [qbasis_apply]
    have hv : v = ∑ i, (qbasis h).repr v i • (basis h i : E) := by
      conv_lhs => rw [← (qbasis h).sum_repr v]
      simp only [qbasis_apply]
    rw [IntegralLattices.LatticeThetaAnalytic.dotProduct_mulVec_eq]
    conv_rhs => rw [hu, hv, pair_sum, gram_eq_map]
    push_cast
    simp only [Matrix.map_apply]
    push_cast
    rfl
  simp only [hcast, hcast2] at hd
  rw [card_rootCoords] at hd
  rw [rootCoords, Finset.sum_image (fun a _ b _ hab => rootCoords_injective h hab)] at hd
  simp only [← pair_root h] at hd
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [hd]
  ring
