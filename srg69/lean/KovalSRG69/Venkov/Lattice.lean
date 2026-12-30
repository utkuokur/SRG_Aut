import KovalSRG69.Venkov.Identity
import KovalSRG69.RootHost
import IntegralLattices.LatticeGramBasis

/-!
# Venkov's theorem for Niemeier lattices

**`venkovRoots`**: the roots of a positive definite even unimodular lattice `N` of rank 24 form a
spherical 2-design: `Σ_r ⟨r, x⟩² = (#roots/12) |x|²` for every `x`.  This is the hypothesis
`VenkovRoots` of `RootHost.lean`, now proved.

In a `ℤ`-basis `b` of `N` (library `LatticeGramBasis`) with Gram matrix `Mz` and dual change of basis
`P` (`Mz P = 1`), the roots are the integer vectors of Gram norm 2, `⟨r, x⟩ = Σ_i y_i w_i` with
`y` the coordinates of `r` and `w_i = ⟨b_i, x⟩`, and `|x|² = wᵀPw`; so the statement is
`gram_venkov`.
-/

open LinearMap (BilinForm)
open Complex Matrix IntegralLattices EvenUnimodular LatticeGramBasis IntegralLatticeRoots
  IntegralLattices.LatticeThetaAnalytic

universe u

namespace KovalSRG69.Venkov

variable {E : Type u} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}

theorem positiveEvenUnimodular [FiniteDimensional ℚ E] (hL : EvenLattice24 B N)
    (huni : B.dualSubmodule N ≤ N) : PositiveEvenUnimodular B N 24 := by
  have hfull : Submodule.IsFullLattice ℚ N :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hL.fg, span_eq_top := hL.span }
  exact ⟨hfull, hL.symm, fun x hx => hL.pos x hx, hL.even, le_antisymm huni hL.integral,
    by rw [integer_finrank N hfull, hL.rank]⟩

variable {n : ℕ}

/-- `G P = 1`: the dual basis vectors pair `δ_ij` with the basis. -/
theorem gram_mul_dualChange (h : PositiveEvenUnimodular B N n) :
    LatticeGramBasis.gram h * (dualChange h).map (Int.cast : ℤ → ℚ) = 1 := by
  ext i j
  have hd := pair_basis_dualVec h i j
  rw [dualVec_eq_sum, pair_sum_smul] at hd
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.map_apply, LatticeGramBasis.gram_apply]
  have hite : (if i = j then (1 : ℚ) else 0) = if j = i then 1 else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, Ne.symm hij]
  rw [hite, ← hd]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `Mz P = 1` over `ℤ`. -/
theorem gramInt_mul_dualChange (h : PositiveEvenUnimodular B N n) : gramInt h * dualChange h = 1 := by
  have hG := gram_mul_dualChange h
  rw [gram_eq_map] at hG
  have hmul : (gramInt h * dualChange h).map (Int.cast : ℤ → ℚ) =
      (gramInt h).map (Int.cast : ℤ → ℚ) * (dualChange h).map (Int.cast : ℤ → ℚ) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← hmul] at hG
  ext i j
  have hij := congrFun (congrFun hG i) j
  simp only [Matrix.map_apply, Matrix.one_apply] at hij ⊢
  split_ifs at hij ⊢ <;> exact_mod_cast hij

/-- `P` is symmetric: `Pᵀ = Pᵀ (Mz P) = (Mz P)ᵀ P = P`. -/
theorem dualChange_isSymm (h : PositiveEvenUnimodular B N n) : (dualChange h).IsSymm := by
  have hMs : (gramInt h).IsSymm := isSymm_of_posDef _ (gramInt_posDef h)
  have hMP := gramInt_mul_dualChange h
  unfold Matrix.IsSymm
  calc (dualChange h)ᵀ = (dualChange h)ᵀ * (gramInt h * dualChange h) := by rw [hMP, Matrix.mul_one]
    _ = (gramInt h * dualChange h)ᵀ * dualChange h := by
        rw [← Matrix.mul_assoc, Matrix.transpose_mul, hMs.eq]
    _ = dualChange h := by rw [hMP, Matrix.transpose_one, Matrix.one_mul]

theorem gramInt_det (h : PositiveEvenUnimodular B N n) : (gramInt h).det = 1 := by
  have h1 := gram_det_eq_one h
  rw [gram_eq_map, det_map_int] at h1
  exact_mod_cast h1

open Classical in
/-- The roots of `N` in the coordinates of the basis. -/
noncomputable def rootCoords (h : PositiveEvenUnimodular B N n) (r : E) : Fin n → ℤ :=
  if hr : r ∈ N then coords h ⟨r, hr⟩ else 0

/-- The roots listed by `R` correspond to the integer vectors of Gram norm 2. -/
noncomputable def rootEquivFinset (h : PositiveEvenUnimodular B N n) (R : Finset E)
    (hR : ∀ r, r ∈ R ↔ r ∈ N ∧ B r r = 2) :
    {r // r ∈ R} ≃ {x : Fin n → ℤ // normZ (gramInt h) x = 2} :=
  ((Equiv.subtypeEquivRight fun r => (hR r).trans Iff.rfl).trans (rootEquiv h)).trans
    (Equiv.subtypeEquivRight fun x => by
      rw [gram_eq_map]
      constructor
      · intro hx
        have : ((normZ (gramInt h) x : ℤ) : ℚ) = 2 := by
          rw [normZ_cast]
          simpa [Matrix.map_apply] using hx
        exact_mod_cast this
      · intro hx
        have : ((normZ (gramInt h) x : ℤ) : ℚ) = 2 := by rw [hx]; norm_num
        rw [normZ_cast] at this
        simpa [Matrix.map_apply] using this)

theorem rootEquivFinset_apply (h : PositiveEvenUnimodular B N n) (R : Finset E)
    (hR : ∀ r, r ∈ R ↔ r ∈ N ∧ B r r = 2) (r : {r // r ∈ R}) :
    (rootEquivFinset h R hR r : Fin n → ℤ) = rootCoords h r := by
  have hr : (r : E) ∈ N := ((hR r).1 r.2).1
  simp only [rootCoords, hr, dite_true]
  rfl

/-- `⟨r, x⟩ = Σ_i y_i ⟨b_i, x⟩` for `r ∈ N` with coordinates `y`. -/
theorem pair_root (h : PositiveEvenUnimodular B N n) {r : E} (hr : r ∈ N) (x : E) :
    B r x = ∑ i, (rootCoords h r i : ℚ) * B (basis h i) x := by
  have hs := sum_coords_smul h ⟨r, hr⟩
  have hs' : ∑ i, ((coords h ⟨r, hr⟩ i : ℤ) : ℚ) • (basis h i : E) = r := by
    simpa only [Int.cast_smul_eq_zsmul] using hs
  conv_lhs => rw [← hs']
  rw [sum_smul_pair]
  simp only [rootCoords, hr, dite_true]

/-- `|x|² = wᵀPw` with `w_i = ⟨b_i, x⟩`. -/
theorem norm_eq_dual (h : PositiveEvenUnimodular B N n) (x : E) :
    B x x = ∑ i, ∑ j, B (basis h i) x * (dualChange h i j : ℚ) * B (basis h j) x := by
  set c := (qbasis h).repr x
  have hx : x = ∑ j, c j • (basis h j : E) := by
    conv_lhs => rw [← (qbasis h).sum_repr x]
    simp only [qbasis_apply]
    rfl
  set w : Fin n → ℚ := fun i => B (basis h i) x
  have hw : w = LatticeGramBasis.gram h *ᵥ c := by
    funext i
    simp only [w, Matrix.mulVec, dotProduct, LatticeGramBasis.gram_apply]
    conv_lhs => rw [hx]
    rw [pair_sum_smul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set Pq := (dualChange h).map (Int.cast : ℤ → ℚ)
  have hPG : Pq * LatticeGramBasis.gram h = 1 := mul_eq_one_comm.mp (gram_mul_dualChange h)
  have hxx : B x x = c ⬝ᵥ w := by
    calc B x x = B (∑ j, c j • (basis h j : E)) x := by rw [← hx]
      _ = ∑ j, c j * B (basis h j) x := sum_smul_pair h c x
      _ = c ⬝ᵥ w := rfl
  have hrhs : ∑ i, ∑ j, w i * Pq i j * w j = w ⬝ᵥ (Pq *ᵥ w) := (dotProduct_mulVec_eq Pq w w).symm
  have e1 : Pq *ᵥ w = c := by rw [hw, mulVec_mulVec, hPG, one_mulVec]
  rw [hxx]
  show c ⬝ᵥ w = ∑ i, ∑ j, w i * Pq i j * w j
  rw [hrhs, e1, dotProduct_comm]

/-- **Venkov's theorem** (the hypothesis `VenkovRoots` of `RootHost.lean`): the roots of a Niemeier
lattice form a spherical 2-design. -/
theorem venkovRoots : VenkovRoots.{u} := by
  intro E _ _ _ B N hL huni R hR x
  classical
  have h := positiveEvenUnimodular hL huni
  have hM := gramInt_posDef h
  have heven := gramInt_diag_even h
  have hdet := gramInt_det h
  have hMP := gramInt_mul_dualChange h
  have hPs := dualChange_isSymm h
  set w : Fin 24 → ℝ := fun i => ((B (basis h i) x : ℚ) : ℝ)
  have hV := gram_venkov hM heven hdet hMP hPs rfl (rootEquivFinset h R hR)
    (rootEquivFinset_apply h R hR) w
  have h1 : rootSum R (rootCoords h) w = ((∑ r ∈ R, B r x ^ 2 : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [pair_root h ((hR r).1 hr).1]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : dualNorm (dualChange h) w = ((B x x : ℚ) : ℝ) := by
    rw [norm_eq_dual h x]
    push_cast
    rfl
  rw [h1, h2] at hV
  have hq : ((∑ r ∈ R, B r x ^ 2 : ℚ) : ℝ) = (((R.card : ℚ) / 12 * B x x : ℚ) : ℝ) := by
    rw [hV]
    push_cast
    ring
  exact Rat.cast_injective hq

end KovalSRG69.Venkov
