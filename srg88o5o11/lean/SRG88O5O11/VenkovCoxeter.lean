import SRG88O5O11.VenkovRoots
import IntegralLattices.RootDecomposition
import IntegralLattices.IntegralLatticeCartan

/-!
# Equal Coxeter numbers (Venkov)

For an even unimodular lattice of rank 24 and a component `c` of the root diagram (IntegralLattices) with `k` simple
roots and root set `R_c`: `2 |R_c| = (|R| / 12) k`, i.e. `|R_c| / k = |R| / 24` for every component
(`coxeter_eq`).

Proof: contract `VenkovRoots.design_roots` over the simple roots `s_i` of `c` with the inverse `D` of their Gram
matrix `C`.  On the left, `Σ_{ij} D_ij B(s_i, r) B(s_j, r)` is `B(r, r) = 2` for a root of `c` and 0 for the
other roots (orthogonal components); on the right, `Σ_{ij} D_ij C_ij = k`.
-/

namespace SRG88O5O11.VenkovCoxeter

open LinearMap (BilinForm)
open Matrix IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots
  SRG88O5O11.VenkovRoots

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E)

section Contract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → E)

/-- The Gram matrix of a family. -/
def gramOf : Matrix ι ι ℚ := Matrix.of fun i j => B (s i) (s j)

omit [DecidableEq ι] in
theorem pair_sum_coord (ξ : ι → ℚ) (i : ι) : B (s i) (∑ l, ξ l • s l) = (gramOf B s *ᵥ ξ) i := by
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, gramOf, Matrix.of_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq ι] in
theorem sum_pair_coord (ξ : ι → ℚ) (x : E) : B (∑ l, ξ l • s l) x = ∑ l, ξ l * B (s l) x := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
theorem norm_coord (ξ : ι → ℚ) :
    B (∑ l, ξ l • s l) (∑ l, ξ l • s l) = ξ ⬝ᵥ (gramOf B s *ᵥ ξ) := by
  rw [sum_pair_coord]
  simp only [pair_sum_coord, dotProduct]

theorem gramOf_det_ne_zero (hpos : B.toQuadraticMap.PosDef) (hind : LinearIndependent ℚ s) :
    (gramOf B s).det ≠ 0 := by
  intro h0
  obtain ⟨ξ, hξ, hCξ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hxx : B (∑ l, ξ l • s l) (∑ l, ξ l • s l) = 0 := by
    rw [norm_coord, hCξ, dotProduct_zero]
  have hx0 : ∑ l, ξ l • s l = 0 := by
    by_contra hne
    have := hpos _ hne
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hxx] at this
    exact lt_irrefl _ this
  have h1 := linearIndependent_iff'.1 hind Finset.univ ξ hx0
  exact hξ (funext fun l => h1 l (Finset.mem_univ l))

theorem contract_eq (hdet : (gramOf B s).det ≠ 0) (x : E)
    (hx : x ∈ Submodule.span ℚ (Set.range s)) :
    ∑ i, ∑ j, (gramOf B s)⁻¹ i j * B (s i) x * B (s j) x = B x x := by
  obtain ⟨ξ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
  have hu : IsUnit (gramOf B s).det := isUnit_iff_ne_zero.2 hdet
  simp only [pair_sum_coord]
  rw [norm_coord]
  set a := gramOf B s *ᵥ ξ
  have h1 : ∑ i, ∑ j, (gramOf B s)⁻¹ i j * a i * a j = a ⬝ᵥ ((gramOf B s)⁻¹ *ᵥ a) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, dotProduct_comm]

theorem contract_gram (hsym : B.IsSymm) (hdet : (gramOf B s).det ≠ 0) :
    ∑ i, ∑ j, (gramOf B s)⁻¹ i j * gramOf B s i j = Fintype.card ι := by
  have hu : IsUnit (gramOf B s).det := isUnit_iff_ne_zero.2 hdet
  have hC : ∀ i j, gramOf B s i j = gramOf B s j i := fun i j => by
    simp only [gramOf, Matrix.of_apply]
    exact (LinearMap.BilinForm.isSymm_iff.1 hsym).eq _ _ ▸ rfl
  have h1 : ∀ i, ∑ j, (gramOf B s)⁻¹ i j * gramOf B s i j = 1 := by
    intro i
    simp only [hC i]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hu, Matrix.one_apply_eq]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Contract

section Component

variable {L : Submodule ℤ E}

/-- **Equal Coxeter numbers**: `2 |R_c| = (|R|/12) · rank c` for every component `c`. -/
theorem coxeter_eq (h : PositiveEvenUnimodular B L 24) [Fintype (Root B L)]
    (b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base)
    (c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent) :
    (2 * Nat.card (Root B (componentLattice B L h.2.1 h.2.2.1 h.integral b c)) : ℚ) =
      (Fintype.card (Root B L) / 12 : ℚ) * Nat.card c := by
  classical
  let : Fintype c.supp := Fintype.ofFinite _
  set s := componentVector B L h.2.1 h.2.2.1 h.integral b c with hs
  have hdet := gramOf_det_ne_zero B s h.2.2.1 (componentVector_independent B L _ _ _ b c)
  set D := (gramOf B s)⁻¹
  have heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * (n : ℚ) := h.2.2.2.1
  -- the contracted sum, root by root
  have hf : ∀ r : Root B L, ∑ i, ∑ j, D i j * B (s i) r * B (s j) r =
      if rootComponent B L _ _ _ b heven r = c then 2 else 0 := by
    intro r
    split_ifs with hrc
    · have hmem : (r : E) ∈ Submodule.span ℚ (Set.range s) := by
        have h1 := rootComponent_mem B L _ _ _ b heven r
        rw [hrc] at h1
        exact Submodule.span_le_restrictScalars ℤ ℚ _ h1
      rw [contract_eq B s hdet _ hmem, r.2.2]
    · have h0 : ∀ i, B (s i) r = 0 := fun i =>
        distinct_component_lattices_orthogonal B L _ _ _ b c _ (Ne.symm hrc)
          (Submodule.subset_span ⟨i, rfl⟩) (rootComponent_mem B L _ _ _ b heven r)
      simp [h0]
  have hsum : ∑ r : Root B L, ∑ i, ∑ j, D i j * B (s i) r * B (s j) r =
      (Fintype.card (Root B L) / 12 : ℚ) * Fintype.card c.supp := by
    rw [← contract_gram B s h.2.1 hdet, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd := design_roots h (s i) (s j)
    rw [show gramOf B s i j = B (s i) (s j) from rfl]
    calc ∑ r : Root B L, D i j * B (s i) r * B (s j) r
        = D i j * ∑ r : Root B L, B (s i) r * B (s j) r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = _ := by rw [hd]; ring
  simp only [hf] at hsum
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (Finset.univ.filter fun r : Root B L => rootComponent B L _ _ _ b heven r = c).card =
      Nat.card (Root B (componentLattice B L h.2.1 h.2.2.1 h.integral b c)) := by
    rw [← Nat.card_congr (fiberEquiv B L _ _ _ b heven c), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard] at hsum
  have hc : (Nat.card c : ℚ) = Fintype.card c.supp := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [hc, ← hsum]
  ring

end Component

section Span

variable {L : Submodule ℤ E}

/-- **The roots span** (if there are any). -/
theorem rootSpan_eq_top (h : PositiveEvenUnimodular B L 24)
    (hne : Nonempty (Root B L)) : IntegralLattices.RootSaturation.rootSpan B L = ⊤ := by
  have := h.finite_roots
  let := Fintype.ofFinite (Root B L)
  have : FiniteDimensional ℚ E := Module.Finite.of_basis (IntegralLattices.LatticeGramBasis.qbasis h)
  set W := IntegralLattices.RootSaturation.rootSpan B L
  let f : E →ₗ[ℚ] (W →ₗ[ℚ] ℚ) := B.compl₂ W.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : ∀ r : Root B L, B u r = 0 := fun r => by
      have := LinearMap.congr_fun hu ⟨r, Submodule.subset_span r.2⟩
      simpa [f] using this
    have hd := design_roots h u u
    simp only [h0, mul_zero, Finset.sum_const_zero] at hd
    have hcard : (0 : ℚ) < Fintype.card (Root B L) := by
      exact_mod_cast Fintype.card_pos
    have huu : B u u = 0 := by
      rcases mul_eq_zero.1 hd.symm with h1 | h1
      · exfalso; linarith [div_pos hcard (by norm_num : (0 : ℚ) < 12)]
      · exact h1
    by_contra hu0
    have := h.2.2.1 u hu0
    rw [LinearMap.BilinMap.toQuadraticMap_apply, huu] at this
    exact lt_irrefl _ this
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rw [show Module.finrank ℚ (W →ₗ[ℚ] ℚ) = Module.finrank ℚ W from Subspace.dual_finrank_eq] at h1
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) h1)

/-- With roots, the root diagram has 24 simple roots. -/
theorem base_card_eq (h : PositiveEvenUnimodular B L 24) [Fintype (Root B L)]
    (hne : Nonempty (Root B L)) (b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base) :
    b.support.card = 24 := by
  rw [root_base_card_eq_rank]
  have hW := rootSpan_eq_top B h hne
  have h1 : Module.finrank ℚ (RootSpace B L) = Module.finrank ℚ E := by
    show Module.finrank ℚ (IntegralLattices.RootSaturation.rootSpan B L) = _
    rw [hW, finrank_top]
  rw [h1, ← integer_finrank L h.1, h.2.2.2.2.2]

end Span

end SRG88O5O11.VenkovCoxeter
