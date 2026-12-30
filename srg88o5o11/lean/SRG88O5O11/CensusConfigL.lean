import SRG88O5O11.CensusConfigE8

/-!
# The census configuration of a labelling

`config_labelled`: for an automorphism `σ` of order 5 of a strongly regular graph with parameters
`(88, 27, 6, 9)`, a maximal even overlattice `M` of its census lattice without elements of order 5 in
the discriminant group, and a labelling of the vertices (three fixed vertices, 17 orbits), there is a
census configuration (`IsConfig`, `CensusConfigE8`) whose inner products are those of the vectors
`avec i` and `uvec t` of the labelling.  With `Labelling.form_uvec_uvec` and
`Labelling.form_avec_uvec` this links the configuration to the orbit matrix of the automorphism
(`CensusOrbitMatrix.lean`).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (int_of_mem_one mem_one_of_int bilin_zsmul_left bilin_zsmul_right)
open IntegralLattices IntegralLattices.EvenUnimodular IntegralLattices.LatticeProduct
  IntegralLattices.RootLatticeD IntegralLattices.E8Lattice IntegralLattices.E8Automorphisms
  IntegralLattices.E8Subsystems IntegralLattices.AmbientShortVectors
  IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup
  IntegralLattices.EvenExtension
open E6InE8

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **The census configuration of a labelling**: a census configuration whose inner products are
those of the vectors of the fixed vertices and of the orbit sums. -/
theorem config_labelled (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) (L : Labelling σ) :
    ∃ (second : Bool) (m : E 8 × E 8) (a : Fin 3 → E 8 × E 8) (u : Fin 17 → E 8 × E 8),
      IsConfig second m a u ∧
      (∀ i t, e8e8Form (a i) (u t) = form σ (L.avec i) (L.uvec t)) ∧
      ∀ s t, e8e8Form (u s) (u t) = form σ (L.uvec s) (L.uvec t) := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  obtain ⟨f, hf⟩ := exists_fixed hG σ hord
  obtain ⟨Λ, F, second, hMΛ, hρ⟩ := exists_std_frame hG σ hord M hM hmax h5
  have h4w := four_wvec_mem hG σ hσ5 f hf M hM hmax
  have h2w := two_wvec_mem_dual hG σ hσ5 f hf M hM hmax
  have hmemM : ∀ x ∈ M, emb F x ∈ e8e8 := fun x hx => (F.mem _).mp (hMΛ x hx)
  have horth : ∀ (x : Space σ) (j : Fin 7), e8e8Form (emb F x) (stdRoot second j) = 0 := by
    intro x j
    rw [← hρ j]
    exact map_orth F x j
  -- vectors of `E₈ × E₈` orthogonal to the standard roots come from `M`
  have hback : ∀ b ∈ e8e8, (∀ j, e8e8Form b (stdRoot second j) = 0) → ∃ x ∈ M, emb F x = b := by
    intro b hb hbo
    obtain ⟨x, hx⟩ := mem_range_emb F b (fun j => by rw [hρ j]; exact hbo j)
    refine ⟨x, ?_, hx⟩
    -- `M + ℤ x`-type argument: the preimage of `E₈ × E₈` is an even overlattice of `M`
    let N : Submodule ℤ (Space σ) := (e8e8).comap ((emb F).restrictScalars ℤ)
    have hMN : M ≤ N := fun y hy => hmemM y hy
    have hNint : N ≤ (form σ).dualSubmodule N := by
      intro y hy z hz
      have h1 : form σ y z = e8e8Form (emb F y) (emb F z) := (emb_iso F y z).symm
      rw [h1, e8e8Form_apply]
      have hy' : (emb F y).1 ∈ e8Lattice ∧ (emb F y).2 ∈ e8Lattice := (mem_e8e8 _).mp hy
      have hz' : (emb F z).1 ∈ e8Lattice ∧ (emb F z).2 ∈ e8Lattice := (mem_e8e8 _).mp hz
      obtain ⟨n1, hn1⟩ := int_of_mem_one (e8Lattice_integral hy'.1 _ hz'.1)
      obtain ⟨n2, hn2⟩ := int_of_mem_one (e8Lattice_integral hy'.2 _ hz'.2)
      exact mem_one_of_int (n1 + n2) (by rw [hn1, hn2]; push_cast; ring)
    have hNeven : EvenOn (form σ) N := by
      intro y hy
      have h1 : form σ y y = e8e8Form (emb F y) (emb F y) := (emb_iso F y y).symm
      rw [h1]
      exact evenOn_prod (dotForm 8) (dotForm 8) e8Lattice e8Lattice e8Lattice_even e8Lattice_even
        _ hy
    have hadm : Admissible (form σ) (lattice σ) N := ⟨hM.1.trans hMN, hNint, hNeven⟩
    have hxN : x ∈ N := by
      change emb F x ∈ e8e8
      rw [hx]
      exact hb
    exact hmax N hadm hMN hxN
  refine ⟨second, emb F ((4 : ℤ) • wvec hG σ), fun i => emb F (L.avec i), fun t => emb F (L.uvec t),
    ?_, fun i t => emb_iso F _ _, fun s t => emb_iso F _ _⟩
  have hw4 : ∀ x : Space σ, form σ ((4 : ℤ) • wvec hG σ) x = 4 * form σ (wvec hG σ) x := by
    intro x
    rw [bilin_zsmul_left]
    norm_num
  refine
    { m_mem := hmemM _ h4w
      a_mem := fun i => hmemM _ (hM.1 (L.avec_mem i))
      u_mem := fun t => hmemM _ (hM.1 (L.uvec_mem t))
      m_orth := fun j => horth _ j
      a_orth := fun i j => horth _ j
      u_orth := fun t j => horth _ j
      m_m := ?_
      m_a := ?_
      m_u := ?_
      m_even := ?_
      a_a := ?_
      a_u := ?_
      u_self := ?_
      u_u := ?_
      u_norms := by
        simp only [emb_iso]
        exact L.sum_form_uvec_self hG hord
      sum := ?_
      frame := ?_ }
  · rw [emb_iso, hw4, bilin_zsmul_right, form_wvec_wvec]
    norm_num
  · intro i
    rw [emb_iso, hw4, L.form_wvec_avec hG]
    norm_num
  · intro t
    rw [emb_iso, hw4, L.form_wvec_uvec hG]
    norm_num
  · intro b hb hbo
    obtain ⟨x, hxM, rfl⟩ := hback b hb hbo
    obtain ⟨n, hn⟩ := int_of_mem_one (h2w x hxM)
    refine ⟨n, ?_⟩
    rw [emb_iso, hw4]
    rw [bilin_zsmul_left] at hn
    push_cast at hn
    linarith
  · intro i j
    rw [emb_iso, L.form_avec_avec_eq hG]
  · intro i t
    rw [emb_iso]
    exact L.form_avec_uvec_cases hG i t
  · intro t
    rw [emb_iso]
    exact L.form_uvec_self_cases hG hord t
  · intro s t hst
    rw [emb_iso]
    exact L.form_uvec_uvec_cases hG s t hst
  · rw [← map_sum, ← map_sum, ← map_add, L.sum_avec_add_sum_uvec hG]
    have h1 : (64 : ℤ) • wvec hG σ = (16 : ℚ) • ((4 : ℤ) • wvec hG σ) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ (4 : ℤ), smul_smul]
      norm_num
    rw [h1, map_smul]
  · intro b hbo
    obtain ⟨x, rfl⟩ := mem_range_emb F b (fun j => by rw [hρ j]; exact hbo j)
    simp only [emb_iso]
    rw [hw4, L.frame hG x]
    ring

end SRG88O5O11.Census
