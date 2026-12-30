import SRG88O5O11.CensusPlacement150D
import SRG88O5O11.CensusConfigE8

/-!
# The census configuration for determinant 150

Let `σ` be an automorphism of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)`
and `M` a maximal even overlattice of its census lattice whose discriminant group has an element of
order 5.  The glued lattice `Λ ⊇ M × (A₄ ⊕ A₂ ⊕ ⟨10⟩)` is carried by a rational isometry `Φ` onto a
concrete even unimodular lattice `Λ₀` (`E₈ × E₈` or `D₁₆⁺`); write `s j = Φ (0, e_j)` for the images of
the basis of `A₄ ⊕ A₂ ⊕ ⟨10⟩` (six roots and the vector `s 6` of norm 10).

`Census.config150`: **there are `m`, `a 0, a 1, a 2`, `u 0, …, u 16` in `Λ₀`, orthogonal to the seven
vectors `s j`, with inner products and the frame identity as in `IsConfig`** (the configuration for
determinant 6, `CensusConfigE8`; here only the conditions that the exclusion uses are stated), the
frame identity now for the rational vectors orthogonal to the `s j`.  This is the finite problem of the census of determinant 150.

The statement is generic in the ambient lattice `Λ₀`.  It is used for `D₁₆⁺` in the exclusion of
determinant 150 (`no_five_torsion` in `Det150Close`).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices.EvenExtension (bilin_zsmul_left)
open IntegralLattices IntegralLattices.EvenUnimodular IntegralLattices.LatticeProduct
  IntegralLattices.RootLatticeD IntegralLattices.MaximalEvenEnlargement
  IntegralLattices.DiscriminantGroup IntegralLattices.EvenExtension

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- A census configuration of determinant 150 in an ambient space `V` with form `B` and lattice
`Λ₀`, orthogonal to the seven vectors `s j`. -/
structure IsConfig150 {V : Type*} [AddCommGroup V] [Module ℚ V] (B : BilinForm ℚ V)
    (Λ₀ : Submodule ℤ V) (s : Fin 7 → V) (m : V) (a : Fin 3 → V) (u : Fin 17 → V) : Prop where
  m_mem : m ∈ Λ₀
  a_mem : ∀ i, a i ∈ Λ₀
  u_mem : ∀ t, u t ∈ Λ₀
  m_orth : ∀ j, B m (s j) = 0
  a_orth : ∀ i j, B (a i) (s j) = 0
  u_orth : ∀ t j, B (u t) (s j) = 0
  m_a : ∀ i, B m (a i) = 4
  a_a : ∀ i j, B (a i) (a j) = if i = j then 4 else 0
  a_u : ∀ i t, B (a i) (u t) = 0 ∨ B (a i) (u t) = 5
  u_self : ∀ t, B (u t) (u t) = 40 ∨ B (u t) (u t) = 30
  u_u : ∀ s t, s ≠ t → ∃ k : ℕ, k ≤ 5 ∧ B (u s) (u t) = 5 * (k : ℚ)
  frame : ∀ b : V, (∀ j, B b (s j) = 0) →
    ∑ i, (B (a i) b) ^ 2 + 1 / 5 * ∑ t, (B (u t) b) ^ 2 = 9 * B b b + 5 / 2 * (B m b) ^ 2

section Generic

variable {σ : G ≃g G} {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V}
  (Φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] V) (hΦ : ∀ x y, B (Φ x) (Φ y) = ambForm150 σ x y)

/-- The images of the basis of `A₄ ⊕ A₂ ⊕ ⟨10⟩`. -/
def sVec (j : Fin 7) : V := Φ ((0, Pi.single j 1) : Space σ × (Fin 7 → ℚ))

/-- The embedding of the space of the census lattice. -/
def embΦ : Space σ →ₗ[ℚ] V := Φ.toLinearMap.comp (LinearMap.inl ℚ (Space σ) (Fin 7 → ℚ))

theorem embΦ_apply (x : Space σ) : embΦ Φ x = Φ ((x, 0) : Space σ × (Fin 7 → ℚ)) := rfl

include hΦ in
theorem embΦ_iso (x y : Space σ) : B (embΦ Φ x) (embΦ Φ y) = form σ x y := by
  rw [embΦ_apply, embΦ_apply, hΦ]
  change form σ x y + ComplementA4A2.form 0 0 = form σ x y
  simp

include hΦ in
theorem embΦ_orth (x : Space σ) (j : Fin 7) : B (embΦ Φ x) (sVec Φ j) = 0 := by
  rw [embΦ_apply, sVec, hΦ]
  change form σ x 0 + ComplementA4A2.form 0 (Pi.single j 1) = 0
  simp

include hΦ in
/-- A vector orthogonal to the seven images comes from the space of the census lattice. -/
theorem mem_range_embΦ (b : V) (h : ∀ j, B b (sVec Φ j) = 0) : ∃ x, embΦ Φ x = b := by
  obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p : Space σ × (Fin 7 → ℚ), Φ p = b := ⟨Φ.symm b, by simp⟩
  have hy : ∀ j, ComplementA4A2.form y (Pi.single j 1) = 0 := by
    intro j
    have h1 := h j
    rw [← hxy, sVec, hΦ] at h1
    change form σ x 0 + ComplementA4A2.form y (Pi.single j 1) = 0 at h1
    rw [map_zero, zero_add] at h1
    exact h1
  have hyy : ComplementA4A2.form y y = 0 := by
    have hsum : y = ∑ j, y j • (Pi.single j 1 : Fin 7 → ℚ) := by
      funext k
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have h2 : ComplementA4A2.form y y =
        ComplementA4A2.form y (∑ j, y j • (Pi.single j 1 : Fin 7 → ℚ)) :=
      congrArg (ComplementA4A2.form y) hsum
    rw [h2, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, hy j, smul_zero]
  have hy0 : y = 0 := by
    by_contra hne
    exact (ne_of_gt (ComplementA4A2.form_posDef y hne)) hyy
  exact ⟨x, by rw [embΦ_apply, ← hxy, hy0]⟩

end Generic

/-- **The census configuration of determinant 150**, in any concrete even unimodular lattice `Λ₀`
onto which the glued lattice is carried. -/
theorem config150 (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    {Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ))}
    (hMΛ : ∀ x ∈ M, ((x, 0) : Space σ × (Fin 7 → ℚ)) ∈ Λ)
    {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} {Λ₀ : Submodule ℤ V}
    (Φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] V) (hΦ : ∀ x y, B (Φ x) (Φ y) = ambForm150 σ x y)
    (hmem : ∀ z, z ∈ Λ ↔ Φ z ∈ Λ₀) :
    ∃ (m : V) (a : Fin 3 → V) (u : Fin 17 → V), IsConfig150 B Λ₀ (sVec Φ) m a u := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  obtain ⟨f, hf⟩ := exists_fixed hG σ hord
  obtain ⟨L⟩ := exists_labelling σ hord (phi_eq_three_of_orderOf_eq_five σ hord hG)
  have h4w := four_wvec_mem hG σ hσ5 f hf M hM hmax
  have hmemM : ∀ x ∈ M, embΦ Φ x ∈ Λ₀ := fun x hx => (hmem _).mp (hMΛ x hx)
  have horth : ∀ (x : Space σ) (j : Fin 7), B (embΦ Φ x) (sVec Φ j) = 0 := embΦ_orth Φ hΦ
  refine ⟨embΦ Φ ((4 : ℤ) • wvec hG σ), fun i => embΦ Φ (L.avec i), fun t => embΦ Φ (L.uvec t), ?_⟩
  have hw4 : ∀ x : Space σ, form σ ((4 : ℤ) • wvec hG σ) x = 4 * form σ (wvec hG σ) x := by
    intro x
    rw [bilin_zsmul_left]
    norm_num
  have hiso := embΦ_iso Φ hΦ
  refine
    { m_mem := hmemM _ h4w
      a_mem := fun i => hmemM _ (hM.1 (L.avec_mem i))
      u_mem := fun t => hmemM _ (hM.1 (L.uvec_mem t))
      m_orth := fun j => horth _ j
      a_orth := fun i j => horth _ j
      u_orth := fun t j => horth _ j
      m_a := ?_
      a_a := ?_
      a_u := ?_
      u_self := ?_
      u_u := ?_
      frame := ?_ }
  · intro i
    rw [hiso, hw4, L.form_wvec_avec hG]
    norm_num
  · intro i j
    rw [hiso, L.form_avec_avec_eq hG]
  · intro i t
    rw [hiso]
    exact L.form_avec_uvec_cases hG i t
  · intro t
    rw [hiso]
    exact L.form_uvec_self_cases hG hord t
  · intro s t hst
    rw [hiso]
    exact L.form_uvec_uvec_cases hG s t hst
  · intro b hbo
    obtain ⟨x, rfl⟩ := mem_range_embΦ Φ hΦ b hbo
    simp only [hiso]
    rw [hw4, L.frame hG x]
    ring

end SRG88O5O11.Census
