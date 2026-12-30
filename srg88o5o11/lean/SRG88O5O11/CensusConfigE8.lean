import SRG88O5O11.CensusPlacement
import SRG88O5O11.CensusConfig
import SRG88O5O11.FiveRow

/-!
# The census configuration in `E₈ × E₈`

`IsConfig second m a u` is the census configuration: vectors

  `m`, `a 0, a 1, a 2`, `u 0, …, u 16`

of the concrete `E₈ × E₈`, all orthogonal to the seven standard roots
`stdRoot second` (`(stdE6 k, 0)` and `(e₅ − e₆, 0)` for `second = false`, the lattice `⟨6⟩ ⊕ E₈`;
`(stdE6 k, 0)` and `(0, e₀ + e₁)` for `second = true`, the lattice `A₂ ⊕ E₇`), with

* `⟨m, m⟩ = 22`, `⟨m, a i⟩ = 4`, `⟨m, u t⟩ = 20`, and `⟨m, b⟩` even for every lattice vector `b`
  orthogonal to the standard roots;
* `⟨a i, a j⟩ = 4 [i = j]`, `⟨a i, u t⟩ ∈ {0, 5}`, `⟨u t, u t⟩ ∈ {40, 30}`,
  `⟨u s, u t⟩ ∈ {0, 5, …, 25}` for `s ≠ t`, `Σ ⟨u t, u t⟩ = 620` (six of norm 30, eleven of norm 40);
* `Σ a + Σ u = 16 m`;
* the frame identity `Σ ⟨a i, b⟩² + (1/5) Σ ⟨u t, b⟩² = 9 ⟨b, b⟩ + (5/2) ⟨m, b⟩²` for every rational
  vector `b` orthogonal to the standard roots.

For an automorphism `σ` of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)` and
a maximal even overlattice `M` of its census lattice without elements of order 5 in the discriminant
group, such vectors exist: the images of `4w`, of the vectors of the fixed vertices and of the orbit
sums.  That statement is `config_labelled` (`CensusConfigL`); the orbit matrix is read off from the
inner products (`Labelling.form_uvec_uvec`, `Labelling.form_avec_uvec`).  This is the finite problem
of the census, now with explicit coordinates.

This file has the two steps towards it: the glued lattice is carried onto `E₈ × E₈` with the basis
of `E₆ ⊕ A₁` going to the standard roots (`exists_std_frame`), and a vector orthogonal to the standard
roots is the image of a vector of the space of the census lattice (`mem_range_emb`).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.EvenUnimodular IntegralLattices.LatticeProduct
  IntegralLattices.RootLatticeD IntegralLattices.E8Lattice IntegralLattices.E8Automorphisms
  IntegralLattices.E8Subsystems IntegralLattices.AmbientShortVectors
  IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup
  IntegralLattices.EvenExtension
open E6InE8

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- The seven standard roots spanning the copy of `E₆ ⊕ A₁`. -/
def stdRoot (second : Bool) (j : Fin 7) : E 8 × E 8 :=
  Fin.lastCases (if second then ((0 : E 8), e 0 + e 1) else (e 5 - e 6, (0 : E 8)))
    (fun k => (stdE6 k, (0 : E 8))) j

/-- A census configuration in `E₈ × E₈`. -/
structure IsConfig (second : Bool) (m : E 8 × E 8) (a : Fin 3 → E 8 × E 8)
    (u : Fin 17 → E 8 × E 8) : Prop where
  m_mem : m ∈ e8e8
  a_mem : ∀ i, a i ∈ e8e8
  u_mem : ∀ t, u t ∈ e8e8
  m_orth : ∀ j, e8e8Form m (stdRoot second j) = 0
  a_orth : ∀ i j, e8e8Form (a i) (stdRoot second j) = 0
  u_orth : ∀ t j, e8e8Form (u t) (stdRoot second j) = 0
  m_m : e8e8Form m m = 22
  m_a : ∀ i, e8e8Form m (a i) = 4
  m_u : ∀ t, e8e8Form m (u t) = 20
  m_even : ∀ b ∈ e8e8, (∀ j, e8e8Form b (stdRoot second j) = 0) → ∃ n : ℤ, e8e8Form m b = 2 * n
  a_a : ∀ i j, e8e8Form (a i) (a j) = if i = j then 4 else 0
  a_u : ∀ i t, e8e8Form (a i) (u t) = 0 ∨ e8e8Form (a i) (u t) = 5
  u_self : ∀ t, e8e8Form (u t) (u t) = 40 ∨ e8e8Form (u t) (u t) = 30
  u_u : ∀ s t, s ≠ t → ∃ k : ℕ, k ≤ 5 ∧ e8e8Form (u s) (u t) = 5 * (k : ℚ)
  u_norms : ∑ t, e8e8Form (u t) (u t) = 620
  sum : ∑ i, a i + ∑ t, u t = (16 : ℚ) • m
  frame : ∀ b : E 8 × E 8, (∀ j, e8e8Form b (stdRoot second j) = 0) →
    ∑ i, (e8e8Form (a i) b) ^ 2 + 1 / 5 * ∑ t, (e8e8Form (u t) b) ^ 2 =
      9 * e8e8Form b b + 5 / 2 * (e8e8Form m b) ^ 2

section Frame

variable {σ : G ≃g G} {Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ))} (F : Frame (ambForm σ) Λ)

/-- A vector orthogonal to the images of the basis of `E₆ ⊕ A₁` is the image of a vector of the
space of the census lattice. -/
theorem mem_range_emb (b : E 8 × E 8) (h : ∀ j, e8e8Form b (rho F j) = 0) : ∃ x, emb F x = b := by
  obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p : Space σ × (Fin 7 → ℚ), F.map p = b := ⟨F.map.symm b, by simp⟩
  have hy : ∀ j, ComplementE6A1.form y (Pi.single j 1) = 0 := by
    intro j
    have h1 := h j
    rw [← hxy, rho, F.iso] at h1
    change form σ x 0 + ComplementE6A1.form y (Pi.single j 1) = 0 at h1
    rw [map_zero, zero_add] at h1
    exact h1
  have hyy : ComplementE6A1.form y y = 0 := by
    have hsum : y = ∑ j, y j • (Pi.single j 1 : Fin 7 → ℚ) := by
      funext k
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have h2 : ComplementE6A1.form y y =
        ComplementE6A1.form y (∑ j, y j • (Pi.single j 1 : Fin 7 → ℚ)) :=
      congrArg (ComplementE6A1.form y) hsum
    rw [h2, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, hy j, smul_zero]
  have hy0 : y = 0 := by
    by_contra hne
    exact (ne_of_gt (ComplementE6A1.form_posDef y hne)) hyy
  exact ⟨x, by rw [emb_apply, ← hxy, hy0]⟩

end Frame

/-- A frame in standard position: the glued lattice is carried onto `E₈ × E₈` with the basis of
`E₆ ⊕ A₁` going to the standard roots. -/
theorem exists_std_frame (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) :
    ∃ (Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ))) (F : Frame (ambForm σ) Λ) (second : Bool),
      (∀ x ∈ M, ((x, 0) : Space σ × (Fin 7 → ℚ)) ∈ Λ) ∧ ∀ j, rho F j = stdRoot second j := by
  obtain ⟨Λ, hΛ, hMΛ, hK, hcase⟩ := identification hG σ hord M hM hmax h5
  rcases hcase with ⟨R₁, R₂, -, -, -, hmodel⟩ | ⟨R, -, -, φ, hφ, -, hmap⟩
  · obtain ⟨F₀⟩ := exists_frame hΛ hmodel
    obtain ⟨F₁, hF₁⟩ := exists_frame_stdE6 hK F₀
    obtain ⟨F, hF, h6⟩ := exists_frame_std hK F₁ hF₁
    rcases h6 with h6 | h6
    · refine ⟨Λ, F, false, hMΛ, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [stdRoot, Fin.lastCases_last]
        exact h6
      · rw [stdRoot, Fin.lastCases_castSucc]
        exact hF k
    · refine ⟨Λ, F, true, hMΛ, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [stdRoot, Fin.lastCases_last]
        exact h6
      · rw [stdRoot, Fin.lastCases_castSucc]
        exact hF k
  · exact (not_d16 hK φ hφ hmap).elim

end SRG88O5O11.Census
