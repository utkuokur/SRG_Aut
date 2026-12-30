import SRG88O5O11.CensusConfigL
import SRG88O5O11.OrbitMatrices

/-!
# From the inner products of a configuration to the orbit matrix of the automorphism

`InCensus a u`: the inner products of the configuration are those of one of the 138 orbit matrices
`SRG88K.omP5` (the conclusion of `census_E8_orbit` and `census_A2E7_orbit`).

`OrbitMatrixInCensus L`: the orbit matrix of the automorphism, for the labelling `L` of the
vertices, is one of the 138 matrices after reordering the fixed vertices and the orbits: the
number of neighbours of a vertex of the orbit `τ t` in the orbit `τ t'` is the entry
`(3 + t, 3 + t')` for `t ≤ t'`, and the number of neighbours of the fixed vertex `π i` in the orbit
`τ t` is the entry `(i, 3 + t)`.

`orbitMatrix_of_inCensus`: the first implies the second for the configuration of the labelling
(`config_labelled`), by `Labelling.form_uvec_uvec` and `Labelling.form_avec_uvec`.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- The inner products of the configuration are those of one of the 138 orbit matrices. -/
def InCensus (a : Fin 3 → E 8 × E 8) (u : Fin 17 → E 8 × E 8) : Prop :=
  ∃ c < 138, ∃ (π : Equiv.Perm (Fin 3)) (τ : Fin 17 ≃ Fin 17),
    (∀ t t' : Fin 17, t ≤ t' → e8e8Form (u (τ t)) (u (τ t')) =
      (if t = t' then 40 else 25) -
        5 * ((((omP5.getD c []).getD (3 + t) []).getD (3 + t') 0 : ℕ) : ℚ)) ∧
    ∀ (i : Fin 3) (t : Fin 17), e8e8Form (a (π i)) (u (τ t)) =
      5 - ((((omP5.getD c []).getD i []).getD (3 + t) 0 : ℕ) : ℚ)

/-- The orbit matrix of the automorphism is one of the 138 matrices. -/
def OrbitMatrixInCensus {σ : G ≃g G} (L : Labelling σ) : Prop :=
  ∃ c < 138, ∃ (π : Equiv.Perm (Fin 3)) (τ : Fin 17 ≃ Fin 17),
    (∀ t t' : Fin 17, t ≤ t' → nbrIn G (L.orbS (τ t')) (L.pt (τ t) 0) =
      ((omP5.getD c []).getD (3 + t) []).getD (3 + t') 0) ∧
    ∀ (i : Fin 3) (t : Fin 17), nbrIn G (L.orbS (τ t)) (L.fx (π i)) =
      ((omP5.getD c []).getD i []).getD (3 + t) 0

/-- **From the inner products to the orbit matrix.** -/
theorem orbitMatrix_of_inCensus (hG : IsSRG88 G) {σ : G ≃g G} (L : Labelling σ)
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (hau : ∀ i t, e8e8Form (a i) (u t) = form σ (L.avec i) (L.uvec t))
    (huu : ∀ s t, e8e8Form (u s) (u t) = form σ (L.uvec s) (L.uvec t)) (h : InCensus a u) :
    OrbitMatrixInCensus L := by
  obtain ⟨c, hc, π, τ, hU, hB⟩ := h
  refine ⟨c, hc, π, τ, fun t t' htt => ?_, fun i t => ?_⟩
  · have h1 := hU t t' htt
    rw [huu, L.form_uvec_uvec hG] at h1
    have h2 : (nbrIn G (L.orbS (τ t')) (L.pt (τ t) 0) : ℚ) =
        ((((omP5.getD c []).getD (3 + t) []).getD (3 + t') 0 : ℕ) : ℚ) := by
      by_cases h : t = t'
      · subst h
        simp only [ite_true] at h1
        linarith
      · have hne : τ t ≠ τ t' := fun h' => h (τ.injective h')
        simp only [hne, h, ite_false] at h1
        linarith
    exact_mod_cast h2
  · have h1 := hB i t
    rw [hau, L.form_avec_uvec hG] at h1
    have h2 : (nbrIn G (L.orbS (τ t)) (L.fx (π i)) : ℚ) =
        ((((omP5.getD c []).getD i []).getD (3 + t) 0 : ℕ) : ℚ) := by linarith
    exact_mod_cast h2

end SRG88O5O11.Census
