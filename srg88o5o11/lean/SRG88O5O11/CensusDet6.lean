import SRG88O5O11.CensusOrbitMatrix
import SRG88O5O11.CensusE8Orbit
import SRG88O5O11.CensusA2E7

/-!
# The census of orbit matrices, case of a discriminant group without elements of order 5

`orbit_matrix_census`: **let `σ` be an automorphism of order 5 of a strongly regular graph with
parameters `(88, 27, 6, 9)`, and `M` a maximal even overlattice of its census lattice whose
discriminant group has no element of order 5.  If the 12 + 180 full instances are unsatisfiable
(`CertE8`, `CertA2E7`: verified by CakePB on the files printed by `EmitCensusE8.lean` and
`EmitCensusA2E7.lean`), then the orbit matrix of `σ` is one of the 138 matrices `SRG88K.omP5`.**

The chain: `config_labelled` (the configuration in `⟨6⟩ ⊕ E₈` or `A₂ ⊕ E₇`), `census_E8_orbit`,
`census_A2E7_orbit`, `orbitMatrix_of_inCensus`.
-/

namespace SRG88O5O11.Census

open IntegralLattices IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup
  IntegralLattices.EvenExtension

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **The census of orbit matrices** (discriminant group without elements of order 5). -/
theorem orbit_matrix_census (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M)
    (h5 : ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) (hE8 : CertE8) (hA : CertA2E7)
    (L : Labelling σ) : OrbitMatrixInCensus L := by
  obtain ⟨second, m, a, u, h, hau, huu⟩ := config_labelled hG σ hord M hM hmax h5 L
  cases second
  · exact orbitMatrix_of_inCensus hG L hau huu (census_E8_orbit hE8 h)
  · exact orbitMatrix_of_inCensus hG L hau huu (census_A2E7_orbit hA h)

end SRG88O5O11.Census
