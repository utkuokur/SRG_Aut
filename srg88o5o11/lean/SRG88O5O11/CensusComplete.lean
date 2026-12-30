import SRG88O5O11.CensusDet6
import SRG88O5O11.Det150Close

/-!
# The census of orbit matrices, unconditionally

`Census.orbit_matrix_census_complete`: for an automorphism `σ` of order 5 of a strongly regular graph
with parameters `(88, 27, 6, 9)` and any labelling of its orbits, the orbit matrix is one of the 138
of the census (given the CakePB certificates `CertE8`, `CertA2E7`).  The hypothesis of
`orbit_matrix_census` that the discriminant group of the maximal even overlattice has no element of
order 5 is a theorem (`no_five_torsion` in `Det150Close`: determinant 150 does not occur).
-/

namespace SRG88O5O11.Census

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **The census of orbit matrices** (given the CakePB certificates). -/
theorem orbit_matrix_census_complete (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (hE8 : CertE8) (hA : CertA2E7) (L : Labelling σ) : OrbitMatrixInCensus L := by
  obtain ⟨M, hM, -, -, hmax, -⟩ := maximal_even hG σ hord
  exact orbit_matrix_census hG σ hord M hM hmax (no_five_torsion hG σ hord M hM hmax) hE8 hA L

end SRG88O5O11.Census
