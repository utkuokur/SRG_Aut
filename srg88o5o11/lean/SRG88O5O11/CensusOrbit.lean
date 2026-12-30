import SRG88O5O11.CensusForm

/-!
# Orbit sums in the census lattice

For an automorphism `σ` of the graph and `σ`-invariant sets of vertices (unions of orbits), the number
of neighbours in an invariant set does not change under `σ` (`nbrIn_apply`).  For two sets `S`, `S'`
such that every vertex of `S` has `q` neighbours in `S'`, the form `T = 3 − A + J` of `CensusForm`
sums over `S × S'` to

  `3 |S ∩ S'| − |S| q + |S| |S'|`      (`sum_censusForm_of_const`),

which for two orbits is the entry `n_i (3 δ_ij − Q_ij) + n_i n_j` of the Gram matrix of the orbit sums
.
-/

namespace SRG88O5O11

open Finset

section CensusOrbit

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- The number of neighbours in an invariant set does not change under the automorphism. -/
theorem nbrIn_apply (σ : G ≃g G) {S : Finset V} (hS : ∀ x, σ x ∈ S ↔ x ∈ S) (x : V) :
    nbrIn G S (σ x) = nbrIn G S x := by
  unfold nbrIn
  symm
  refine Finset.sum_equiv σ.toEquiv (fun c => (hS c).symm) (fun c _ => ?_)
  have h : G.Adj (σ x) (σ c) ↔ G.Adj x c := σ.map_rel_iff
  simp [h]

omit [Fintype V] in
/-- The Gram entry of two sets when the neighbour count is constant on the first one. -/
theorem sum_censusForm_of_const (S S' : Finset V) (q : ℕ) (h : ∀ x ∈ S, nbrIn G S' x = q) :
    ∑ x ∈ S, ∑ y ∈ S', censusForm G x y =
      3 * ((S ∩ S').card : ℤ) - (S.card : ℤ) * (q : ℤ) + (S.card : ℤ) * (S'.card : ℤ) := by
  rw [sum_censusForm]
  have h' : ∑ x ∈ S, (nbrIn G S' x : ℤ) = (S.card : ℤ) * (q : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx => by rw [h x hx]]
    simp
  rw [h']

end CensusOrbit

end SRG88O5O11
