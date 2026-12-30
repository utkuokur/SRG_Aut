import SRG88O5O11.CensusA2E7.Census

/-!
# The census in `A₂ ⊕ E₇`

`census_A2E7_orbit`: **if the 180 full instances are unsatisfiable (`CertA2E7`, verified by CakePB
on the files printed by `EmitCensusA2E7.lean`), every configuration in `A₂ ⊕ E₇` has the inner products
of one of the 138 orbit matrices `SRG88K.omP5`**, after reordering the fixed vertices and the
orbits.

The chain: `normal_m_true` (two vectors `m`), `normal_a_true1`, `normal_a_true2` (5 + 10
representatives of the fixed-vertex vectors), `RepK_I.sat` (candidates, twelve pieces, instance),
`census_rep` (the certificates leave only the listed solutions), `ClassRepK_I.piece_k` (the orbit
matrix of each listed solution).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

/-- **The census in `A₂ ⊕ E₇`: every configuration has one of the 138 orbit matrices.** -/
theorem census_A2E7_orbit (hcert : CertA2E7) {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig true m a u) :
    ∃ c < 138, ∃ (π : Equiv.Perm (Fin 3)) (τ : Fin 17 ≃ Fin 17),
      (∀ t t' : Fin 17, t ≤ t' → e8e8Form (u (τ t)) (u (τ t')) =
        (if t = t' then 40 else 25) -
          5 * ((((omP5.getD c []).getD (3 + t) []).getD (3 + t') 0 : ℕ) : ℚ)) ∧
      ∀ (i : Fin 3) (t : Fin 17), e8e8Form (a (π i)) (u (τ t)) =
        5 - ((((omP5.getD c []).getD i []).getD (3 + t) 0 : ℕ) : ℚ) := by
  obtain ⟨mL, a1, u1, hmL, h1, -, hau1, huu1⟩ := normal_m_true h
  -- the representative
  have hrep : ∃ j < 15, ∃ (π0 : Equiv.Perm (Fin 3)) (a2 : Fin 3 → E 8 × E 8)
      (u2 : Fin 17 → E 8 × E 8),
      IsConfig true (vec16 (fn16 (repsA.getD j RepData.nil).mL)) a2 u2 ∧
      (∀ i t, e8e8Form (a2 i) (u2 t) = e8e8Form (a1 (π0 i)) (u1 t)) ∧
      (∀ s t, e8e8Form (u2 s) (u2 t) = e8e8Form (u1 s) (u1 t)) ∧
      ∀ i, a2 i = vec16 (fn16 ((repsA.getD j RepData.nil).r i)) := by
    rcases hmL with rfl | rfl
    · obtain ⟨π0, a2, u2, r, hr, -, h2, -, hau2, huu2, har⟩ := normal_a_true1 h1
      obtain ⟨j, hj, hjm, hja⟩ := reps1_index _ hr
      refine ⟨j, hj, π0, a2, u2, by rw [hjm]; exact h2, hau2, huu2, fun i => ?_⟩
      rw [har i, RepData.r, hja]
      fin_cases i <;> rfl
    · obtain ⟨π0, a2, u2, r, hr, -, h2, -, hau2, huu2, har⟩ := normal_a_true2 h1
      obtain ⟨j, hj, hjm, hja⟩ := reps2_index _ hr
      refine ⟨j, hj, π0, a2, u2, by rw [hjm]; exact h2, hau2, huu2, fun i => ?_⟩
      rw [har i, RepData.r, hja]
      fin_cases i <;> rfl
  obtain ⟨j, hj, π0, a2, u2, h2, hau2, huu2, har⟩ := hrep
  obtain ⟨k, hk, s, hs, τ0, hu⟩ := RepData.census_rep _ (repsA_sat j hj) (solsA.getD j [])
    (solsA_ok j hj) (hcert j hj) h2 har
  obtain ⟨c, ρ, π1, hc, hU, hB⟩ := classA_all j hj k hk s hs
  refine ⟨c, by rw [← omP5_length]; exact hc, π1.trans π0, ρ.trans τ0, fun t t' htt => ?_,
    fun i t => ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← huu1, ← huu2, hu, hu]
    exact hU t t' htt
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← hau1, ← hau2, har, hu]
    exact hB i t

end SRG88O5O11.Census
