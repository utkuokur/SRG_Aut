import SRG88K.Data.SolsE8
import SRG88O5O11.CensusSol
import SRG88O5O11.CensusPieceI
import SRG88O5O11.CensusTied

/-!
# The census in `⟨6⟩ ⊕ E₈`

`census_E8`: **if the twelve full instances are unsatisfiable (`CertE8`, verified by CakePB on the
files printed by `EmitCensusE8.lean`), then for every configuration in `⟨6⟩ ⊕ E₈` the inner products of
the orbit vectors with each other and with the fixed-vertex vectors are those of one of the
3,744 listed solutions** (`solsE8`, twelve pieces with 312 solutions each), after reordering the
fixed vertices and the orbits.

The chain: `normal_m` and `normal_a_III` (normal forms of `m` and of the fixed-vertex vectors),
`piece_sat` (the orbit vectors are candidates on one of the twelve lines and satisfy the instance
of that piece), `config_sol` (an unsatisfiable full instance leaves only the listed solutions).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- The piece number `k` for the triple (iii): the candidates on the line number `k`. -/
def pieceIII (k : ℕ) : List (ℕ × List ℤ) :=
  pieceOf csIII hypIII.1 hypIII.2.1 hypIII.2.2.1 hypIII.2.2.2 (lines.getD k (false, (0, 0)))

/-- The instance of the piece number `k`. -/
def instIII (k : ℕ) : List PBC :=
  instOf csIII tripleIII hypIII.1 hypIII.2.1 hypIII.2.2.1 hypIII.2.2.2
    (lines.getD k (false, (0, 0)))

/-- **The statement verified by CakePB**: for each of the twelve pieces, the instance with the
listed solutions excluded (the file `III_k.full.opb` printed by `EmitCensusE8.lean`) is
unsatisfiable. -/
def CertE8 : Prop := ∀ k < 12, GraphCert.PB.PBUnsat (toPB (fullInst (instIII k) (solsE8.getD k [])))

/-- The listed solutions are increasing lists of 17 positions. -/
theorem solsE8_ok : ∀ k < 12, (solsE8.getD k []).all solOK = true := by decide +kernel

/-- The orbit vector number `t` of the listed solution `s` of the piece `k`. -/
noncomputable def solU (k : ℕ) (s : List ℕ) (t : Fin 17) : E 8 × E 8 :=
  vec16 (fn16 ((pieceIII k).getD (s.getD t 0) (0, [])).2)

/-- **The census in `⟨6⟩ ⊕ E₈`.** -/
theorem census_E8 (hcert : CertE8) {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig false m a u) :
    ∃ k < 12, ∃ s ∈ solsE8.getD k [], ∃ (π : Equiv.Perm (Fin 3)) (τ : Fin 17 ≃ Fin 17),
      (∀ i t, e8e8Form (a (π i)) (u (τ t)) =
        e8e8Form ((0 : E 8), vec2 (tripleIII i)) (solU k s t)) ∧
      ∀ t t', e8e8Form (u (τ t)) (u (τ t')) = e8e8Form (solU k s t) (solU k s t') := by
  obtain ⟨a1, u1, h1, -, hau1, huu1⟩ := normal_m h
  obtain ⟨π, a2, u2, h2, -, hau2, huu2, ha2⟩ := normal_a_III h1
  obtain ⟨ln, hln, idx, -, hsat, hu⟩ := piece_sat csIII tripleIII tripleIII_length csIII_spec _ _ _ _
    hypIII_ok tripleIII_tests h2 ha2
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hln
  have hk12 : k < 12 := hk
  have hget : lines.getD k (false, (0, 0)) = lines[k] := List.getD_eq_getElem _ _ hk
  obtain ⟨s, hs, τ, hτ⟩ := config_sol (pieceIII k).length (instIII k) (solsE8.getD k [])
    (solsE8_ok k hk12) (hcert k hk12) idx (by
      rw [pieceIII, instIII, hget]
      exact hsat)
  have hsol : ∀ t, u2 (τ t) = solU k s t := by
    intro t
    rw [hu (τ t), hτ t, solU, pieceIII, hget]
    rfl
  refine ⟨k, hk12, s, hs, π, τ, fun i t => ?_, fun t t' => ?_⟩
  · rw [← hau1, ← hau2, ha2 i, hsol t]
  · rw [← huu1, ← huu2, hsol t, hsol t']

end SRG88O5O11.Census
