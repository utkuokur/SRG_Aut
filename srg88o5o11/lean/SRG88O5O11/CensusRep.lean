import SRG88O5O11.CensusSol
import SRG88O5O11.CensusPieceGen

/-!
# The census for one representative of `A₂ ⊕ E₇`

`RepData`: the vector `m`, the three fixed-vertex vectors, the candidates `(norm, vector)`, the
hyperbolic pairs and the test vectors of a representative (lists of doubled coordinates).
`R.piece k` is the list of the candidates on the line number `k`, `R.inst k` the instance of this
piece, and `R.Sat` the statement that every configuration with these `m` and fixed-vertex vectors
satisfies the instance of one of the twelve pieces (proved per representative from its candidate
lists: `sat_of_lines` with `piece_sat2`).

`census_rep`: if `R.Sat` holds and the twelve full instances are unsatisfiable, the orbit vectors
of every such configuration are those of a listed solution, in some order.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

/-- The data of a representative. -/
structure RepData where
  /-- the vector `m` -/
  mL : List ℤ
  /-- the three fixed-vertex vectors -/
  aL : List (List ℤ)
  /-- the candidates `(norm, vector)` -/
  cands : List (ℕ × List ℤ)
  /-- the hyperbolic pairs `[e1, e2, f1, f2]` -/
  hyp : List (List ℤ)
  /-- the test vectors of the frame identity -/
  tests : List (List ℤ)

namespace RepData

/-- The fixed-vertex vector number `i`. -/
def r (R : RepData) (i : Fin 3) : List ℤ := R.aL.getD i []

/-- The candidates on the line number `k`. -/
def piece (R : RepData) (k : ℕ) : List (ℕ × List ℤ) :=
  pieceG R.cands (R.hyp.getD 0 []) (R.hyp.getD 1 []) (R.hyp.getD 2 []) (R.hyp.getD 3 [])
    (lines.getD k (false, (0, 0)))

/-- The instance of the piece number `k`. -/
def inst (R : RepData) (k : ℕ) : List PBC :=
  mkInst R.mL [R.r 0, R.r 1, R.r 2] R.tests (R.piece k)

/-- Every configuration with these `m` and fixed-vertex vectors satisfies the instance of one of
the twelve pieces. -/
def Sat (R : RepData) : Prop :=
  ∀ (a : Fin 3 → E 8 × E 8) (u : Fin 17 → E 8 × E 8), IsConfig true (vec16 (fn16 R.mL)) a u →
    (∀ i, a i = vec16 (fn16 (R.r i))) →
    ∃ k < 12, ∃ idx : Fin 17 → ℕ,
      (∀ cn ∈ R.inst k, cn.holds (assign (R.piece k).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((R.piece k).getD (idx t) (0, [])).2)

/-- The orbit vector number `t` of the listed solution `s` of the piece `k`. -/
noncomputable def solU (R : RepData) (k : ℕ) (s : List ℕ) (t : Fin 17) : E 8 × E 8 :=
  vec16 (fn16 ((R.piece k).getD (s.getD t 0) (0, [])).2)

/-- From a line to its number. -/
theorem sat_of_lines (R : RepData) (u : Fin 17 → E 8 × E 8)
    (hp : ∃ ln ∈ lines, ∃ idx : Fin 17 → ℕ,
      (∀ t, idx t < (pieceG R.cands (R.hyp.getD 0 []) (R.hyp.getD 1 []) (R.hyp.getD 2 [])
        (R.hyp.getD 3 []) ln).length) ∧
      (∀ cn ∈ mkInst R.mL [R.r 0, R.r 1, R.r 2] R.tests
          (pieceG R.cands (R.hyp.getD 0 []) (R.hyp.getD 1 []) (R.hyp.getD 2 []) (R.hyp.getD 3 []) ln),
        cn.holds (assign (pieceG R.cands (R.hyp.getD 0 []) (R.hyp.getD 1 []) (R.hyp.getD 2 [])
          (R.hyp.getD 3 []) ln).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((pieceG R.cands (R.hyp.getD 0 []) (R.hyp.getD 1 []) (R.hyp.getD 2 [])
        (R.hyp.getD 3 []) ln).getD (idx t) (0, [])).2)) :
    ∃ k < 12, ∃ idx : Fin 17 → ℕ,
      (∀ cn ∈ R.inst k, cn.holds (assign (R.piece k).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((R.piece k).getD (idx t) (0, [])).2) := by
  obtain ⟨ln, hln, idx, -, hsat, hu⟩ := hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hln
  have hget : lines.getD k (false, (0, 0)) = lines[k] := List.getD_eq_getElem _ _ hk
  refine ⟨k, hk, idx, ?_, ?_⟩
  · rw [inst, piece, hget]
    exact hsat
  · intro t
    rw [piece, hget]
    exact hu t

/-- **The census for one representative.** -/
theorem census_rep (R : RepData) (hsat : R.Sat) (sols : List (List (List ℕ)))
    (hsols : ∀ k < 12, (sols.getD k []).all solOK = true)
    (hcert : ∀ k < 12, GraphCert.PB.PBUnsat (toPB (fullInst (R.inst k) (sols.getD k []))))
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 R.mL)) a u) (ha : ∀ i, a i = vec16 (fn16 (R.r i))) :
    ∃ k < 12, ∃ s ∈ sols.getD k [], ∃ τ : Fin 17 ≃ Fin 17, ∀ t, u (τ t) = R.solU k s t := by
  obtain ⟨k, hk, idx, hinst, hu⟩ := hsat a u h ha
  obtain ⟨s, hs, τ, hτ⟩ := config_sol (R.piece k).length (R.inst k) (sols.getD k []) (hsols k hk)
    (hcert k hk) idx hinst
  refine ⟨k, hk, s, hs, τ, fun t => ?_⟩
  rw [hu (τ t), hτ t, solU]

end RepData

end SRG88O5O11.Census
