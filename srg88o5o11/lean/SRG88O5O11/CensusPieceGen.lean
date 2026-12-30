import SRG88O5O11.CensusLines
import SRG88O5O11.CensusInst

/-!
# Every configuration satisfies the instance of one of the twelve pieces (general form)

`piece_sat_gen`: for a configuration given by lists (`mL`, `aL i`), a list `cands` of candidates
`(norm, vector)` that contains every orbit vector, hyperbolic pairs that pass `hypOK` and test
vectors that pass `testOK`, there are a line `ln` of `SRG88K.lines` and positions `idx t` in the
piece `pieceG cands … ln` (the candidates on the line) such that the assignment `assign … idx`
satisfies every constraint of `SRG88K.mkInst mL [aL 0, aL 1, aL 2] tests (pieceG cands … ln)`.

It holds for both lattices (`second`).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

/-- The candidates `(norm, vector)` on the line `ln`. -/
def pieceG (cands : List (ℕ × List ℤ)) (e1 e2 f1 f2 : List ℤ) (ln : Bool × (ℤ × ℤ)) :
    List (ℕ × List ℤ) :=
  cands.filter fun c => onLine ln (ptL e1 e2 f1 f2 c.2)

/-- **Every configuration satisfies the instance of one of the twelve pieces.** -/
theorem piece_sat_gen {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig second m a u) (mL : List ℤ) (aL : Fin 3 → List ℤ)
    (hmL : mL.length = 16) (haL : ∀ i, (aL i).length = 16) (hm : m = vec16 (fn16 mL))
    (ha : ∀ i, a i = vec16 (fn16 (aL i))) (cands : List (ℕ × List ℤ))
    (hcand : ∀ t, ∃ c ∈ cands, c.2.length = 16 ∧ u t = vec16 (fn16 c.2) ∧
      e8e8Form (u t) (u t) = (c.1 : ℚ))
    (e1 e2 f1 f2 : List ℤ) (hok : hypOK second mL (aL 0) (aL 1) (aL 2) e1 e2 f1 f2 = true)
    (tests : List (List ℤ)) (htests : ∀ b ∈ tests, testOK second b = true) :
    ∃ ln ∈ lines, ∃ idx : Fin 17 → ℕ, (∀ t, idx t < (pieceG cands e1 e2 f1 f2 ln).length) ∧
      (∀ cn ∈ mkInst mL [aL 0, aL 1, aL 2] tests (pieceG cands e1 e2 f1 f2 ln),
        cn.holds (assign (pieceG cands e1 e2 f1 f2 ln).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((pieceG cands e1 e2 f1 f2 ln).getD (idx t) (0, [])).2) := by
  choose c hc hl hu hn using hcand
  obtain ⟨ln, hln, hline⟩ := lines_cover h mL aL hmL haL hm ha e1 e2 f1 f2 hok
    (fun t => (c t).2) hl hu
  have hmem : ∀ t, c t ∈ pieceG cands e1 e2 f1 f2 ln := fun t =>
    List.mem_filter.mpr ⟨hc t, hline t⟩
  have hpos : ∀ t, ∃ j, j < (pieceG cands e1 e2 f1 f2 ln).length ∧
      (pieceG cands e1 e2 f1 f2 ln).getD j (0, []) = c t := by
    intro t
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp (hmem t)
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hjv]⟩
  choose idx hlt hval using hpos
  refine ⟨ln, hln, idx, hlt, ?_, fun t => by rw [hval t]; exact hu t⟩
  exact mkInst_sound h mL aL hmL haL hm ha (pieceG cands e1 e2 f1 f2 ln) idx hlt
    (fun t => by rw [hval t]; exact hl t) (fun t => by rw [hval t]; exact hu t)
    (fun t => by rw [hval t]; exact hn t) tests htests

/-- The candidates of norm 40 and 30 as one list `(norm, vector)`. -/
def candsOf (c40 c30 : List (List ℤ)) : List (ℕ × List ℤ) :=
  c40.map (fun L => (40, L)) ++ c30.map (fun L => (30, L))

/-- **The twelve pieces for a representative of `A₂ ⊕ E₇`**, from its candidate lists, hyperbolic
pairs and test vectors. -/
theorem piece_sat2 (mL : List ℤ) (r : Fin 3 → List ℤ) (hmL : mL.length = 16)
    (hrl : ∀ i, (r i).length = 16) (c40 c30 : List (List ℤ))
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 mL)) a u) (ha : ∀ i, a i = vec16 (fn16 (r i)))
    (hcand : ∀ t, ∃ L : List ℤ, L.length = 16 ∧ u t = vec16 (fn16 L) ∧
      ((e8e8Form (u t) (u t) = 40 ∧ L ∈ c40) ∨ (e8e8Form (u t) (u t) = 30 ∧ L ∈ c30)))
    (e1 e2 f1 f2 : List ℤ) (hok : hypOK true mL (r 0) (r 1) (r 2) e1 e2 f1 f2 = true)
    (tests : List (List ℤ)) (htests : tests.all (testOK true) = true) :
    ∃ ln ∈ lines, ∃ idx : Fin 17 → ℕ,
      (∀ t, idx t < (pieceG (candsOf c40 c30) e1 e2 f1 f2 ln).length) ∧
      (∀ cn ∈ mkInst mL [r 0, r 1, r 2] tests (pieceG (candsOf c40 c30) e1 e2 f1 f2 ln),
        cn.holds (assign (pieceG (candsOf c40 c30) e1 e2 f1 f2 ln).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((pieceG (candsOf c40 c30) e1 e2 f1 f2 ln).getD (idx t) (0, [])).2) := by
  apply piece_sat_gen h mL r hmL hrl rfl ha (candsOf c40 c30) ?_ e1 e2 f1 f2 hok tests
    (List.all_eq_true.mp htests)
  intro t
  obtain ⟨L, hL, hu, hcase⟩ := hcand t
  rcases hcase with ⟨hn, hmem⟩ | ⟨hn, hmem⟩
  · refine ⟨(40, L), List.mem_append_left _ (List.mem_map.mpr ⟨L, hmem, rfl⟩), hL, hu, ?_⟩
    rw [hn]
    norm_num
  · refine ⟨(30, L), List.mem_append_right _ (List.mem_map.mpr ⟨L, hmem, rfl⟩), hL, hu, ?_⟩
    rw [hn]
    norm_num

end SRG88O5O11.Census
