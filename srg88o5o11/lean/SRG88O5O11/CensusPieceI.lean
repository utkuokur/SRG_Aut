import SRG88K.Data.TestsE8
import SRG88O5O11.CensusLinesI
import SRG88O5O11.CensusInst

/-!
# The census in `⟨6⟩ ⊕ E₈`: the instance of each piece is satisfied by every configuration

`pieceOf cs e1 e2 f1 f2 ln` is the list of the candidates `(norm, vector)` on the line `ln`, and
`instOf T … ln` the pseudo-Boolean instance of this piece (`SRG88K.mkInst`) with the test vectors
`testsE8` and the three fixed-vertex vectors.

`piece_sat`: for a configuration with `m = (v₆, 4e₀)` and `a_i = (0, vec2 (T i))` there are a line
`ln` and positions `idx t` in `pieceOf … ln` of the 17 orbit vectors such that the assignment
`assign … idx` satisfies every constraint of `instOf T … ln`.

So if, for every line, the instance has no solutions other than those of a list, then the orbit
vectors of every configuration are given by one solution of the list.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- The candidates `(norm, vector)` on the line `ln`. -/
def pieceOf (cs : List (ℕ × List ℤ)) (e1 e2 f1 f2 : List ℤ) (ln : Bool × (ℤ × ℤ)) :
    List (ℕ × List ℤ) :=
  ((candList cs).filter fun c => onLine ln (ptL e1 e2 f1 f2 (cand16 c))).map fun c =>
    (c.2.1, cand16 c)

/-- The test vectors: those of the lattice and the three fixed-vertex vectors. -/
def testsOf (T : Fin 3 → List ℤ) : List (List ℤ) :=
  testsE8 ++ [aL16 (T 0), aL16 (T 1), aL16 (T 2)]

/-- The instance of the piece on the line `ln`. -/
def instOf (cs : List (ℕ × List ℤ)) (T : Fin 3 → List ℤ) (e1 e2 f1 f2 : List ℤ)
    (ln : Bool × (ℤ × ℤ)) : List PBC :=
  mkInst mL [aL16 (T 0), aL16 (T 1), aL16 (T 2)] (testsOf T) (pieceOf cs e1 e2 f1 f2 ln)

theorem testsE8_ok : testsE8.all (testOK false) = true := by decide +kernel

/-- **Every configuration satisfies the instance of one of the twelve pieces.** -/
theorem piece_sat (cs : List (ℕ × List ℤ)) (T : Fin 3 → List ℤ) (hT : ∀ i, (T i).length = 8)
    (hcs : ∀ c ∈ cs, ∃ i, c.2 = T i ∧ ∀ x ∈ (T i).drop c.1, x = 0) (e1 e2 f1 f2 : List ℤ)
    (hok : hypOK false mL (aL16 (T 0)) (aL16 (T 1)) (aL16 (T 2)) e1 e2 f1 f2 = true)
    (hTt : ∀ i, testOK false (aL16 (T i)) = true)
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (ha : ∀ i, a i = (0, vec2 (T i))) :
    ∃ ln ∈ lines, ∃ idx : Fin 17 → ℕ, (∀ t, idx t < (pieceOf cs e1 e2 f1 f2 ln).length) ∧
      (∀ cn ∈ instOf cs T e1 e2 f1 f2 ln,
        cn.holds (assign (pieceOf cs e1 e2 f1 f2 ln).length idx) = true) ∧
      ∀ t, u t = vec16 (fn16 ((pieceOf cs e1 e2 f1 f2 ln).getD (idx t) (0, [])).2) := by
  obtain ⟨ln, hln, hpiece⟩ := lines_of cs T hT hcs e1 e2 f1 f2 hok h ha
  choose c hc hon hu hl hn using hpiece
  -- the positions in the piece
  have hmem : ∀ t, ((c t).2.1, cand16 (c t)) ∈ pieceOf cs e1 e2 f1 f2 ln := fun t =>
    List.mem_map.mpr ⟨c t, List.mem_filter.mpr ⟨hc t, hon t⟩, rfl⟩
  have hpos : ∀ t, ∃ j, j < (pieceOf cs e1 e2 f1 f2 ln).length ∧
      (pieceOf cs e1 e2 f1 f2 ln).getD j (0, []) = ((c t).2.1, cand16 (c t)) := by
    intro t
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp (hmem t)
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hjv]⟩
  choose idx hlt hval using hpos
  refine ⟨ln, hln, idx, hlt, ?_, fun t => by rw [hval t]; exact hu t⟩
  have htests : ∀ b ∈ testsOf T, testOK false b = true := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact List.all_eq_true.mp testsE8_ok b hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact hTt 0
      · exact hTt 1
      · exact hTt 2
  exact mkInst_sound h mL (fun i => aL16 (T i)) rfl (fun i => (vec16_aL (T i) (hT i)).2) vec16_mL
    (fun i => by rw [ha i]; exact (vec16_aL (T i) (hT i)).1) (pieceOf cs e1 e2 f1 f2 ln) idx hlt
    (fun t => by rw [hval t]; exact hl t) (fun t => by rw [hval t]; exact hu t)
    (fun t => by rw [hval t]; exact hn t) (testsOf T) htests

theorem tripleIII_tests (i : Fin 3) : testOK false (aL16 (tripleIII i)) = true := by
  revert i
  decide +kernel

end SRG88O5O11.Census
