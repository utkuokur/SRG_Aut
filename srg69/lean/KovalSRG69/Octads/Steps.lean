import KovalSRG69.Octads.Checks

/-!
# The steps of the case split

For a word `w` in generators which fix `B₀` (`stabGenOK`): the word fixes `B₀` (`wordMask_b0`) and commutes with
`^^^` and `&&&` (`wordMask_xor`, `wordMask_land`); moving a design by the word moves the masks of its members
(`toMask_map_wordEmb`).
-/

namespace KovalSRG69.Octads

open Finset GraphCert.PB
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

theorem pmask_xor {n : ℕ} (hn : validP n = true) (x y : ℕ) : pmask n (x ^^^ y) = pmask n x ^^^ pmask n y := by
  rw [← toMask_ofMask (pmask_lt hn _), ← toMask_ofMask (Nat.xor_lt_two_pow (pmask_lt hn x) (pmask_lt hn y)),
    ofMask_xor, ofMask_pmask hn, ofMask_pmask hn, ofMask_pmask hn, ofMask_xor, map_symmDiff']

theorem wordMask_xor {gens : List ℕ} (hg : gens.all genOK = true) :
    ∀ (w : List ℕ), inRange gens w = true → ∀ x y, wordMask gens w (x ^^^ y) = wordMask gens w x ^^^ wordMask gens w y
  | [], _, x, y => rfl
  | g :: w, hw, x, y => by
    simp only [inRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hgen : genOK (gens.getD g 0) = true :=
      List.all_eq_true.1 hg _ (List.getD_eq_getElem _ _ hw.1 ▸ List.getElem_mem _)
    simp only [wordMask, List.foldr_cons]
    rw [show w.foldr (fun g acc => pmask (gens.getD g 0) acc) (x ^^^ y) = wordMask gens w (x ^^^ y) from rfl,
      wordMask_xor hg w (by simpa [inRange] using hw.2) x y, pmask_xor (genOK_valid hgen)]
    rfl

theorem wordMask_b0 {gens : List ℕ} {b₀ : ℕ} (hg : gens.all (stabGenOK b₀) = true) :
    ∀ (w : List ℕ), inRange gens w = true → wordMask gens w b₀ = b₀
  | [], _ => rfl
  | g :: w, hw => by
    simp only [inRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hs : stabGenOK b₀ (gens.getD g 0) = true :=
      List.all_eq_true.1 hg _ (List.getD_eq_getElem _ _ hw.1 ▸ List.getElem_mem _)
    simp only [wordMask, List.foldr_cons]
    rw [show w.foldr (fun g acc => pmask (gens.getD g 0) acc) b₀ = wordMask gens w b₀ from rfl,
      wordMask_b0 hg w (by simpa [inRange] using hw.2)]
    simp only [stabGenOK, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs.2

theorem genOK_of_stab {gens : List ℕ} {b₀ : ℕ} (hg : gens.all (stabGenOK b₀) = true) : gens.all genOK = true := by
  simp only [List.all_eq_true] at hg ⊢
  intro g hg'
  have := hg g hg'
  simp only [stabGenOK, Bool.and_eq_true] at this
  exact this.1

/-- The mask of a moved set. -/
theorem toMask_map_wordEmb {gens w : List ℕ} (hw : wordOK gens w = true) (T : Finset (Fin 24)) :
    toMask (T.map (wordEmb gens w hw)) = wordMask gens w (toMask T) := by
  have hlt : wordMask gens w (toMask T) < 2 ^ 24 := by
    have := toMask_lt (T.map (wordEmb gens w hw))
    rwa [← ofMask_toMask T, ← ofMask_wordMask gens w hw, toMask_ofMask] at this
    -- `wordMask` of a mask below `2^24` stays below `2^24`
    induction w with
    | nil => exact toMask_lt T
    | cons g w ih =>
      simp only [wordOK, List.all_cons, Bool.and_eq_true] at hw
      exact pmask_lt (genOK_valid hw.1) _
  rw [← toMask_ofMask hlt, ofMask_wordMask gens w hw, ofMask_toMask]

theorem pmask_land {n : ℕ} (hn : validP n = true) (x y : ℕ) : pmask n (x &&& y) = pmask n x &&& pmask n y := by
  rw [← toMask_ofMask (pmask_lt hn _), ← toMask_ofMask (Nat.and_lt_two_pow _ (pmask_lt hn y)),
    ofMask_land, ofMask_pmask hn, ofMask_pmask hn, ofMask_pmask hn, ofMask_land, Finset.map_inter]

theorem wordMask_land {gens : List ℕ} (hg : gens.all genOK = true) :
    ∀ (w : List ℕ), inRange gens w = true → ∀ x y, wordMask gens w (x &&& y) = wordMask gens w x &&& wordMask gens w y
  | [], _, x, y => rfl
  | g :: w, hw, x, y => by
    simp only [inRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hgen : genOK (gens.getD g 0) = true :=
      List.all_eq_true.1 hg _ (List.getD_eq_getElem _ _ hw.1 ▸ List.getElem_mem _)
    simp only [wordMask, List.foldr_cons]
    rw [show w.foldr (fun g acc => pmask (gens.getD g 0) acc) (x &&& y) = wordMask gens w (x &&& y) from rfl,
      wordMask_land hg w (by simpa [inRange] using hw.2) x y, pmask_land (genOK_valid hgen)]
    rfl

theorem wordMask_injective {gens : List ℕ} (hg : gens.all genOK = true) {w : List ℕ} (hw : inRange gens w = true)
    {x y : ℕ} (hx : x < 2 ^ 24) (hy : y < 2 ^ 24) (h : wordMask gens w x = wordMask gens w y) : x = y := by
  have hok := wordOK_of_inRange hg hw
  have := congrArg ofMask h
  rw [ofMask_wordMask gens w hok, ofMask_wordMask gens w hok] at this
  rw [← toMask_ofMask hx, ← toMask_ofMask hy, Finset.map_injective _ this]

theorem digits_lt (w n : ℕ) : ∀ k, ∀ x ∈ digits w n k, x < 2 ^ w
  | 0, x, h => by simp [digits] at h
  | k + 1, x, h => by
    simp only [digits, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by positivity)
    · exact digits_lt w (n / 2 ^ w) k x h

end KovalSRG69.Octads
