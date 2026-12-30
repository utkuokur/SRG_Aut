import KovalSRG69.Octads.PackedPerm

/-!
# Packed data and the checks which the kernel runs on it

A list of `k` masks is packed as `Σ L[i] 2^(24 i)` (`masks k`), a word as `Σ (w[i]+1) 64^i` (`decodeWord`).  The
generators are checked once (`genOK`, fixing `B₀` for the stabilizer generators); an element of the case split
only needs that its word uses existing generators (`inRange`) and the maps it claims:
* `checkLvl0`: the word sends the octad to `B₀`;
* `checkSet`: the word sends the bisections of `L` into those of `R`, both lists of sides without repetitions;
* `checkOrient`: the word sends the tetrads of `o` into `R`.
-/

namespace KovalSRG69.Octads























theorem wordOK_of_inRange {gens w : List ℕ} (hg : gens.all genOK = true) (hw : inRange gens w = true) :
    wordOK gens w = true := by
  simp only [inRange, List.all_eq_true, decide_eq_true_eq] at hw
  simp only [wordOK, List.all_eq_true]
  intro g hg'
  exact List.all_eq_true.1 hg _ (List.getD_eq_getElem _ _ (hw g hg') ▸ List.getElem_mem _)

end KovalSRG69.Octads
