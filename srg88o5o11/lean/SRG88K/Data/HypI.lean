/-!
# Hyperbolic pairs modulo 5 for the three triples of `⟨6⟩ ⊕ E₈` (data)

Written by `tools/srg88/census_parent/hyp_data.py`; checked by `SRG88K.hypOK` in
`SRG88O5O11/CensusLinesI.lean`.  `hypT = (e1, e2, f1, f2)`.
-/

namespace SRG88K

/-- The hyperbolic pairs for the triple (i). -/
def hypI : List Int × List Int × List Int × List Int :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0])

/-- The hyperbolic pairs for the triple (ii). -/
def hypII : List Int × List Int × List Int × List Int :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2],
    [0, 0, 0, 0, 0, 2, 2, 1, 2, 3, 4, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4],
    [0, 0, 0, 0, 0, 2, 2, 1, 2, 3, 1, 4, 0, 1, 0, 0])

/-- The hyperbolic pairs for the triple (iii). -/
def hypIII : List Int × List Int × List Int × List Int :=
  ([0, 0, 0, 0, 0, 4, 4, 2, 4, 3, 3, 0, 0, 1, 0, 2],
    [0, 0, 0, 0, 0, 4, 4, 2, 4, 0, 0, 1, 0, 2, 3, 3],
    [0, 0, 0, 0, 0, 3, 3, 4, 3, 4, 3, 0, 0, 2, 2, 2],
    [0, 0, 0, 0, 0, 3, 3, 4, 3, 2, 1, 4, 0, 1, 4, 3])

end SRG88K
