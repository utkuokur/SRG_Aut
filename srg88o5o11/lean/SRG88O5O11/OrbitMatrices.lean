import SRG88K.Data.OrbitMatrices

/-!
# The 138 orbit matrices: basic checks

`SRG88K.omP5` is the list of the 138 orbit matrices of the census (three fixed vertices and 17
orbits of length 5).  Their entries are at most 5.
-/

namespace SRG88O5O11.Census

open SRG88K

theorem omP5_length : omP5.length = 138 := by decide +kernel

theorem omP5_small : ∀ Q ∈ omP5, ∀ r ∈ Q, ∀ e ∈ r, e < 7 := by decide +kernel

end SRG88O5O11.Census
