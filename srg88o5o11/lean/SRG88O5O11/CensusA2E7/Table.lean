import SRG88O5O11.CensusA2E7.Piece1_0
import SRG88O5O11.CensusA2E7.Piece1_1
import SRG88O5O11.CensusA2E7.Piece1_2
import SRG88O5O11.CensusA2E7.Piece1_3
import SRG88O5O11.CensusA2E7.Piece1_4
import SRG88O5O11.CensusA2E7.Piece2_0
import SRG88O5O11.CensusA2E7.Piece2_1
import SRG88O5O11.CensusA2E7.Piece2_2
import SRG88O5O11.CensusA2E7.Piece2_3
import SRG88O5O11.CensusA2E7.Piece2_4
import SRG88O5O11.CensusA2E7.Piece2_5
import SRG88O5O11.CensusA2E7.Piece2_6
import SRG88O5O11.CensusA2E7.Piece2_7
import SRG88O5O11.CensusA2E7.Piece2_8
import SRG88O5O11.CensusA2E7.Piece2_9

/-!
# The 15 representatives of `A₂ ⊕ E₇` (generated)

`repsA`: their data, for printing the instances and for the statement of the census.
-/

namespace SRG88O5O11.Census

open SRG88K

/-- The data of the 15 representatives. -/
def repsA : List RepData := [
  Rep1_0.data,
  Rep1_1.data,
  Rep1_2.data,
  Rep1_3.data,
  Rep1_4.data,
  Rep2_0.data,
  Rep2_1.data,
  Rep2_2.data,
  Rep2_3.data,
  Rep2_4.data,
  Rep2_5.data,
  Rep2_6.data,
  Rep2_7.data,
  Rep2_8.data,
  Rep2_9.data]

/-- Their names (for file names). -/
def repNames : List String := ["Rep1_0", "Rep1_1", "Rep1_2", "Rep1_3", "Rep1_4", "Rep2_0", "Rep2_1", "Rep2_2", "Rep2_3", "Rep2_4", "Rep2_5", "Rep2_6", "Rep2_7", "Rep2_8", "Rep2_9"]

end SRG88O5O11.Census
