import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class5

/-!
# The configuration search: the data of class 5 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls5_ok : ClsOK cls5 := clsOK_of_checkB cls5 cls5S (by decide +kernel)

end SRG88O5O11.ConfSearch
