import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class7

/-!
# The configuration search: the data of class 7 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls7_ok : ClsOK cls7 := clsOK_of_checkB cls7 cls7S (by decide +kernel)

end SRG88O5O11.ConfSearch
