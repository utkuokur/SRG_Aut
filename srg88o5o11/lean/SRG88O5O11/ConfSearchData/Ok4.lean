import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class4

/-!
# The configuration search: the data of class 4 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls4_ok : ClsOK cls4 := clsOK_of_checkB cls4 cls4S (by decide +kernel)

end SRG88O5O11.ConfSearch
