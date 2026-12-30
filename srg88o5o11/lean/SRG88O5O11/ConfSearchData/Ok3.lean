import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class3

/-!
# The configuration search: the data of class 3 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls3_ok : ClsOK cls3 := clsOK_of_checkB cls3 cls3S (by decide +kernel)

end SRG88O5O11.ConfSearch
