import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class1

/-!
# The configuration search: the data of class 1 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls1_ok : ClsOK cls1 := clsOK_of_checkB cls1 cls1S (by decide +kernel)

end SRG88O5O11.ConfSearch
