import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class2

/-!
# The configuration search: the data of class 2 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls2_ok : ClsOK cls2 := clsOK_of_checkB cls2 cls2S (by decide +kernel)

end SRG88O5O11.ConfSearch
