import SRG88O5O11.ConfSearchCheck
import SRG88O5O11.ConfSearchData.Class6

/-!
# The configuration search: the data of class 6 are valid (one kernel evaluation)
-/

namespace SRG88O5O11.ConfSearch

set_option maxRecDepth 100000 in
theorem cls6_ok : ClsOK cls6 := clsOK_of_checkB cls6 cls6S (by decide +kernel)

end SRG88O5O11.ConfSearch
