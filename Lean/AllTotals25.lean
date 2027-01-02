import PriceRoute25
import LinkMain25

namespace OddCoverTotals25
open OddCoverVectors
set_option maxRecDepth 65000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem actualMain : RouteDirect rowsMain vectorMain :=
  direct bridgeMain (by decide +kernel)

theorem laterCounts :
    rowsMiddle.length = 209 ∧ rowsMain.length = 1900 ∧ rowsLeaf.length = 107 ∧
    vectorLeaf.length = 1502 ∧
    140 * (vectorMiddle.length + vectorMain.length + vectorLeaf.length) = 505540 :=
  by decide +kernel

end OddCoverTotals25
#print axioms OddCoverTotals25.actualMain
#print axioms OddCoverTotals25.actualMiddle
#print axioms OddCoverTotals25.actualLeaf
#print axioms OddCoverTotals25.laterCounts
