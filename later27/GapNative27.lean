import DiscountGap27
namespace Later27
open OddCoverTotals25
set_option maxHeartbeats 480000000
set_option maxRecDepth 60000
set_option Elab.async false
theorem before_gaps : (rowsLeaf.map markedCols).sum = 206360 := by decide +kernel
theorem after_gaps : (rowsLeaf.map gapCount).sum = 110235 := by native_decide
end Later27
#print axioms Later27.after_gaps
