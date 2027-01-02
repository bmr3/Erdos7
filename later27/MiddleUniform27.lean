import FastLink27
namespace Later27
open OddCoverTotals25
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 70000000
theorem middle_weights : rowsMiddle.all entryOK = true := by decide +kernel
end Later27
#print axioms Later27.middle_weights
