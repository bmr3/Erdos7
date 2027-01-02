import Independent27
import CommonPaid27
import First26

namespace Exact27
open OddCoverReplay25 OddCoverBridge26
set_option maxHeartbeats 1600000
set_option maxRecDepth 50000
set_option Elab.async false
theorem initial : InitialBills ∧ SplitOrigins ∧ CommonJobs initialTable ∧ SeparateJobs initialTable :=
  LocalBridge26.initial26 axes FastMark27.all_paid
theorem initialBills : InitialBills := initial.1
theorem origins : SplitOrigins := initial.2.1
end Exact27
#print axioms Exact27.initial
#print axioms Exact27.initialBills
#print axioms Exact27.origins
