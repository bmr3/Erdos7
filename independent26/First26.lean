import Numeric26
import Fewer26
namespace LocalBridge26
open OddCoverReplay25 OddCoverBridge26 CommonCorner26
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

theorem initial26 (hi : OpenAxes) (hc : Fewer) :
    InitialBills ∧ SplitOrigins ∧ CommonJobs initialTable ∧ SeparateJobs initialTable :=
  let h := initial_fewer (iff_split.mp hi) hc
  let k := origins (attach hi)
  ⟨h,k,initial_jobs h k⟩

end LocalBridge26
#print axioms CommonCorner26.newCount
#print axioms LocalBridge26.initial26
