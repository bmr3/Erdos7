import Complete24
import Domain25
namespace OddCoverReplay25
open OddCoverReplay24
set_option maxHeartbeats 200000000
set_option maxRecDepth 80000
set_option Elab.async false

theorem allPlans : Exhaustive IndependentData :=
  byStamps _ (by decide +kernel)
end OddCoverReplay25
#print axioms OddCoverReplay25.allPlans
