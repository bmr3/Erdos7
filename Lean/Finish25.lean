import OrbitChecked25
import Exhaustive25
import Pay25

namespace OddCoverReplay25
open OddCoverReplay24
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
set_option Elab.async false

/-- All routed vertices preserve both maxima and carry all 280 payments. -/
theorem allOrbitBills : AllGeometric IndependentData CommonData :=
  transport_all allCommon checked

/-- The two remaining obligations are geometric estimates at their origins. -/
theorem initial25 (h : Origins IndependentData CommonData) : InitialBills :=
  by_origins allPlans allIndependent allOrbitBills h
end OddCoverReplay25
#print axioms OddCoverReplay25.allOrbitBills
#print axioms OddCoverReplay25.initial25
