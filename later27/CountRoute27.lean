import Plan27
import PlanMid27
import PlanMain27
import PlanLeaf27
namespace Later27
open OddCoverShape OddCoverTotals25 OddCoverTail26
set_option maxHeartbeats 200000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem leaf_ok : checked terminal rowsLeaf planLeaf = true := by decide +kernel
theorem mid_ok : checked intermediate rowsMiddle planMid = true := by decide +kernel
theorem main_ok : checked OddCoverTail26.ordinary rowsMain planMain = true := by decide +kernel
theorem omitted :
    28*(planMid.map removed).sum = 8260 ∧
    28*(planMain.map removed).sum = 12012 ∧
    28*(planLeaf.map removed).sum = 896 ∧
    28*((planMid.map removed).sum + (planMain.map removed).sum + (planLeaf.map removed).sum) =
      21168 := by decide +kernel
end Later27
#print axioms Later27.leaf_ok
#print axioms Later27.mid_ok
#print axioms Later27.main_ok
#print axioms Later27.omitted
