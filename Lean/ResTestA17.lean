import ResEvidence17

namespace OddCoverResidual
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option Elab.async false

theorem check1 : verify 1 batch1 = true := by decide +kernel

theorem check4 : verify 4 batch4 = true := by decide +kernel

end OddCoverResidual
#print axioms OddCoverResidual.check1
#print axioms OddCoverResidual.check4
