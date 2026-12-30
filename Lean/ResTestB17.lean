import ResEvidence17

namespace OddCoverResidual
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option Elab.async false

theorem check2 : verify 2 batch2 = true := by decide +kernel

theorem check5 : verify 5 batch5 = true := by decide +kernel

end OddCoverResidual
#print axioms OddCoverResidual.check2
#print axioms OddCoverResidual.check5
