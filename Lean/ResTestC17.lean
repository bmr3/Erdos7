import ResEvidence17

namespace OddCoverResidual
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option Elab.async false

theorem check3 : verify 3 batch3 = true := by decide +kernel

theorem check6 : verify 6 batch6 = true := by decide +kernel

end OddCoverResidual
#print axioms OddCoverResidual.check3
#print axioms OddCoverResidual.check6
