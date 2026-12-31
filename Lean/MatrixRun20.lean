import MatrixData20

namespace OddCoverBits20
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem columns20 : ∀ b, checkColumns (book b) b = true := by decide +kernel
theorem blocks20 : ∀ b, checkBlocks (book b) b = true := by decide +kernel
theorem targets20 : ∀ b, checkTargets (book b) b = true := by decide +kernel

end OddCoverBits20
#print axioms OddCoverBits20.columns20
#print axioms OddCoverBits20.blocks20
#print axioms OddCoverBits20.targets20
