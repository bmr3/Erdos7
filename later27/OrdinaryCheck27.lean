import OrdinaryBasis27
namespace Later27
set_option maxHeartbeats 120000000
set_option maxRecDepth 70000
set_option Elab.async false
theorem pure_aligned : chosen.all pureEntry = true := by decide +kernel
theorem source_count : chosen.length = 185 := by decide +kernel
end Later27
#print axioms Later27.pure_aligned
