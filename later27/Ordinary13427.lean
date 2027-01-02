import OrdinaryCheck27
import All13427
namespace Later27
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option Elab.async false
theorem batch_count : targets.length = 185 ∧ batch.length = 85 := by native_decide
theorem batch_ok : batch.all quick = true := by native_decide

theorem main134 : Main134 := main_certify pure_aligned (by rw [← quick_eq];exact batch_ok)
theorem later_tests (h : Fewer) : Stage26.LaterTests := restore_fewer all134 main134 h
theorem later_bills (h : Fewer) : Stage26.Bills := Stage26.later (later_tests h)
end Later27
#print axioms Later27.batch_count
#print axioms Later27.main134
#print axioms Later27.later_bills
