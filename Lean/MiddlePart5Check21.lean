import MiddleCornerData21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

theorem g35_ok : g35.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g36_ok : g36.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g37_ok : g37.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g38_ok : g38.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g39_ok : g39.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g40_ok : g40.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g41_ok : g41.all (fun p => test p.1 p.2) = true := by decide +kernel
end
end OddCoverPrefix21.Corner
