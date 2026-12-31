import MiddleCornerData21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

theorem g28_ok : g28.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g29_ok : g29.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g30_ok : g30.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g31_ok : g31.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g32_ok : g32.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g33_ok : g33.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g34_ok : g34.all (fun p => test p.1 p.2) = true := by decide +kernel
end
end OddCoverPrefix21.Corner
