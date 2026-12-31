import MiddleCornerData21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

theorem g21_ok : g21.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g22_ok : g22.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g23_ok : g23.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g24_ok : g24.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g25_ok : g25.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g26_ok : g26.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g27_ok : g27.all (fun p => test p.1 p.2) = true := by decide +kernel
end
end OddCoverPrefix21.Corner
