import MiddleCornerData21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

theorem g7_ok : g7.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g8_ok : g8.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g9_ok : g9.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g10_ok : g10.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g11_ok : g11.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g12_ok : g12.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g13_ok : g13.all (fun p => test p.1 p.2) = true := by decide +kernel
end
end OddCoverPrefix21.Corner
