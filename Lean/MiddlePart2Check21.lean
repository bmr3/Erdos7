import MiddleCornerData21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

theorem g14_ok : g14.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g15_ok : g15.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g16_ok : g16.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g17_ok : g17.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g18_ok : g18.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g19_ok : g19.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g20_ok : g20.all (fun p => test p.1 p.2) = true := by decide +kernel
end
end OddCoverPrefix21.Corner
