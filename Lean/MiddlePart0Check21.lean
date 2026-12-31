import MiddleCornerData21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

theorem g0_ok : g0.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g1_ok : g1.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g2_ok : g2.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g3_ok : g3.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g4_ok : g4.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g5_ok : g5.all (fun p => test p.1 p.2) = true := by decide +kernel
theorem g6_ok : g6.all (fun p => test p.1 p.2) = true := by decide +kernel
end
end OddCoverPrefix21.Corner
