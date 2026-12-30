import PeakBound17
import HighData17

/-! A certificate stores 174 integers per shape. Each of the four arrays
is checked separately against the corresponding kernel calculation. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem Fields.high {a : Fields} (h : a.pass) {F : Frame}
    (hb : F.b = a.b) (hr : F.r = a.r) (hc : F.c = a.c) (p : Cube) :
    rawPeak F 12 9 (hingeTwo (fun _ => 36032716)) p ≤ a.totals.eval p := by
  have hh : F.active ⊆ a.l.toFinset := by rw [Frame.active,hb,hr,hc]; exact h.1
  refine (rawPeak_le a.l hh _ p).trans ?_
  rw [limitPeak,hb,sliceTest_eq h.2 p]

end
end OddCoverAxes
#print axioms OddCoverAxes.Fields.high
