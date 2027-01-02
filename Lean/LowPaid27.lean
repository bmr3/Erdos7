import LowCoverage27
import SpatialTests27
import Low27x0
import Low27x1
import Low27x2
import Low27x3
import Low27x4
import Low27x5
import Low27x6
import Low27x7
import Low27x8
import Low27x9
import LowLeaf27x0
import LowLeaf27x1
import LowLeaf27x2
import LowLeaf27x3
import LowLeaf27x4
import LowLeaf27x5

namespace Spatial27
open OddCoverShape OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] rowsMiddle rowsLeaf terminal
theorem allMiddle : rowsMiddle.all low = true := by
  apply complete (n:=10) (k:=21) (by decide) (by rw [middleCount];decide)
  intro j
  fin_cases j
  · exact low0
  · exact low1
  · exact low2
  · exact low3
  · exact low4
  · exact low5
  · exact low6
  · exact low7
  · exact low8
  · exact low9

theorem allLeaf : (terminal.zip rowsLeaf).all leafLow = true := by
  apply complete (n:=6) (k:=18) (by decide) (by rw [leafCount];decide)
  intro j
  fin_cases j
  · exact leafLowPart0
  · exact leafLowPart1
  · exact leafLowPart2
  · exact leafLowPart3
  · exact leafLowPart4
  · exact leafLowPart5

theorem middleLow {r : Certificate} (hr : r ∈ rowsMiddle) {v : ℕ} (hv : v < 140) :
    LowAt (midEntry r.key) r v := by
  have h := List.all_eq_true.mp allMiddle r hr
  unfold low at h
  let e := midEntry r.key
  simp only [LowAt,rates,site]
  exact correct e (first false e) v (decodeQ16 e.xi7) (d:=slot (clean ((r.parts[0]?).getD 0)) v)
    (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem terminalLow {e : Entry} {r : Certificate} (he : e ∈ terminal) (hr : r ∈ rowsLeaf)
    (hid : leafGroup r = terminalId e) {v : ℕ} (hv : v < 140) : LowAt e r v := by
  have h := List.all_eq_true.mp allLeaf (e,r) (Later27.leaf_aligned he hr hid)
  unfold leafLow at h
  simp only [LowAt,rates,site]
  exact correct e (first false e) v (decodeQ16 e.xi7) (d:=slot (clean ((r.parts[0]?).getD 0)) v)
    (List.all_eq_true.mp h v (List.mem_range.mpr hv))
end Spatial27
#print axioms Spatial27.middleLow
#print axioms Spatial27.terminalLow
