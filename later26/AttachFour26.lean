import AllSources26
import SamplesFour26
import BandProof26

namespace OddCoverTail26
open OddCoverTotals25 OddCoverLater25 OddCoverPacked
open OddCoverReserve
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option Elab.async false

def keysFour : List ℕ := [157379,169559,169699,185379,185939,189159,189439]

def attachedFour (r : Certificate) := !(keysFour.contains r.key) ||
  (homogeneous 4 19 (midEntry r.key) && ((r.parts[34]?).getD 0 == benchmarkFour))

theorem keyOrderFour : (rowsMiddle.map (·.key)).filter (keysFour.contains ·) = keysFour := by decide +kernel
theorem attachesFour : rowsMiddle.all attachedFour = true := by decide +kernel
theorem benchmarkFourClean : clean benchmarkFour = benchmarkFour := by decide +kernel

attribute [local irreducible] rowsMiddle keysFour homogeneous site peak benchmarkFour paid
theorem get_peakFour {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key ∈ keysFour)
    {p : ℕ} (hp : testBandFour p = true) :
    peak 2240 ((site (midEntry r.key) p).mid 33) ≤ slot (clean ((r.parts[34]?).getD 0)) p := by
  have h := List.all_eq_true.mp attachesFour r hr
  have ht : keysFour.contains r.key = true := List.contains_iff_mem.mpr hk
  simp only [attachedFour,ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.2,benchmarkFourClean]
  unfold testBandFour at hp
  exact paid_peak h.1 hp

end
end OddCoverTail26
#print axioms OddCoverTail26.get_peakFour
