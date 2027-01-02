import AllSources26
import Samples26
import BandProof26

namespace OddCoverTail26
open OddCoverTotals25 OddCoverLater25 OddCoverPacked
open OddCoverReserve
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option Elab.async false

def keys : List ℕ := [69327,72267,73107]

def attached (r : Certificate) := !(keys.contains r.key) ||
  (homogeneous 1 27 (midEntry r.key) && ((r.parts[34]?).getD 0 == benchmark))

theorem keyOrder : (rowsMiddle.take 3).map (·.key) = keys := by decide +kernel
theorem attaches : rowsMiddle.all attached = true := by decide +kernel
theorem benchmarkClean : clean benchmark = benchmark := by decide +kernel

attribute [local irreducible] rowsMiddle keys homogeneous site peak benchmark paid
theorem get_peak {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key ∈ keys)
    {p : ℕ} (hp : testBand p = true) :
    peak 560 ((site (midEntry r.key) p).mid 33) ≤ slot (clean ((r.parts[34]?).getD 0)) p := by
  have h := List.all_eq_true.mp attaches r hr
  have ht : keys.contains r.key = true := List.contains_iff_mem.mpr hk
  simp only [attached,ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.2,benchmarkClean]
  unfold testBand at hp
  exact paid_peak h.1 hp

end
end OddCoverTail26
#print axioms OddCoverTail26.get_peak
