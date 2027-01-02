import Attach26
import Band0x26
import Band1x26
import Band2x26
import Band3x26
import Band4x26
import Band5x26
import Band6x26

namespace OddCoverTail26
open OddCoverTotals25 OddCoverLater25 OddCoverPacked
open OddCoverReserve
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem checked (p : ℕ) (hp : p < 140) : testBand p = true := by
  by_cases h0 : p < 20
  · have h := pass0 ⟨p-0,by omega⟩
    change testBand (0+(p-0)) = true at h
    rwa [show 0+(p-0) = p by omega] at h
  by_cases h1 : p < 40
  · have h := pass1 ⟨p-20,by omega⟩
    change testBand (20+(p-20)) = true at h
    rwa [show 20+(p-20) = p by omega] at h
  by_cases h2 : p < 60
  · have h := pass2 ⟨p-40,by omega⟩
    change testBand (40+(p-40)) = true at h
    rwa [show 40+(p-40) = p by omega] at h
  by_cases h3 : p < 80
  · have h := pass3 ⟨p-60,by omega⟩
    change testBand (60+(p-60)) = true at h
    rwa [show 60+(p-60) = p by omega] at h
  by_cases h4 : p < 100
  · have h := pass4 ⟨p-80,by omega⟩
    change testBand (80+(p-80)) = true at h
    rwa [show 80+(p-80) = p by omega] at h
  by_cases h5 : p < 120
  · have h := pass5 ⟨p-100,by omega⟩
    change testBand (100+(p-100)) = true at h
    rwa [show 100+(p-100) = p by omega] at h
  have h := pass6 ⟨p-120,by omega⟩
  change testBand (120+(p-120)) = true at h
  rwa [show 120+(p-120) = p by omega] at h

attribute [local irreducible] rowsMiddle keys site peak
theorem tariff134 {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key ∈ keys)
    (p : ℕ) (hp : p < 140) :
    peak 560 ((site (midEntry r.key) p).mid 33) ≤ slot (clean ((r.parts[34]?).getD 0)) p :=
  get_peak hr hk (checked p hp)

theorem at_mark {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key ∈ keys)
    (p : ℕ) (hp : p < 140) (j : Fin 280) :
    rates 560 ((site (midEntry r.key) p).mid 33) j.val ≤ slot (clean ((r.parts[34]?).getD 0)) p := by
  have h := tariff134 hr hk p hp
  rw [← worst_rates] at h
  exact (worst_le _ _).mp h _ j.isLt

end
end OddCoverTail26
#print axioms OddCoverTail26.tariff134
#print axioms OddCoverTail26.at_mark
