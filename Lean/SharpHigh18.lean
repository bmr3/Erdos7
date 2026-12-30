import Attain18
import Match18
import ResCenter17

/-! All 840 numerical upper bounds for the central high tariff.
Attainment concerns the maximum of the 24 classes. -/
namespace OddCoverAxes.Scan18
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem Valid.exact_max {F : Frame} {a : Fields} {n : ℕ} (H : Valid a n)
    (hf : Fits a F) (hw : Sharp a) (p : Cube) :
    bandMax F (fun _ => 36032716) p = cap a p := by
  refine le_antisymm (H.upper hf p) ?_
  obtain ⟨j,hj⟩ := hw p
  rw [H.band_eq hf] at hj
  have ht := le_refl (bandMax F (fun _ => 36032716) p)
  simp only [bandMax,line_le] at ht
  rw [← hj]
  exact ht j.1 j.2.1 j.2.2.1 j.2.2.2

def tight (i : Fin 6) := ![sharp0,sharp1,sharp2,sharp3,sharp4,sharp5] i
def highCost (i : Fin 6) (p : Cube) := cap (tight i) p

theorem all_tight (i : Fin 6) (p : Cube) :
    bandMax (frame16 i.val) (fun _ => 36032716) p = highCost i p := by
  fin_cases i
  · exact checked0.exact_max ⟨rfl,rfl,rfl⟩ won0 p
  · exact checked1.exact_max ⟨rfl,rfl,rfl⟩ won1 p
  · exact checked2.exact_max ⟨rfl,rfl,rfl⟩ won2 p
  · exact checked3.exact_max ⟨rfl,rfl,rfl⟩ won3 p
  · exact checked4.exact_max ⟨rfl,rfl,rfl⟩ won4 p
  · exact checked5.exact_max ⟨rfl,rfl,rfl⟩ won5 p

theorem high_certified (i : Fin 6) (p : Cube) :
    rawPeak (frame16 i.val) 12 9 (firstPrice true mainW) p ≤ highCost i p := by
  have he : firstPrice true mainW = hingeTwo (fun _ => 36032716) :=
    funext fun z => funext fun n => first_center17 true z n
  rw [he,← all_tight]
  exact band_high _ _ _

end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.all_tight
#print axioms OddCoverAxes.Scan18.high_certified
#check OddCoverAxes.Scan18.high_certified
