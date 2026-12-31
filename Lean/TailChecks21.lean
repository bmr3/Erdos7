import TailCalc21
import LowEdges21
import InteriorData21
import Outer17
namespace OddCoverTails21
open OddCoverPacked OddCoverAxes OddCoverShape OddCoverLive OddCoverGroups OddCoverCorners21
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option Elab.async false
def raw (t : ℕ) (b : Fin 2) (k : ℕ) (p : Cube) :=
  if k = 4 then OddCoverPrefix21.read t (b,p)/16%16 else
  if k = 5 then OddCoverPrefix21.read t (b,p)/256 else
  OddCoverPrefix21.lin t b (k/2+1) (k%2+1) p
def before (s : ℕ) := ∀ (b : Fin 2) (k : Fin 6) (p : Cube),
  slot (geo (2*s+b.val) k.val) (index p) = raw (OddCoverPrefix21.grid s) b k.val p
private theorem g0 : before 0 := by unfold before; decide +kernel
private theorem g1 : before 1 := by unfold before; decide +kernel
private theorem g2 : before 2 := by unfold before; decide +kernel
private theorem g3 : before 3 := by unfold before; decide +kernel
private theorem g4 : before 4 := by unfold before; decide +kernel
private theorem g5 : before 5 := by unfold before; decide +kernel
theorem calibrated (s : Fin 6) : before s.val := by
  fin_cases s
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
theorem passed (i : Fin 12) : test i.val = true := by
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
def totalFee (s : ℕ) := ((List.range 11).map fun i =>
  ((List.range 8).map fun j => fees s (8*i+j)).sum).sum
def plan (g : ℕ) := 2*(g/560)+(mark g).1.val
def account (g : ℕ) := slot (totalFee (plan g)) (index (mark g).2) == endCap g
private def chunk (s : ℕ) := (groups17.filter (fun g => g/280 == s)).all account

private theorem check0 : chunk 0 = true := by decide +kernel
private theorem check1 : chunk 1 = true := by decide +kernel
private theorem check2 : chunk 2 = true := by decide +kernel
private theorem check3 : chunk 3 = true := by decide +kernel
private theorem check4 : chunk 4 = true := by decide +kernel
private theorem check5 : chunk 5 = true := by decide +kernel
private theorem check6 : chunk 6 = true := by decide +kernel
private theorem check7 : chunk 7 = true := by decide +kernel
private theorem check8 : chunk 8 = true := by decide +kernel
private theorem check9 : chunk 9 = true := by decide +kernel
private theorem check10 : chunk 10 = true := by decide +kernel
private theorem check11 : chunk 11 = true := by decide +kernel

private theorem chunks (s : Fin 12) : chunk s.val = true := by
  fin_cases s
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11

theorem funded : groups17.all account = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have h : g < 3360 := members_lt hg
  have ht := chunks ⟨g/280,by omega⟩
  exact List.all_eq_true.mp ht g (List.mem_filter.mpr ⟨hg,beq_self_eq_true _⟩)


end
end OddCoverTails21
