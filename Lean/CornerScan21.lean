import CornerData21
import FinalSum21
import Interior21

/-! The fixed mark has no projection at the zero-zero layer. Validate
its intercept and extra placement in parallel with the three proposed
parts of the other layers. The latter parts are separate obligations. -/
namespace OddCoverCorners21
open Finset OddCoverLive OddCoverShape OddCoverGroups OddCoverInteger
  OddCoverSummary OddCoverAxes OddCoverPacked OddCoverSum21
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option Elab.async false

abbrev rate : ℕ := 216196296
abbrev frame (g : ℕ) := frame16 (g/560)
abbrev mark (g : ℕ) := decodeQ16 (g/2%280)
def scale (b : Fin 2) (z : Grid) := weights (20*b.val + 4*z.1.val + z.2.val)
def bad : List ℕ := [2828,2830,2832,2838,2884,2886,2888,2894]
def jumpWord (e : Bool) :=
  if e then fill (64*rate) - (20*rate <<< (64*44)) else fill (64*rate)

def wave (x : ℕ) := spread 7 4 0 (spread 1 7 0 x)

def parts (g : ℕ) : List (ℕ × ℕ) :=
  let h := banks g
  (120, wave h.1) ::
  (120, spread 28 5 0 h.2.1) ::
  (120, spread 28 5 0 (wave h.2.2)) ::
  (1,jumpWord (bad.contains g)) ::
  (OddCoverPrefix21.cellsOf (frame g)).map fun z =>
    (Quad.score (mark g) (frame g) z - 1,scale (frame g).b z)

def charge (t : ℕ × ℕ) := min t.1 120 * protect t.2
def due (g : ℕ) := 120*protect (lowWord g)
def rest (g : ℕ) := due g - ((parts g).map charge).sum
def check (g : ℕ) :=
  ((((1,rest g) :: parts g).map charge).sum == due g)

private def chunk (s : ℕ) := (groups17.filter (fun g => g/280 == s)).all check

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

theorem certified : groups17.all check = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have h : g < 3360 := members_lt hg
  have ht := chunks ⟨g/280,by omega⟩
  exact List.all_eq_true.mp ht g (List.mem_filter.mpr ⟨hg,beq_self_eq_true _⟩)


end
end OddCoverCorners21
#print axioms OddCoverCorners21.certified
