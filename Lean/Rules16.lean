import RestRates16
import Spatial16

/-! Concrete choices of rules. The early summaries prescribe whether to
use the 7-score. Later direct rows allow all three knobs, with integer
weights summing to at most 1000 per cell. -/
namespace OddCoverSummary
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverInteger OddCoverSecondary OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def totalW (w : Weights16) (z : Grid) := ∑ k, w z k
def smallW (w : Weights16) := ∀ z, totalW w z ≤ 1000
def mainW : Weights16 := fun _ k => if k = 1 then 1000 else 0

lemma main_total (z : Grid) : totalW mainW z = 1000 := by simp [totalW,mainW]
lemma main_small : smallW mainW := fun z => (main_total z).le

def basicRule (F : Frame) (j : Quad) (b : ℕ) (w : Weights16) (h : smallW w) : Rule where
  w z k := (w z k:ℝ) / 1000
  nn z k := by positivity
  le z := by
    rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 1000),one_mul,← Nat.cast_sum]
    exact_mod_cast h z
  x z := if b = 0 then 0 else ⟨j.score F z,Nat.lt_succ_of_le (j.score_le F z)⟩
  y _ := 0

lemma basic_obs (F : Frame) (j : Quad) (b : ℕ) (w : Weights16) (h : smallW w) (z : Grid) :
    ((basicRule F j b w h).x z).val ≤ j.score F z ∧ ((basicRule F j b w h).y z).val = 0 := by
  simp only [basicRule]
  split <;> simp

lemma basic_weighs (F : Frame) (j : Quad) (b : ℕ) (w : Weights16) (h : smallW w) :
    Weighs F (basicRule F j b w h) (totalW w) := by
  intro z _
  simp only [Rule.mass,basicRule,← sum_div,totalW,Nat.cast_sum]

lemma basic_match (F : Frame) (j : Quad) (b : ℕ) (w : Weights16) (h : smallW w) :
    WeightMatch F (basicRule F j b w h) w := fun _ _ _ => rfl

def leafW (e : Entry) : Weights16 := fun z k => e.w (F16.idx z) k.val

lemma leaf_match {D : Site F16} {e : Entry} {u : ℕ} {r : Record}
    (hm : D.Matches r.stage e) (hv : OddCoverReserve.Valid e u) (q p : Quad) :
    WeightMatch F16 (selector16 r hm hv q p) (leafW e) := by
  intro z hz k
  change (if z ∈ F16.active then (e.w (F16.idx z) k.val:ℝ)/1000 else 0) = _
  rw [if_pos hz]
  rfl

end
end OddCoverSummary
#print axioms OddCoverSummary.main_total
#print axioms OddCoverSummary.leaf_match
