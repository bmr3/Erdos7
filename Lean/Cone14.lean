import Cell14
import Offset13

namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n a b : ℕ} {d t : Table n} {F : Frame}

def Dom (R : Region F d t a b) (s : ℕ) (z : Grid)
    (f : Point → ℝ) (g : ℕ → ℕ → ℝ) :=
  R.cellCost s z f ≤ ∑ k, R.coeff k * layerCharge R.toSite s z a b g k

def mask (M : Finset (Fin n)) (w : Fin n → ℝ) (i : Fin n) := if i ∈ M then w i else 0

def possible (d t : Table n) (F : Frame) (z : Grid) (i : Fin n) :=
  ∃ x y, x % 9 = F.row z.1 ∧ y % 5 = F.col z.2 ∧ Anchor d t x y i

def nestedWeights (d t : Table n) (F : Frame) (z : Grid) (u v : ℕ) (i : Fin n) : ℝ :=
  if possible d t F z i ∧ d i 0 - 2 ≤ u ∧ d i 1 - 1 ≤ v then 1 else 0

theorem nested_binary (d t : Table n) (F : Frame) (z : Grid) (u v : ℕ) (i : Fin n) :
    nestedWeights d t F z u v i = 0 ∨ nestedWeights d t F z u v i = 1 := by
  unfold nestedWeights
  split <;> simp

theorem anchor_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ) {z : Grid} (hz : z ∈ F.active)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (S : Finset (Fin n)) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    Dom R s z (fun p => f (∑ i ∈ S, weights d t p.1 p.2 i))
      (fun u v => f (∑ i ∈ S, nestedWeights d t F z u v i)) := by
  let w := fun i => if possible d t F z i then (1:ℝ) else 0
  have hw : ∀ i ∈ S, 0 ≤ w i := fun i _ => by unfold w;split <;> norm_num
  have H := R.cell_bound ha s hz S w (fun i _ => hd i) (fun i _ => he i) hw hf hmono
  have h1 : R.cellCost s z (fun p => f (∑ i ∈ S, weights d t p.1 p.2 i)) =
      R.cellCost s z (fun p => f (loadAt S w (Anchor d t p.1 p.2))) := by
    refine sum_congr rfl fun p hp => ?_
    refine congrArg (fun h => R.weight s z * f h) ?_
    refine sum_congr rfl fun i _ => ?_
    by_cases h : Anchor d t p.1 p.2 i
    · have hh : possible d t F z i := ⟨p.1,p.2,(mem_filter.mp (mem_product.mp hp).1).2.1,
        (mem_filter.mp (mem_product.mp hp).2).2.1,h⟩
      simp [weights,w,h,hh]
    · simp [weights,h]
  have h2 : (fun u v => f (∑ i ∈ S, nestedWeights d t F z u v i)) =
      (fun u v => f (layerLoad d S w u v)) := by
    funext u v
    apply congrArg f
    refine sum_congr rfl fun i _ => ?_
    by_cases h : possible d t F z i <;> simp [nestedWeights,w,h]
  unfold Dom
  rw [h1,h2]
  exact H

end
end OddCoverShape
#print axioms OddCoverShape.anchor_dom
