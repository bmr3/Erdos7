import Peaks16
import Primary15

/-! Transport of the short sums and slopes, without an assumption on the
choice of weights. An unused cut can be changed by the receiving site. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverGroups OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F : Frame} (T : Reorder F) {D : Site F} {E : Site F.standard} {s : ℕ}
    {L L' : Grid → Tariff}

lemma Reorder.short16 (hs : SameSite s (T.push D) E) (U V : ℕ)
    (i : Row) (c : Col) (t : Block)
    (hL : ∀ z : Grid, L' (T.grid z) = L z) (q : Quad) :
    short D s U V (vertexCode (i,c,t)) L q =
    short E s U V (vertexCode (T.rows i,T.cols c,T.blocks t)) L' (T.q16 q) := by
  let p := D.shortPrice s (vertexCode (i,c,t)) (fun z x => L z (ramp x))
  let p' := E.shortPrice s (vertexCode (T.rows i,T.cols c,T.blocks t)) (fun z x => L' z (ramp x))
  have he (u v : ℕ) (z : Grid) (hz : z ∈ F.active) : p' u v (T.grid z) = p u v z := by
    funext x
    simp only [p,p',Site.shortPrice,Equiv.symm_apply_apply,← hs.vx,← hs.vy,
      T.vx,T.vy D s z hz,hL]
  unfold short Site.shortBound
  refine congrArg₂ min ?_ ?_
  · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => T.coarse16 (he u v) q u v
  · refine sup_reorder16 T.grid T.active fun z hz => ?_
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => T.refined16 (he u v) q u v z hz

lemma Reorder.peak16 (hs : SameSite s (T.push D) E) (U V : ℕ)
    (i : Row) (c : Col) (t : Block)
    (hL : ∀ z : Grid, L' (T.grid z) = L z) :
    shortPeak D s U V (vertexCode (i,c,t)) L =
      shortPeak E s U V (vertexCode (T.rows i,T.cols c,T.blocks t)) L' := by
  exact sup_reorder16 T.q16 (fun _ => by simp) fun q _ => T.short16 hs U V i c t hL q

lemma Reorder.slope16 (hL : ∀ z : Grid, L' (T.grid z) = L z) :
    slope F L = slope F.standard L' := by
  refine sup_reorder16 T.grid T.active fun z _ => ?_
  rw [hL]

lemma Reorder.first16 (W : Rule) (z : Grid) :
    firstTariff W (T.grid z) = firstTariff (T.pull W) z := rfl

lemma Reorder.price16 (W : Rule) (r : Profile15) (z : Grid) :
    fullPrice W r (T.grid z) = fullPrice (T.pull W) r z := by
  cases r <;> rfl

theorem Reorder.full16 (hs : SameSite s (T.push D) E) (U V : ℕ) (W : Rule) (j l : Quad)
    (i : Row) (c : Col) (t : Block) :
    fullCost D s U V (T.pull W) j l (vertexCode (i,c,t)) =
      fullCost E s U V W (T.q16 j) (T.q16 l) (vertexCode (T.rows i,T.cols c,T.blocks t)) := by
  simp only [fullCost,firstPeaks,T.short16 hs U V i c t (T.first16 W),
    T.peak16 hs U V i c t (T.first16 W),T.slope16 (T.first16 W),
    T.peak16 hs U V i c t (T.price16 W _),T.slope16 (T.price16 W _)]
  rfl

theorem Reorder.priorCost16 (hs : SameSite s (T.push D) E) (U V : ℕ) (W : Rule) (j : Quad)
    (i : Row) (c : Col) (t : Block) :
    priorCost D s U V (T.pull W) j (vertexCode (i,c,t)) =
      priorCost E s U V W (T.q16 j) (vertexCode (T.rows i,T.cols c,T.blocks t)) := by
  simp only [priorCost,T.short16 hs U V i c t (T.first16 W),
    T.peak16 hs U V i c t (T.first16 W),T.slope16 (T.first16 W),
    T.peak16 hs U V i c t (T.price16 W _),T.slope16 (T.price16 W _)]
  rfl

end
end OddCoverShape
#print axioms OddCoverShape.Reorder.full16
#print axioms OddCoverShape.Reorder.priorCost16
