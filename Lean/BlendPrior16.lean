import BlendOps16

/-! The base table has only 140 vertices per observed code. It is
evaluated at a site whose three distinguished axes coincide with the
vertex, so that the stage-zero deletions are simply half the row
indicator and one quarter of the sum of column and block indicators. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F : Frame} (D : Site F) (w : Places)

def baseFunds (F : Frame) (W : Rule) (r : Places) :=
  (leadingSite F r).funds 0 W r.1 r.2

def basePrice (F : Frame) (L : Grid → Tariff) (r : Places) (u v : ℕ) :=
  (leadingSite F r).shortPrice 0 (vertexCode r) (fun z x => L z (ramp x)) u v

def baseShort (F : Frame) (U V : ℕ) (L : Grid → Tariff) (q : Quad) (r : Places) :=
  ∑ u ∈ range U, ∑ v ∈ range V, F.coarse (basePrice F L r u v) q u v

def basePeak (F : Frame) (U V : ℕ) (L : Grid → Tariff) (r : Places) :=
  univ.sup' (univ_nonempty : (univ : Finset Quad).Nonempty) fun q => baseShort F U V L q r

def basePrior (F : Frame) (U V : ℕ) (W : Rule) (j : Quad) (r : Places) :=
  let T := firstTariff W
  6/7 * baseShort F U V T j r + 1/7 * basePeak F U V T r +
    slope F T * edgeTail F.active.card U V +
      ∑ a : Profile15, (basePeak F U V (fullPrice W a) r +
        slope F (fullPrice W a) * edgeTail F.active.card U V)

lemma lead_dx (F : Frame) (r : Places) (z : Grid) :
    (leadingSite F r).vx 0 z r.1 = dx z r.1 := by
  rw [vx_aff]
  simp only [leadingSite]
  ring

lemma lead_dy (F : Frame) (r : Places) (z : Grid) :
    (leadingSite F r).vy 0 z r.2 = dy F z r.2 := by
  rw [vy_aff]
  simp only [leadingSite,Prod.mk.eta]
  ring

theorem blend_funds (W : Rule) :
    D.funds 0 W w.1 w.2 = avg D w (baseFunds F W) := by
  change _ = avg D w (fun r => baseFunds F W r)
  unfold baseFunds Site.funds
  rw [avg_sub,avg_const,avg_sum D w F.active
    (fun r z => (1-(leadingSite F r).vx 0 z r.1)*(1-(leadingSite F r).vy 0 z r.2)*W.mass z)]
  refine congrArg₂ (· - ·) (sum_congr rfl fun z _ => ?_) rfl
  simp only [lead_dx,lead_dy]
  rw [avg_mul']
  exact congrArg (· * W.mass z) (blend_site D w z (fun x => 1-x) (fun x => 1-x)
    1 (-1) 1 (-1) (by intros;ring) (by intros;ring))

theorem blend_price (L : Grid → Tariff) (u v : ℕ) (z : Grid) (x : ℝ) :
    D.shortPrice 0 (vertexCode w) (fun y b => L y (ramp b)) u v z x =
    avg D w (fun r => basePrice F L r u v z x) := by
  simp only [basePrice,Site.shortPrice,Equiv.symm_apply_apply,lead_dx,lead_dy]
  rw [avg_mul',blend_layer]

theorem blend_short (U V : ℕ) (L : Grid → Tariff) (q : Quad) :
    short D 0 U V (vertexCode w) L q ≤ avg D w (baseShort F U V L q) := by
  refine (min_le_left _ _).trans ?_
  refine avg_sum_le D w (range U) _
    (fun r u => ∑ v ∈ range V, F.coarse (basePrice F L r u v) q u v) (fun u _ => ?_)
  refine avg_sum_le D w (range V) _ (fun r v => F.coarse (basePrice F L r u v) q u v)
    (fun v _ => ?_)
  exact coarse_le D w (g := fun r => basePrice F L r u v)
    (fun z _ x => blend_price D w L u v z x) q u v

theorem blend_peak (U V : ℕ) (L : Grid → Tariff) :
    shortPeak D 0 U V (vertexCode w) L ≤ avg D w (basePeak F U V L) :=
  avg_sup D w univ univ_nonempty _ (fun r q => baseShort F U V L q r) fun q _ =>
    blend_short D w U V L q

theorem blend_prior (U V : ℕ) (W : Rule) (j : Quad) :
    priorCost D 0 U V W j (vertexCode w) ≤ avg D w (basePrior F U V W j) := by
  change _ ≤ avg D w (fun r => basePrior F U V W j r)
  simp only [priorCost,basePrior]
  rw [avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_const]
  refine add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (blend_short D w U V _ j) (by norm_num))
    (mul_le_mul_of_nonneg_left (blend_peak D w U V _) (by norm_num))) le_rfl) ?_
  refine avg_sum_le D w univ _
    (fun r a => basePeak F U V (fullPrice W a) r +
      slope F (fullPrice W a) * edgeTail F.active.card U V) ?_
  intro a _
  rw [avg_add,avg_const]
  exact add_le_add (blend_peak D w U V _) le_rfl

end
end OddCoverCoarse
#print axioms OddCoverCoarse.blend_funds
#print axioms OddCoverCoarse.blend_prior
