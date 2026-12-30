import ShortPeaks15

/-! The first axis has one common positive tariff. Its first two powers
keep the observed codes. All subsequent powers share a single maximum
with coefficient 1/49. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverTriple
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {d : Table n} {F : Frame} {P : LowPositions n} {K : Finset (Fin n)}
   {w : Tail7}

lemma Positive.applied_nn {L : Tariff} (h : Positive L) (x : ℝ) : 0 ≤ L (ramp x) := by
  have hb : L (fun _ => 0) ≤ L (ramp x) := h.order fun i => le_max_right _ _
  simpa only [h.const_apply 0,mul_zero] using hb

lemma short_peak_nn (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (A : Placement F d P)
    (T : Grid → Tariff) (hT : ∀ z, Positive (T z)) :
    0 ≤ shortPeak D s U V k T + slope F T * edgeTail F.active.card U V := by
  have h := short_upper D s a b U V k hU hV (A (powerTail 0)) T hT
    (fun _ _ _ => 0) (fun z _ _ _ => (hT z).applied_nn _)
  simp only [total,layerCharge,mul_zero,sum_const_zero] at h
  exact h.trans (add_le_add (le_sup' _ (mem_univ _)) le_rfl)

lemma short_weighted (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (A : CofactorMarks F d (liftLow P) w)
    (T : Grid → Tariff) (hT : ∀ z, Positive (T z))
    {r : ℝ} (hr : 0 ≤ r) (g : Grid → ℕ → ℕ → ℝ)
    (hg : ∀ z ∈ F.active, ∀ u v, g z u v ≤ r * T z (ramp (A.load u v z))) :
    total D s a b k g ≤
      r * (short D s U V k T A.quad + slope F T * edgeTail F.active.card U V) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (A.spatial_cut D s a b U V k hU hV (fun z _ => (hT z).convex)
      (slope_nn F T hT) (ramp_le_slope F T hT)) hr)
  simp only [total,layerCharge,mul_sum]
  refine sum_le_sum fun z hz => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rw [mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (hg z hz u v) (D.pair_nn _ _ _ _ _ _ _)

theorem short_weighted_sum {ι : Type} (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (A : Placement F d P)
    (T : Grid → Tariff) (hT : ∀ z, Positive (T z))
    (I : Finset ι) (t : ι → Tail7) (r : ι → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i)
    {m : ℝ} (hm : ∑ i ∈ I, r i ≤ m) (g : ι → Grid → ℕ → ℕ → ℝ)
    (hg : ∀ i ∈ I, ∀ z ∈ F.active, ∀ u v,
      g i z u v ≤ r i * T z (ramp ((A (t i)).load u v z))) :
    (∑ i ∈ I, total D s a b k (g i)) ≤
      m * (shortPeak D s U V k T + slope F T * edgeTail F.active.card U V) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (short_peak_nn D s a b U V k hU hV A T hT))
  rw [sum_mul]
  refine sum_le_sum fun i hi => (short_weighted D s a b U V k hU hV (A (t i)) T hT
    (hr i hi) (g i) (hg i hi)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (le_sup' _ (mem_univ _)) le_rfl) (hr i hi)

def firstTariff (W : Rule) (z : Grid) (f : ℕ → ℝ) :=
  ∑ k, mix W z k * (f (k.val+1) / (6-knob k))

lemma first_pos (W : Rule) (z : Grid) : Positive (firstTariff W z) := by
  change Positive (fun f => firstTariff W z f)
  unfold firstTariff
  refine positive_sum _ fun k _ => Positive.smul (mix_nn W z k) (Positive.div ?_ (Positive.eval _))
  linarith [knob_le k]

lemma before_eq (W : Rule) (e : ℕ) (z : Grid) (f : ℕ → ℝ) :
    before W e z f = geom7 e * firstTariff W z f := by
  rw [before,firstTariff,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def firstPeaks (D : Site F) (s U V : ℕ) (k : Fin 140) (W : Rule) (j l : Quad) :=
  let T := firstTariff W
  6/7 * short D s U V k T j + 6/49 * short D s U V k T l +
    1/49 * shortPeak D s U V k T + slope F T * edgeTail F.active.card U V

def firstCost (F : Frame) (d : Table n) (P : LowPositions n) (W : Rule)
    (e : ℕ) (z : Grid) (u v : ℕ) :=
  before W e z (ramp (completed7 d (layerMask d P F z u v) (W.x z).val (W.y z).val e))

private theorem geom_rest (N : ℕ) : ∑ e ∈ range N, geom7 (2+e) ≤ 1/49 := by
  have h := geom7_mass (2+N)
  rw [sum_range_add,geom7_mass] at h
  linarith [show 0 ≤ 1/(7:ℝ)^(2+N) by positivity]

theorem first_cost_peaks (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (W : Rule) (hi : Function.Injective d)
    (A : Placement F d P) (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) :
    (∑ e ∈ range (height7 d), total D s a b k (firstCost F d P W e)) ≤
      firstPeaks D s U V k W (A (powerTail 0)).quad (A (powerTail 1)).quad := by
  have hg (e : ℕ) (z : Grid) (hz : z ∈ F.active) (u v : ℕ) :
      firstCost F d P W e z u v ≤
        geom7 e * firstTariff W z (ramp ((A (powerTail e)).load u v z)) := by
    rw [firstCost,before_eq]
    exact mul_le_mul_of_nonneg_left
      ((first_pos W z).mono (first_load A hi W hW e u v hz)) (by unfold geom7; positivity)
  have he (e : ℕ) := short_weighted D s a b U V k hU hV (A (powerTail e))
    (firstTariff W) (first_pos W) (r:=geom7 e) (by unfold geom7; positivity)
    (firstCost F d P W e) (hg e)
  rw [height7,Nat.add_comm,sum_range_add,sum_range_succ,sum_range_one]
  refine (add_le_add (add_le_add (he 0) (he 1)) (short_weighted_sum D s a b U V k hU hV A
    (firstTariff W) (first_pos W) _ (fun e => powerTail (2+e)) (fun e => geom7 (2+e))
    (fun _ _ => by unfold geom7; positivity) (geom_rest _)
    (fun e => firstCost F d P W (2+e)) (fun e _ => hg (2+e)))).trans_eq ?_
  unfold firstPeaks geom7
  ring

theorem vertex_first_peaks (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (W : Rule) (hk : Reps d K)
    (hi : Function.Injective d) (A : Placement F d P)
    (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) :
    D.vertex a b d P s W k ≤
      firstPeaks D s U V k W (A (powerTail 0)).quad (A (powerTail 1)).quad +
      ∑ i ∈ K, (shortPeak D s U V k (after d W i) +
        slope F (after d W i) * edgeTail F.active.card U V) := by
  rw [vertex_split D s a b k W hk P]
  refine add_le_add (first_cost_peaks D s a b U V k hU hV W hi A hW) (sum_le_sum fun i _ => ?_)
  refine (short_by_cofactor D s a b U V k hU hV (A (tail7 d i))
    (after d W i) (after_pos d W i)
    (fun z u v => groupCount d (layerMask d P F z u v) i)
    (fun _ hz u v => group_load A hi i u v hz)).trans ?_
  exact add_le_add (le_sup' _ (mem_univ _)) le_rfl

end
end OddCoverGroups
#print axioms OddCoverGroups.short_weighted_sum
#print axioms OddCoverGroups.vertex_first_peaks
