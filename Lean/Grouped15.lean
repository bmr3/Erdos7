import PrimePeaks15
import CompactRate15

/-! A positive tariff may be shared among any number of cofactors,
provided the sum of the fractions allocated to it does not exceed one.
The fractions are uniform over the active cells and all layers. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {d : Table n} {F : Frame} {P : LowPositions n} {K : Finset (Fin n)}
   {ρ : Type} [Fintype ρ]

theorem vertex_compact_split (D : Site F) (s a b : ℕ) (k : Fin 140)
    (W : Rule) (hk : Reps d K) (P : LowPositions n) :
    D.vertex a b d P s W k ≤
    (∑ e ∈ range (height7 d), total D s a b k (firstCost F d P W e)) +
    ∑ i ∈ K, total D s a b k (fun z u v =>
      compactAfter d W i z (ramp (groupCount d (layerMask d P F z u v) i))) := by
  rw [← total_sum,← total_sum,← total_add]
  exact sum_le_sum fun z _ => D.charge_mono s z a b k fun u _ v _ =>
    rate_le hk W z (layerMask d P F z u v)

theorem after_grouped (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (W : Rule) (hi : Function.Injective d)
    (A : Placement F d P)
    (G : ρ → Grid → Tariff) (hG : ∀ r z, Positive (G r z))
    (α : Fin n → ρ → ℝ) (hα : ∀ i ∈ K, ∀ r, 0 ≤ α i r)
    (hsum : ∀ r, ∑ i ∈ K, α i r ≤ 1)
    (hbound : ∀ i ∈ K, ∀ z ∈ F.active, ∀ x : ℝ,
      compactAfter d W i z (ramp x) ≤ ∑ r, α i r * G r z (ramp x)) :
    (∑ i ∈ K, total D s a b k (fun z u v =>
      compactAfter d W i z (ramp (groupCount d (layerMask d P F z u v) i)))) ≤
      ∑ r, (shortPeak D s U V k (G r) + slope F (G r) * edgeTail F.active.card U V) := by
  let pay (i : Fin n) (r : ρ) (z : Grid) (u v : ℕ) :=
    α i r * G r z (ramp ((A (tail7 d i)).load u v z))
  calc
    _ ≤ ∑ i ∈ K, total D s a b k (fun z u v => ∑ r, pay i r z u v) := by
      refine sum_le_sum fun i h => sum_le_sum fun z hz =>
        D.charge_mono s z a b k fun u _ v _ => ?_
      refine (hbound i h z hz _).trans (sum_le_sum fun r _ => ?_)
      exact mul_le_mul_of_nonneg_left ((hG r z).mono (group_load A hi i u v hz)) (hα i h r)
    _ = ∑ r, ∑ i ∈ K, total D s a b k (pay i r) := by
      rw [sum_comm (s:=univ) (t:=K)]
      exact sum_congr rfl fun i _ => total_sum D s a b k univ (pay i)
    _ ≤ _ := by
      refine sum_le_sum fun r _ => ?_
      have h := short_weighted_sum D s a b U V k hU hV A (G r) (hG r)
        K (tail7 d) (fun i => α i r) (fun i hi => hα i hi r) (hsum r)
        (fun i => pay i r) (fun _ _ _ _ _ _ => le_rfl)
      rw [one_mul] at h
      exact h

theorem vertex_grouped (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (W : Rule) (hk : Reps d K)
    (hi : Function.Injective d) (A : Placement F d P)
    (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad)
    (G : ρ → Grid → Tariff) (hG : ∀ r z, Positive (G r z))
    (α : Fin n → ρ → ℝ) (hα : ∀ i ∈ K, ∀ r, 0 ≤ α i r)
    (hsum : ∀ r, ∑ i ∈ K, α i r ≤ 1)
    (hbound : ∀ i ∈ K, ∀ z ∈ F.active, ∀ x : ℝ,
      compactAfter d W i z (ramp x) ≤ ∑ r, α i r * G r z (ramp x)) :
    D.vertex a b d P s W k ≤
      firstPeaks D s U V k W (A (powerTail 0)).quad (A (powerTail 1)).quad +
      ∑ r, (shortPeak D s U V k (G r) + slope F (G r) * edgeTail F.active.card U V) := by
  exact (vertex_compact_split D s a b k W hk P).trans
    (add_le_add (first_cost_peaks D s a b U V k hU hV W hi A hW)
      (after_grouped D s a b U V k hU hV W hi A G hG α hα hsum hbound))

end
end OddCoverGroups
#print axioms OddCoverGroups.vertex_compact_split
#print axioms OddCoverGroups.after_grouped
#print axioms OddCoverGroups.vertex_grouped
