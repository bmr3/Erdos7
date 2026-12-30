import FastBlend16

/-! Exact reserve in the unconditioned table at unit cell mass. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups
open scoped Classical

def rawFuel (F : Frame) (r : Places) (z : Grid) : ℕ :=
  (6 - (if r.1 = z.1 then 3 else 0)) *
    (20 - ((if r.2.1 = z.2 then 5 else 0) + (if r.2.2 = F.block z then 5 else 0)))

def reserveN (F : Frame) (r : Places) :=
  1000 * (∑ z ∈ F.active, rawFuel F r z) - 105000

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

lemma raw_fuel_eq (F : Frame) (r : Places) (z : Grid) :
    (rawFuel F r z:ℝ) = 120*((1-dx z r.1)*(1-dy F z r.2)) := by
  unfold rawFuel dx dy xInd cInd bInd
  split_ifs <;> norm_num

theorem reserve_eq (F : Frame) (W : Rule) (hm : ∀ z ∈ F.active, W.mass z = 1)
    (r : Places) : (reserveN F r:ℝ)/120000 = baseFunds F W r := by
  let D := leadingSite F r
  have h : 20/3 ≤ baseFunds F W r := D.funds_floor W hm r.1 r.2
  have hs : ((∑ z ∈ F.active, rawFuel F r z : ℕ):ℝ) =
      120 * (baseFunds F W r + 105/120) := by
    unfold baseFunds Site.funds
    rw [show (cost 0:ℝ) = 105 by norm_num [cost],sub_add_cancel,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [raw_fuel_eq,lead_dx,lead_dy,hm z hz,mul_one]
  have hle : 105000 ≤ 1000 * (∑ z ∈ F.active, rawFuel F r z) := by
    have hle' : (105000:ℝ) ≤ 1000 * ((∑ z ∈ F.active, rawFuel F r z : ℕ):ℝ) := by
      linarith only [h,hs]
    exact_mod_cast hle'
  rw [reserveN,Nat.cast_sub hle,Nat.cast_mul,hs]
  norm_num
  ring

theorem prior_of_costs (F : Frame) (v : Places) (j : Quad) (W : Rule)
    (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hm : ∀ z ∈ F.active, W.mass z = 1)
    (C : Places → ℕ)
    (hc : ∀ r, basePrior F 12 9 W j r ≤ (C r:ℝ)/1000000000)
    (h : ∀ w, fastCheck v w C (reserveN F) = true) :
    Prior15 F v j :=
  prior_of_fast F v j W hw hm C (reserveN F) hc (fun r => (reserve_eq F W hm r).le) h

end
end OddCoverCoarse
#print axioms OddCoverCoarse.reserve_eq
#print axioms OddCoverCoarse.prior_of_costs
