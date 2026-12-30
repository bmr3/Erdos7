import BlendPrior16

/-! A base certificate can be reused for every initial vertex paid by
its 140 weighted comparisons. Integer comparisons use upper costs at
precision 10⁻⁹ and lower reserves scaled by 120000. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {F : Frame}

theorem prior_of_blend (F : Frame) (v : Places) (j : Quad) (W : Rule)
    (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hb : ∀ w : Places,
      20/3 ≤ avg (leadingSite F v) w (baseFunds F W) ∧
      avg (leadingSite F v) w (basePrior F 12 9 W j) ≤
        (49999999/50000000)*avg (leadingSite F v) w (baseFunds F W)) :
    Prior15 F v j := by
  refine ⟨W,hw,?_⟩
  intro i c t
  have h := hb (i,c,t)
  rw [← blend_funds] at h
  exact ⟨h.1,(blend_prior _ (i,c,t) _ _ _ _).trans h.2⟩

def multiplicity {ι : Type} (t : ℕ) (a b i : ι) :=
  (if a = i then t else 0) + (if b = i then 1 else 0)

def blendNum (v w r : Places) :=
  multiplicity 2 v.1 w.1 r.1 * multiplicity 4 v.2.1 w.2.1 r.2.1 *
    multiplicity 4 v.2.2 w.2.2 r.2.2

def blendSum (v w : Places) (X : Places → ℕ) :=
  ∑ r, blendNum v w r * X r

lemma weight_num (F : Frame) (v w r : Places) :
    weight (leadingSite F v) w r = (blendNum v w r:ℝ)/75 := by
  simp only [weight,leadingSite,line,ylaw,blendNum,multiplicity,Nat.cast_mul,
    Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring_nf

lemma avg_nat (F : Frame) (v w : Places) (X : Places → ℕ) (d : ℝ) :
    avg (leadingSite F v) w (fun r => (X r:ℝ) / d) = (blendSum v w X:ℝ) / (75*d) := by
  simp only [avg,weight_num,blendSum,Nat.cast_sum,Nat.cast_mul,sum_div]
  exact sum_congr rfl fun _ _ => div_mul_div_comm _ _ _ _

def baseCheck (v w : Places) (C R : Places → ℕ) : Prop :=
  50000000 * 120000 * blendSum v w C ≤ 49999999 * 1000000000 * blendSum v w R

lemma avg_test (F : Frame) (v w : Places) (C R : Places → ℕ)
    (h : baseCheck v w C R) :
    avg (leadingSite F v) w (fun r => (C r:ℝ)/1000000000) ≤
      (49999999/50000000) * avg (leadingSite F v) w (fun r => (R r:ℝ)/120000) := by
  rw [avg_nat,avg_nat]
  unfold baseCheck at h
  have ht : (50000000:ℝ) * 120000 * blendSum v w C ≤
      49999999 * 1000000000 * blendSum v w R := by exact_mod_cast h
  linarith only [ht]

theorem prior_of_base_check (F : Frame) (v : Places) (j : Quad) (W : Rule)
    (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hm : ∀ z ∈ F.active, W.mass z = 1)
    (C R : Places → ℕ)
    (hc : ∀ r, basePrior F 12 9 W j r ≤ (C r:ℝ)/1000000000)
    (hr : ∀ r, (R r:ℝ)/120000 ≤ baseFunds F W r)
    (h : ∀ w, baseCheck v w C R) :
    Prior15 F v j := by
  refine prior_of_blend F v j W hw fun w => ?_
  refine ⟨?_,(avg_mono _ _ hc).trans ((avg_test _ _ _ _ _ (h w)).trans
    (mul_le_mul_of_nonneg_left (avg_mono _ _ hr) (by norm_num)))⟩
  rw [← blend_funds]
  exact (leadingSite F v).funds_floor _ hm _ _

end
end OddCoverCoarse
#print axioms OddCoverCoarse.prior_of_blend
#print axioms OddCoverCoarse.prior_of_base_check
