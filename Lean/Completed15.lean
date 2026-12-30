import Dynamic15
import Whole15

/-! Replace the finite loop over exponents by three terms and the
full geometric endpoint mass. These constants do not depend on any
depth bounds. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def regular (Q : Params15) :=
  ∀ q ∈ Q, 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ 0 ≤ denom q.1 (threshold q.1)

lemma regular_fixed : regular fixedQ := by
  intro q h
  simp only [fixedQ,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [denom,threshold]

def completeDP (f : ℕ → ℝ) : Params15 → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (p,c)::Q, m, s =>
    (if 2 ≤ s then blend (threshold p) m s f / denom p (threshold p) else 0) +
    whole p c m (fun e a => completeDP f Q a (min 2 (s+e)))

lemma blend_atom_nn (p m s j : ℕ) (hm : 0 < m) : 0 ≤ blend p m s (atom j) := by
  have h := blend_pos p s hm
  have he := h.linear 0 0 (fun _ => 0) (fun _ => 0)
  simp only [zero_mul,zero_add] at he
  rw [← he]
  exact h.order (fun i => by unfold atom;split <;> norm_num)

theorem complete_bounds (H j : ℕ) (Q : Params15) (hQ : regular Q) (m s : ℕ) (hm : 0 < m) :
    0 ≤ completeDP (atom j) Q m s ∧ dp H (atom j) Q m s ≤ completeDP (atom j) Q m s := by
  induction Q generalizing m s with
  | nil => simp [dp,completeDP]
  | cons q Q ih =>
    obtain ⟨p,c⟩ := q
    obtain ⟨hp,hc,hu,hd⟩ := hQ (p,c) (List.mem_cons_self ..)
    have ht : regular Q := fun r hr => hQ r (List.mem_cons_of_mem _ hr)
    let G (e a : ℕ) := completeDP (atom j) Q a (min 2 (s+e))
    have hn : ∀ e, e ≤ 2 → ∀ a, 1 ≤ a → a ≤ 16 → 0 ≤ G e a :=
      fun _ _ a ha _ => (ih ht a _ ha).1
    have hb := blend_atom_nn (threshold p) m s j hm
    rw [completeDP,dp,sum_add_distrib]
    constructor
    · refine add_nonneg ?_ (whole_nn p c m G hp hc hu hm hn)
      split
      · exact div_nonneg hb hd
      · exact le_rfl
    refine add_le_add (sum_endpoint15 p H s _ _ hp hb hd) ?_
    refine le_trans ?_ (sum_collapse_le_on p c m H G hp hc hu hm hn)
    refine sum_le_sum fun e _ => collapse_mono p c e m _ _ hp hc hu hm ?_
    exact fun a ha _ => (ih ht a _ ha).2

def completedResidual (t : Residual) :=
  let C := completeDP (atom (t.2.val+1)) fixedQ
  if t.1 then wholePos 7 7 1 (fun e m => C m e) else C 1 0

theorem dp_le_completed (t : Residual) : dpMass t ≤ completedResidual t := by
  let j := t.2.val+1
  let G (e a : ℕ) := completeDP (atom j) fixedQ a e
  have hb := complete_bounds 12 j fixedQ regular_fixed
  unfold dpMass completedResidual
  dsimp only
  split
  · refine le_trans ?_ (sum_collapse_pos_le 7 7 1 12 G (by decide) (by norm_num)
      (by norm_num) (by decide) (fun _ _ a ha _ => (hb a _ ha).1))
    refine sum_le_sum fun e _ => collapse_mono 7 7 _ 1 _ _ (by decide) (by norm_num)
      (by norm_num) (by decide) ?_
    exact fun a ha _ => (hb a _ ha).2
  · exact (hb 1 0 (by decide)).2

def completedMass : Profile15 → ℝ
  | .inl u => lastMass u.val
  | .inr t => completedResidual t

theorem mass_le_completed (r : Profile15) : profileMass r ≤ completedMass r := by
  cases r with
  | inl u => exact le_rfl
  | inr t => exact (mass_le_dp t).trans (dp_le_completed t)

end
end OddCoverSlots
#print axioms OddCoverSlots.complete_bounds
#print axioms OddCoverSlots.mass_le_completed
