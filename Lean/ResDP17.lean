import Completed15
import ResRule17

/-! There are 16 product states and three exponent states per layer.
A packed word proposes all 48 numerators with a common denominator.
Checks compare each proposal by cross multiplication to one recurrence
step from an already verified suffix. -/
namespace OddCoverResidual
open Finset OddCoverSlots OddCoverGroups OddCoverAnalytic OddCoverSplit
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

lemma through_ok {f : ℕ → Bool} {n : ℕ} (h : through f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · exact he.symm ▸ h.1
    · exact ih h.2 _ hl

def Good (i : ℕ) (Q : Params15) (z : Layer) : Prop :=
  ∀ m s, 1 ≤ m → m ≤ 16 → s ≤ 2 → val (read z m s) = completeDP (atom i) Q m s

theorem start (i : ℕ) : Good i [] empty := by
  intro m s _ _ _
  simp [val,read,empty,completeDP]

theorem move (p : ℕ) (c : Fr) (i : ℕ) (z y : Layer) {Q : Params15}
    (hp : 1 + threshold p ≤ p) (hz : Good i Q z) (hcheck : check p c i z y = true) :
    Good i ((p,val c)::Q) y := by
  intro m s hm hu hs
  have h := through_ok (through_ok hcheck s (by omega)) (m-1) (by omega)
  rw [Nat.sub_add_cancel hm] at h
  have hp' : 1 ≤ p := by omega
  rw [same_val h,step,show lim p = threshold p from rfl,val_add,completeDP]
  refine congrArg₂ (· + ·) ?_ ?_
  · split
    · rw [val_quo,mix_eq,Nat.cast_sub (by omega : threshold p ≤ p-1),
        Nat.cast_sub hp',Nat.cast_one,denom]
    · simp
  · exact joint_eq p c 0 m _ (fun e a => completeDP (atom i) Q a (min 2 (s+e))) hp' hm
      (fun _ _ _ ha hb => hz _ _ ha hb (min_le_left _ _))

noncomputable def basis (q : ℕ × ℕ) : ℝ := (q.1:ℝ) / (q.2+1:ℕ)

lemma final_eq (t : Residual) (z : Layer) (q : ℕ × ℕ)
    (h : Good (t.2.val+1) fixedQ z)
    (hc : same (finalCost t.1 z) (target q) = true) :
    completedResidual t = basis q := by
  have htarget : val (target q) = basis q := by
    simp only [val,target,basis,Int.cast_natCast]
  rw [← htarget,← same_val hc]
  simp only [completedResidual,finalCost]
  split
  · have he := joint_eq 7 (num 7) 1 1 (fun e m => read z m e)
      (fun e m => completeDP (atom (t.2.val+1)) fixedQ m e) (by decide) (by decide)
      (fun e hs m hm hu => h m e hm hu hs)
    simpa only [val_num,Nat.cast_ofNat,wholePos] using he.symm
  · exact (h 1 0 le_rfl (by decide) (by decide)).symm

end OddCoverResidual
#print axioms OddCoverResidual.move
#print axioms OddCoverResidual.final_eq
