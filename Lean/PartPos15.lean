import Strata15
import LastDigit15
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverTriple OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

lemma charge_pos (v : Tail7) (m s : ℕ) (hm : 0 < m) (hu : m ≤ 16) :
    Positive (charge (tailDigits v) m s) := by
  let d := singletonTable v
  have hc : ∀ r ∈ rest d, Correct r (threshold r.p) :=
    correct_later7 d 0 (knob_le 0) 0 0
  have hs := future_pos 0 (grow_caps 15 (rest d) hc) hm (fun _ => s) univ
  have he : future 0 ((rest d).map (grow 15)) m (fun _ => s) univ =
      charge (tailDigits v) m s := by
    funext f
    rw [future_compact 15 le_rfl _ _ hm _ _ s Iff.rfl,if_pos (mem_univ _),
      min_eq_right hu,compactFuture_eq]
    rfl
  exact he ▸ hs

lemma part_pos (v : Tail7) (a : Bool) : Positive (part v a) := by
  change Positive (fun f => part v a f)
  cases a
  · by_cases hv : v 0 = 0
    · simp only [part,Bool.false_eq_true,if_false,if_pos hv]
      exact charge_pos v 1 _ (by decide) (by decide)
    · simp only [part,Bool.false_eq_true,if_false,if_neg hv]
      exact Positive.zero
  · simp only [part,if_true,collapse,one_mul,Nat.div_one]
    refine Positive.add (Positive.sum _ fun j hj => Positive.smul ?_ (charge_pos v _ _ (by omega) ?_))
      (Positive.smul ?_ (charge_pos v 16 _ (by decide) le_rfl))
    · simp only [density15,if_neg (show j ≠ 0 by have := mem_Ico.mp hj;omega)]
      norm_num
      positivity
    · have := mem_Ico.mp hj
      omega
    · unfold survival
      split <;> positivity

def atom (j i : ℕ) : ℝ := if j = i then 1 else 0

lemma part_atom_nn (v : Tail7) (a : Bool) (j : ℕ) : 0 ≤ part v a (atom j) := by
  have h := part_pos v a
  have he := h.linear 0 0 (fun _ => 0) (fun _ => 0)
  simp only [zero_mul,zero_add] at he
  rw [← he]
  exact h.order (fun i => by unfold atom;split <;> norm_num)

end
end OddCoverSlots
#print axioms OddCoverSlots.part_atom_nn
