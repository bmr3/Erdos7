import PartitionData16

/-! Every hard and middle key belongs to the representative lists.
The separator is only needed to prove disjointness. -/
namespace OddCoverShape
open Finset OddCoverReserve
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false

def serial16 (x : Id16) := (x.1 * 280 + x.2.1) * 140 + x.2.2

def sorted16 (lo : ℕ) : List Id16 → Bool
  | [] => true
  | x::xs => decide (lo ≤ serial16 x) && sorted16 (serial16 x + 1) xs

lemma sorted16_ok {lo : ℕ} {xs : List Id16} (h : sorted16 lo xs = true) :
    (∀ x ∈ xs, lo ≤ serial16 x) ∧ xs.Nodup := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    simp only [sorted16,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ht,hn⟩ := ih h.2
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h.1
      · exact h.1.trans (Nat.le_of_lt (ht y hy))
    · exact List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl _) (ht x hx),hn⟩

theorem middle_sorted16 : sorted16 0 middleList16 = true := by decide +kernel
theorem middle_length16 : middleList16.length = 209 := by decide +kernel
theorem middle_checked16 :
    middleList16.all (fun x => eligible16 x && separator16 x) = true := by decide +kernel

theorem hard_checked16 :
    hardKeys.all (fun x => eligible16 x && !separator16 x) = true := by decide +kernel

end OddCoverShape
#print axioms OddCoverShape.middle_checked16
#print axioms OddCoverShape.hard_checked16
