import MarkPrice27
namespace FastMark27
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverReplay24 OddCoverReplay25 CommonCorner26 OddCoverSymmetry25 Finset
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16
lemma upper_ok (q : Loc) (a b c : Bool) (xs : List (Loc × ℕ)) (n : ℕ) :
    n ≤ upper q a b c xs n ∧
    ∀ p ∈ xs, fits q a b c p.1 = true → p.2 ≤ upper q a b c xs n := by
  induction xs generalizing n with
  | nil => simp [upper]
  | cons z zs ih =>
    rw [upper]
    obtain ⟨ha,hb⟩ := ih (if fits q a b c z.1 then max n z.2 else n)
    constructor
    · apply le_trans _ ha
      split <;> omega
    · intro p hp h
      rcases List.mem_cons.mp hp with rfl|ht
      · exact le_trans (show p.2 ≤ if fits q a b c p.1 then max n p.2 else n by rw [if_pos h]; omega) ha
      · exact hb p ht h

lemma join_le (k : ℕ) {f g : Bool → ℕ} (h : ∀ a, f a ≤ g a) : joinN k f ≤ join k g :=
  Nat.add_le_add (h true) (Nat.mul_le_mul_left _ (h false))

theorem cost_le (e : Entry) (q : Quad) {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    commonAt e.g (primary e.tag e.g e.key) q u v ≤ cost q.2 (cells e q) Local25.marks u v := by
  have hx : dx u = denX u := by rcases u with _|_|u <;> rfl
  have hy : dy v = denY v := by cases v <;> rfl
  unfold commonAt up coarseDen cost
  rw [hx,hy]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  unfold coarse one
  refine join_le _ (fun a => join_le _ fun b => join_le _ fun c => ?_)
  apply Finset.sup_le
  intro s hs
  obtain ⟨_,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hs
  apply (candidate_le e q hu hv s).trans
  refine (upper_ok q.2 a b c _ 0).2 (s,_) (List.mem_map.mpr ⟨s,Local25.marks_full s,rfl⟩) ?_
  cases a <;> cases b <;> cases c <;> simp [fits] at h₁ h₂ h₃ ⊢ <;> simp_all

lemma sum_eq (f : ℕ → ℕ) (n : ℕ) : sum f n = ∑ v ∈ range n, f v := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Finset.sum_range_succ]

theorem due {w : Entry × Quad} (h : verify w = true) : Due w.1 w.2 := by
  simp only [verify,decide_eq_true_eq] at h
  apply le_trans _ h
  apply Nat.add_le_add_left
  unfold secondPart total rowSum columnSum insideSum
  simp only [sum_eq]
  refine Nat.add_le_add (Nat.add_le_add (sum_le_sum fun i hi => ?_)
    (sum_le_sum fun j hj => ?_)) (sum_le_sum fun u hu => sum_le_sum fun v hv => ?_)
  · exact cost_le _ _ (by decide) (Nat.succ_lt_succ (mem_range.mp hi))
  · exact cost_le _ _ (Nat.succ_lt_succ (mem_range.mp hj)) (by decide)
  · exact cost_le _ _ (Nat.succ_lt_succ (mem_range.mp hu)) (Nat.succ_lt_succ (mem_range.mp hv))
end
end FastMark27
#print axioms FastMark27.due
