import Stage13

/-!
# From the actual seven-prime continuation to the fractional cofactor table

The finite prefix laws retain their last atom. The cost at every state
is evaluated by the separate hinges with a constant excess, at the given
heights. Slot 0 always corresponds to the pure power. This file does
not yet collect the state sums into the 41 common spatial price rows.
-/
namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverIntegral OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*}

def threshold (p : ℕ) : ℕ :=
  if p = 11 then 4 else if p = 13 then 4 else if p = 17 then 6 else
  if p = 19 then 8 else if p = 23 then 12 else 16

def extend (q : Axis ι) (j : ℕ) (b : ι → ℕ) (i : ι) :=
  b i * (j+1) + q.d i

lemma extend_admissible (q : Axis ι) (j : ℕ) {M : ℕ} {b : ι → ℕ} {w : ι → ℝ}
    (h : Admissible M b w) :
    Admissible (M*(j+1)) (extend q j b) (q.accept j w) := by
  intro i
  by_cases hd : q.d i ≤ j
  · rw [Axis.accept, if_pos hd]
    rcases h i with he | ⟨he,hb⟩
    · exact Or.inl he
    · refine Or.inr ⟨he, ?_⟩
      unfold extend
      have h1 := Nat.mul_le_mul_right (j+1) hb
      rw [Nat.succ_mul] at h1
      omega
  · exact Or.inl (if_neg hd)

def separate (S : Finset ι) :
    List (Axis ι) → ℕ → (ι → ℕ) → (ι → ℝ) → ℝ
  | [], _, _, _ => 0
  | q::qs, M, b, w =>
      stage q (endpoints q qs S) (threshold q.p) M b w +
      ∑ j ∈ q.levels, q.law 1 j *
        separate S qs (M*(j+1)) (extend q j b) (q.accept j w)

theorem charge_le_separate (S : Finset ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    {M : ℕ} {b : ι → ℕ} {w : ι → ℝ} (hm : 0 < M)
    (hw : Admissible M b w) : charge S qs w ≤ separate S qs M b w := by
  induction qs generalizing M b w with
  | nil => simp [charge, separate]
  | cons q qs ih =>
    rw [charge, separate]
    refine add_le_add (loss_le_stage q _ hw hm (fun i hi => (mem_filter.mp hi).2.1)
      (caps q (List.mem_cons_self ..))) ?_
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (q.law_nonneg q.total j hj)
    exact ih (fun r hr => caps r (List.mem_cons_of_mem _ hr)) (Nat.mul_pos hm (Nat.succ_pos _))
      (extend_admissible _ _ hw)

variable {n : ℕ}

lemma correct_later7 (d : Table n) (w : Fin n → ℝ) {k : ℝ} (hk : k ≤ 3) (x y : ℝ) :
    ∀ q ∈ later7 d (padded7 d w k hk x y), Correct q (threshold q.p) := by
  intro q hq
  simp only [later7, after11, List.map_cons, List.map_nil, List.mem_cons,
     List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · change (0:ℝ) = 0 ∧ 0 < denom 11 4 ∧ (5/3:ℝ) = ((11:ℝ)-1)/denom 11 4
    norm_num [denom]
  · change (0:ℝ) = 0 ∧ 0 < denom 13 4 ∧ (3/2:ℝ) = ((13:ℝ)-1)/denom 13 4
    norm_num [denom]
  · change (0:ℝ) = 0 ∧ 0 < denom 17 6 ∧ (8/5:ℝ) = ((17:ℝ)-1)/denom 17 6
    norm_num [denom]
  · change (0:ℝ) = 0 ∧ 0 < denom 19 8 ∧ (9/5:ℝ) = ((19:ℝ)-1)/denom 19 8
    norm_num [denom]
  · change (0:ℝ) = 0 ∧ 0 < denom 23 12 ∧ (11/5:ℝ) = ((23:ℝ)-1)/denom 23 12
    norm_num [denom]
  · change (0:ℝ) = 0 ∧ 0 < denom 29 16 ∧ (7/3:ℝ) = ((29:ℝ)-1)/denom 29 16
    norm_num [denom]

def separate7 (d : Table n) (w : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  let C := padded7 d w k hk x y
  let p := (axis d 0 C 2).eraseTarget
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w x y e - k) 0)/(6-k) +
    ∑ j ∈ p.levels, ((if j = 0 then gamma7 k x y else 1) * p.law 1 j) *
      separate univ (later7 d C) (j+1) p.d (p.accept j w)

theorem explicit7_le_separate7 (d : Table n) (w : Fin n → ℝ) (hw : ∀ i, w i = 0 ∨ w i = 1)
    {k : ℝ} (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    explicit7 d w k hk x y ≤ separate7 d w k hk x y := by
  let p := (axis d 0 (padded7 d w k hk x y) 2).eraseTarget
  unfold explicit7 separate7
  dsimp only
  refine add_le_add le_rfl (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ ?_)
  · apply charge_le_separate _ _ (correct_later7 d w hk x y) (Nat.succ_pos _)
    intro i
    change p.accept j w i = 0 ∨ (p.accept j w i = 1 ∧ p.d i < j+1)
    by_cases hi : p.d i ≤ j
    · rw [Axis.accept, if_pos hi]
      exact (hw i).imp_right fun h => ⟨h, Nat.lt_succ_of_le hi⟩
    · exact Or.inl (if_neg hi)
  · apply mul_nonneg _ (p.law_nonneg p.total j hj)
    split
    · exact (gamma7_bounds hk hx hy).1
    · exact zero_le_one

def separatedBill (m : Mix) (d t : Table n) (z : Point) :=
  if free d t z.1 z.2 then
    ∑ i, m.wt z i * net (separate7 d (weights d t z.1 z.2)
      (knob i) (knob_le i) (m.x z) (m.y z)) (m.off i)
  else 0

theorem bill_le_separated (m : Mix) (d t : Table n) (z : Point) :
    m.bill d t z ≤ separatedBill m d t z := by
  unfold Mix.bill separatedBill
  split
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (m.hw z i)
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr (m.ho i)).le
    apply sub_le_sub _ le_rfl
    refine explicit7_le_separate7 d _ ?_ (knob_le i) (m.hx z) (m.hy z)
    intro j
    unfold weights
    split <;> simp
  · exact le_rfl

theorem plane_separated (a b s : ℕ) (U : Finset Point) (m : Mix)
    {d t : Table n} (hi : Function.Injective d) (H : AllWords d t)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U) :
    (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8 <
      ∑ z ∈ U, separatedBill m d t z :=
  (plane_bound a b s U m hi H ha hb h).trans_le
    (sum_le_sum fun z _ => bill_le_separated m d t z)

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.charge_le_separate
#print axioms OddCoverAnalytic.correct_later7
#print axioms OddCoverAnalytic.explicit7_le_separate7
#print axioms OddCoverAnalytic.bill_le_separated
#print axioms OddCoverAnalytic.plane_separated
