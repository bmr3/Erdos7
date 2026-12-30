import Cofactor13

/-!
# Removing the constant part before mixing the three cap choices
The constant part is computed from ordinary, not spatially discounted,
laws. All remaining terms are nonnegative, even away from free points.
-/
namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverSplit OddCoverHinge OddCoverMixed OddCoverIntegral
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*}

def variableEntry (k M : ℕ) (Z : ℕ → ℕ) : ℝ :=
  if M < k then hinge (k/M) (Z 0) + ∑ j ∈ Ico 1 M, blended12 k M (Z j)
  else ∑ j ∈ range M, hinge 1 (Z j)

lemma entry_split (k M : ℕ) (Z : ℕ → ℕ) :
    entry k M Z = excess k M + variableEntry k M Z := by
  unfold entry variableEntry
  split
  next h => simp [excess, Nat.sub_eq_zero_of_le h.le]
  · rfl

lemma variableEntry_nonneg (k : ℕ) {M : ℕ} (hm : 0 < M) (Z : ℕ → ℕ) :
    0 ≤ variableEntry k M Z := by
  unfold variableEntry
  split
  · exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => blended12_nn _ _ hm)
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _

def variableStage (q : Axis ι) (L : Finset ι) (k M : ℕ) (b : ι → ℕ) (w : ι → ℝ) : ℝ :=
  (∑ a ∈ range q.H, geom q.p a * variableEntry k M (padded q L b w a)) / denom q.p k

lemma stage_le_offset (q : Axis ι) (L : Finset ι) (k M : ℕ) (b : ι → ℕ) (w : ι → ℝ)
    (hc : Correct q k) :
    stage q L k M b w ≤ excess k M / denom q.p k + variableStage q L k M b w := by
  unfold stage variableStage
  simp only [entry_split, mul_add, sum_add_distrib, ← sum_mul, geom_mass, add_div]
  apply add_le_add _ le_rfl
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (sub_le_self _ (div_nonneg zero_le_one (pow_nonneg q.pposR.le _)))) hc.2.1.le

def offset : List (Axis ι) → ℕ → ℝ
  | [], _ => 0
  | q::qs, M =>
      excess (threshold q.p) M / denom q.p (threshold q.p) +
      ∑ j ∈ q.levels, q.law 1 j * offset qs (M*(j+1))

def marginal (S : Finset ι) :
    List (Axis ι) → ℕ → (ι → ℕ) → (ι → ℝ) → ℝ
  | [], _, _, _ => 0
  | q::qs, M, b, w =>
      variableStage q (endpoints q qs S) (threshold q.p) M b w +
      ∑ j ∈ q.levels, q.law 1 j *
        marginal S qs (M*(j+1)) (extend q j b) (q.accept j w)

theorem offset_nn (qs : List (Axis ι)) (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    (M : ℕ) : 0 ≤ offset qs M := by
  induction qs generalizing M with
  | nil => simp [offset]
  | cons q qs ih =>
    rw [offset]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (caps q (List.mem_cons_self ..)).2.1.le)
      (sum_nonneg fun j hj => mul_nonneg (q.law_nonneg q.total j hj)
        (ih (fun r hr => caps r (List.mem_cons_of_mem _ hr)) _))

theorem marginal_nn (S : Finset ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    {M : ℕ} (hm : 0 < M) (b : ι → ℕ) (w : ι → ℝ) :
    0 ≤ marginal S qs M b w := by
  induction qs generalizing M b w with
  | nil => simp [marginal]
  | cons q qs ih =>
    rw [marginal]
    refine add_nonneg ?_ (sum_nonneg fun j hj => mul_nonneg (q.law_nonneg q.total j hj)
      (ih (fun r hr => caps r (List.mem_cons_of_mem _ hr)) (Nat.mul_pos hm (Nat.succ_pos _)) _ _))
    exact div_nonneg (sum_nonneg fun a _ => mul_nonneg (geom_nonneg q a)
      (variableEntry_nonneg _ hm _)) (caps q (List.mem_cons_self ..)).2.1.le

theorem separate_le_offset (S : Finset ι) (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    (M : ℕ) (b : ι → ℕ) (w : ι → ℝ) :
    separate S qs M b w ≤ offset qs M + marginal S qs M b w := by
  induction qs generalizing M b w with
  | nil => simp [separate, offset, marginal]
  | cons q qs ih =>
    rw [separate, offset, marginal, add_add_add_comm, ← sum_add_distrib]
    refine add_le_add (stage_le_offset q _ _ _ _ _ (caps q (List.mem_cons_self ..))) ?_
    apply sum_le_sum
    intro j hj
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (ih (fun r hr => caps r (List.mem_cons_of_mem _ hr)) _ _ _) (q.law_nonneg q.total j hj)

variable {n : ℕ}

def base7 (d : Table n) (k : ℝ) (hk : k ≤ 3) :=
  let C := plan7 k hk 0
  let p := (axis d 0 C 2).eraseTarget
  ∑ j ∈ p.levels, p.law 1 j * offset (later7 d C) (j+1)

def marginal7 (d : Table n) (w : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  let C := padded7 d w k hk x y
  let p := (axis d 0 C 2).eraseTarget
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w x y e - k) 0)/(6-k) +
    ∑ j ∈ p.levels, ((if j = 0 then gamma7 k x y else 1) * p.law 1 j) *
      marginal univ (later7 d C) (j+1) p.d (p.accept j w)

lemma base7_padded (d : Table n) (w : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :
    let C := padded7 d w k hk x y
    let p := (axis d 0 C 2).eraseTarget
    base7 d k hk = ∑ j ∈ p.levels, p.law 1 j * offset (later7 d C) (j+1) := by
  rfl

theorem separate7_le_base (d : Table n) (w : Fin n → ℝ)
    {k : ℝ} (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    separate7 d w k hk x y ≤ base7 d k hk + marginal7 d w k hk x y := by
  let p := (axis d 0 (padded7 d w k hk x y) 2).eraseTarget
  have hc := correct_later7 d w hk x y
  rw [base7_padded d w k hk x y]
  unfold separate7 marginal7
  dsimp only
  rw [add_left_comm, ← sum_add_distrib]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  have g : 0 ≤ (if j = 0 then gamma7 k x y else 1) ∧
      (if j = 0 then gamma7 k x y else 1) ≤ 1 := by
    split
    · exact gamma7_bounds hk hx hy
    · exact ⟨zero_le_one, le_rfl⟩
  have hp := p.law_nonneg p.total j hj
  apply le_trans (mul_le_mul_of_nonneg_left
    (separate_le_offset univ _ hc _ _ _) (mul_nonneg g.1 hp))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hp g.2) (offset_nn _ hc _)) le_rfl

lemma marginal7_nn (d : Table n) (w : Fin n → ℝ)
    {k : ℝ} (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    0 ≤ marginal7 d w k hk x y := by
  let p := (axis d 0 (padded7 d w k hk x y) 2).eraseTarget
  unfold marginal7
  dsimp only
  refine add_nonneg (div_nonneg (sum_nonneg fun e _ => mul_nonneg
    (by unfold geom7; positivity) (le_max_right _ _)) (by linarith)) ?_
  apply sum_nonneg
  intro j hj
  have hg : 0 ≤ (if j = 0 then gamma7 k x y else 1) := by
    split
    · exact (gamma7_bounds hk hx hy).1
    · exact zero_le_one
  exact mul_nonneg (mul_nonneg hg (p.law_nonneg p.total j hj))
    (marginal_nn _ _ (correct_later7 d w hk x y) (Nat.succ_pos _) _ _)

def marginalBill (m : Mix) (d t : Table n) (z : Point) :=
    ∑ i, m.wt z i * (marginal7 d (weights d t z.1 z.2)
      (knob i) (knob_le i) (m.x z) (m.y z) / (1 - m.off i))

theorem bill_le_marginal (m : Mix) (d t : Table n) (z : Point)
    (h : ∀ i, base7 d (knob i) (knob_le i) ≤ m.off i) :
    m.bill d t z ≤ marginalBill m d t z := by
  apply le_trans (bill_le_separated m d t z)
  unfold separatedBill marginalBill
  split
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (m.hw z i)
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr (m.ho i)).le
    rw [sub_le_iff_le_add, add_comm]
    exact (separate7_le_base _ _ (knob_le i) (m.hx z) (m.hy z)).trans (add_le_add (h i) le_rfl)
  · exact sum_nonneg fun i _ => mul_nonneg (m.hw z i) (div_nonneg
      (marginal7_nn d _ (knob_le i) (m.hx z) (m.hy z)) (sub_pos.mpr (m.ho i)).le)

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.separate7_le_base
#print axioms OddCoverAnalytic.marginal7_nn
#print axioms OddCoverAnalytic.bill_le_marginal
