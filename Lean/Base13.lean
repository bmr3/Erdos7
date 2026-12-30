import Moment13

/-!
# A universal, finite first-moment formula for all the constant offsets
Neither the layout nor the heights enter the final definition of universal.
-/
namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverSplit OddCoverMixed
noncomputable section
set_option maxHeartbeats 1000000

def tail16 (p : ℕ) (c : ℝ) (j : ℕ) :=
  if j ≤ 16 then (if j = 0 then 1 else c/(p:ℝ)^j) else 0

def expect16 (p : ℕ) (c : ℝ) (f : ℕ → ℝ) (m : ℕ) :=
  (∑ j ∈ range (16+1), (tail16 p c j - tail16 p c (j+1)) * f (m*(j+1))) +
    (c/((p:ℝ)^16*((p:ℝ)-1))) * (f (m*18)-f (m*17))

def charges : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | (p,c)::qs, M =>
      excess (threshold p) M / denom p (threshold p) + expect16 p c (charges qs) M

def universal (k : ℝ) :=
  expect16 7 (cap7 k)
    (charges [(11,5/3),(13,3/2),(17,8/5),(19,9/5),(23,11/5),(29,7/3)]) 1

variable {ι : Type*}

def profile (qs : List (Axis ι)) := qs.map (fun q => (q.p,q.c))

lemma charges_cons (q : Axis ι) (qs : List (Axis ι)) (m : ℕ) :
    charges (profile (q::qs)) m = excess (threshold q.p) m / denom q.p (threshold q.p) +
      ordinary q (charges (profile qs)) m := by
  rfl

lemma small_threshold (p : ℕ) : threshold p ≤ 16 := by
  unfold threshold
  split_ifs <;> decide

lemma stable_charges (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p)) : Stable (charges (profile qs)) := by
  induction qs with
  | nil =>
    change Stable (fun _ => 0)
    exact ⟨fun _ _ _ _ => le_rfl, 0, 0, le_rfl, fun _ _ => by ring⟩
  | cons q qs ih =>
    have hd := (caps q (List.mem_cons_self ..)).2.1
    have h := stable_ordinary q (ih (fun r hr => caps r (List.mem_cons_of_mem _ hr)))
    constructor
    · intro m n hm hmn
      rw [charges_cons, charges_cons]
      exact add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (Nat.sub_le_sub_right hmn _)) hd.le) (h.1 m n hm hmn)
    · obtain ⟨a,b,ha,hf⟩ := h.2
      refine ⟨1/denom q.p (threshold q.p) + a, b - (threshold q.p:ℝ)/denom q.p (threshold q.p),
        add_nonneg (by positivity) ha, ?_⟩
      intro n hn
      rw [charges_cons, hf n hn, excess, Nat.cast_sub ((small_threshold q.p).trans hn)]
      ring

theorem offset_le_charges (qs : List (Axis ι))
    (caps : ∀ q ∈ qs, Correct q (threshold q.p))
    (M : ℕ) (hm : 0 < M) : offset qs M ≤ charges (profile qs) M := by
  induction qs generalizing M with
  | nil => exact le_rfl
  | cons q qs ih =>
    have hc : ∀ r ∈ qs, Correct r (threshold r.p) :=
      fun r hr => caps r (List.mem_cons_of_mem _ hr)
    rw [offset, charges_cons]
    refine add_le_add le_rfl (le_trans ?_ (ordinary_bound q (stable_charges qs hc) hm))
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (ih hc _ (Nat.mul_pos hm (Nat.succ_pos _))) (q.law_nonneg q.total _ hj)

variable {n : ℕ}

theorem base7_le_universal (d : Table n) (k : ℝ) (hk : k ≤ 3) :
    base7 d k hk ≤ universal k := by
  let C := plan7 k hk 0
  let p := (axis d 0 C 2).eraseTarget
  let qs := later7 d C
  have hc : ∀ q ∈ qs, Correct q (threshold q.p) := correct_later7 d 0 hk 0 0
  have h := ordinary_bound p (stable_charges qs hc) (show 0 < 1 by decide)
  have eq : ordinary p (charges (profile qs)) 1 = universal k := by rfl
  rw [eq] at h
  refine le_trans ?_ h
  change (∑ j ∈ p.levels, p.law 1 j * offset qs (j+1)) ≤ _
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (by rw [one_mul]; exact offset_le_charges qs hc _ (Nat.succ_pos _))
    (p.law_nonneg p.total _ hj)

theorem bill_le_universal (m : Mix) (d t : Table n) (z : Point)
    (h : ∀ i, universal (knob i) ≤ m.off i) :
    m.bill d t z ≤ marginalBill m d t z :=
  bill_le_marginal m d t z fun i => (base7_le_universal d _ (knob_le i)).trans (h i)

theorem plane_marginal (a b s : ℕ) (U : Finset Point) (m : Mix)
    {d t : Table n} (hi : Function.Injective d) (H : AllWords d t)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U) (ho : ∀ i, universal (knob i) ≤ m.off i) :
    (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8 <
      ∑ z ∈ U, marginalBill m d t z :=
  (plane_bound a b s U m hi H ha hb h).trans_le
    (sum_le_sum fun z _ => bill_le_universal m d t z ho)

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.stable_charges
#print axioms OddCoverAnalytic.base7_le_universal
#print axioms OddCoverAnalytic.bill_le_universal
#print axioms OddCoverAnalytic.plane_marginal
