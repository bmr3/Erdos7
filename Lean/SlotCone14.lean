import Cone14

/-! A masked slot has a fixed index set, independent of the anchor point.
For binary weights its padded hinge is an increasing convex function of
the total weight on that set, including when the threshold equals zero. -/

namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverAnalytic OddCoverHinge
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {n a b : ℕ} {d t : Table n} {F : Frame}

def slotSet (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r j : ℕ) :=
  L.filter fun i => i ∈ M ∧ q.d i = r+1 ∧ slot i = j

lemma slot_count (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r j : ℕ) {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    (OddCoverAnalytic.count q L slot (mask M w) r j : ℝ) =
      ∑ i ∈ slotSet q L slot M r j, w i := by
  have hc : (OddCoverAnalytic.count q L slot (mask M w) r j : ℝ) =
      ∑ i ∈ L, if q.d i = r+1 ∧ slot i = j ∧ mask M w i = 1 then (1:ℝ) else 0 := by
    simp [OddCoverAnalytic.count]
  rw [hc,slotSet,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases hw i with h|h <;> by_cases hi : i ∈ M <;> simp [mask,h,hi]

def slotHinge (c : ℕ) (x : ℝ) := max (max 1 x - (c:ℝ)) 0

lemma slotHinge_convex (c : ℕ) : ConvexOn ℝ Set.univ (slotHinge c) := by
  have hid : ConvexOn ℝ Set.univ (fun x : ℝ => x) := convexOn_id convex_univ
  have hpad : ConvexOn ℝ Set.univ (fun x : ℝ => max 1 x) :=
    (convexOn_const 1 convex_univ).sup hid
  simpa only [slotHinge,sub_eq_add_neg] using
    (hpad.add_const (-(c:ℝ))).sup (convexOn_const 0 convex_univ)

lemma slotHinge_mono (c : ℕ) : Monotone (slotHinge c) :=
  fun _ _ h => max_le_max (sub_le_sub (max_le_max le_rfl h) le_rfl) le_rfl

lemma slot_hinge_eq (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r j c : ℕ) {w : Fin n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    hinge c (padded q L slot (mask M w) r j) =
      slotHinge c (∑ i ∈ slotSet q L slot M r j, w i) := by
  have he (x : ℕ) : hinge c x = max ((x:ℝ) - c) 0 := by
    rcases le_total c x with h|h
    · rw [hinge, Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [hinge, Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [he,padded,Nat.cast_max,Nat.cast_one,slot_count q L slot M r j hw,slotHinge]

theorem slot_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ) {z : Grid}
    (hz : z ∈ F.active) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r j c : ℕ) :
    Dom R s z
      (fun p => hinge c (padded q L slot (mask M (weights d t p.1 p.2)) r j))
      (fun u v => hinge c (padded q L slot (mask M (nestedWeights d t F z u v)) r j)) := by
  have hw (x y : ℕ) (i : Fin n) : weights d t x y i = 0 ∨ weights d t x y i = 1 := by
    unfold weights
    split <;> simp
  simp_rw [slot_hinge_eq q L slot M r j c (hw _ _),
    slot_hinge_eq q L slot M r j c (nested_binary d t F z _ _)]
  exact anchor_dom R ha s hz hd he (slotSet q L slot M r j)
    (slotHinge_convex c) (slotHinge_mono c)

end
end OddCoverShape
#print axioms OddCoverShape.slot_dom
