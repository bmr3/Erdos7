import CornerScan21

/-! The 120-fold cost of each of the three edge allowances and the
intercept of each marked cell can be added without carrying. -/
namespace OddCoverCorners21
open Finset OddCoverLive OddCoverShape OddCoverGroups OddCoverAxes OddCoverPacked OddCoverSum21
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
attribute [local irreducible] high32 lowWord weights banks

lemma protect_at (x : ℕ) {i : ℕ} (hi : i < 140) :
    slot (protect x) i = slot x i &&& 137438953471 := by
  rw [protect,slot_and,fill_ok _ (by decide +kernel) hi]
  rfl

lemma small (x : ℕ) {i : ℕ} (hi : i < 140) : slot (protect x) i ≤ 137438953471 := by
  rw [protect_at _ hi]
  exact Nat.and_le_right

lemma entry (x k : ℕ) (hk : k ≤ 120) {i : ℕ} (hi : i < 140) :
    slot (k*protect x) i = k*slot (protect x) i ∧
    slot (k*protect x) i ≤ 16492674416520 := by
  have h (j : ℕ) (hj : j ≤ i) : k*slot (protect x) j ≤ 16492674416520 :=
    Nat.mul_le_mul hk (small x (hj.trans_lt hi))
  rw [slot_mul (fun j hj => (h j hj).trans_lt (by decide : 16492674416520 < B))]
  exact ⟨rfl,h _ le_rfl⟩

lemma inner (l : List (ℕ × ℕ)) (hl : l.length ≤ 25) (i : ℕ) (hi : i < 140) :
    slot ((l.map charge).sum) i = (l.map fun t => min t.1 120 * slot (protect t.2) i).sum ∧
    slot ((l.map charge).sum) i ≤ l.length * 16492674416520 := by
  induction l generalizing i with
  | nil => simp [slot]
  | cons x l ih =>
    rw [List.length_cons] at hl
    have h (j : ℕ) (hj : j ≤ i) := entry x.2 _ (min_le_right x.1 120) (hj.trans_lt hi)
    have hh (k : ℕ) (hk : k < 140) := ih (by omega) k hk
    have ha (j : ℕ) (hj : j ≤ i) :
        slot (charge x) j + slot ((l.map charge).sum) j < B := by
      have a := (h j hj).2
      have b := (hh _ (hj.trans_lt hi)).2
      unfold charge at b ⊢
      unfold B
      omega
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,slot_add ha]
    refine ⟨congrArg₂ (· + ·) (h i le_rfl).1 (hh i hi).1,?_⟩
    have a := (h i le_rfl).2
    have b := (hh i hi).2
    unfold charge at b ⊢
    omega

lemma lanes (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    ((parts g).map fun t => min t.1 120 * value t.2 p).sum ≤ 120 * low g p := by
  have h : ((((1,rest g) :: parts g).map charge).sum) = due g :=
    eq_of_beq (List.all_eq_true.mp certified g hg)
  have hl : ((1,rest g) :: parts g).length ≤ 25 := by
    simp only [parts,List.length_cons,List.length_map,OddCoverPrefix21.cellsOf]
    have hh := List.length_filter_le
      (fun z : Grid => decide ((branch z.1,z.2) ≠ ((frame g).b,0) ∧ z ≠ ((frame g).r,(frame g).c)))
      (List.finRange 5 ×ˢ List.finRange 4)
    simp only [List.length_product,List.length_finRange] at hh
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ hh))))
  have eq := (inner _ hl _ (position p)).1
  rw [h,due,(entry _ _ le_rfl (position p)).1,List.map_cons,List.sum_cons] at eq
  exact (Nat.le_add_left _ _).trans eq.symm.le

def rowCap (g : ℕ) (x : Row) := slot (protect (banks g).1) (28*x.val)
def colCap (g : ℕ) (y : VertY) := slot (protect (banks g).2.1) (7*y.1.val+y.2.val)
def endCap (g : ℕ) := slot (protect (banks g).2.2) 0

private lemma wave_at (x : ℕ) {i : ℕ} (hi : i < 140) :
    slot (wave x) i = slot x (28*(i/28)) := by
  have h : OddCoverPacked.Axis 7 4 := by unfold OddCoverPacked.Axis;decide
  have k : OddCoverPacked.Axis 1 7 := by unfold OddCoverPacked.Axis;decide
  rw [wave,slot_spread h _ _ hi,slot_spread k _ _ (replace_lt h (by decide) hi)]
  congr 1
  unfold replaceAt
  omega

theorem row_at (g : ℕ) (p : Places) : value (wave (banks g).1) p = rowCap g p.1 := by
  have h : index p / 28 = p.1.val := by unfold index;omega
  unfold value rowCap
  rw [protect_at _ (position p),wave_at _ (position p),h,protect_at _ (by omega)]

theorem col_at (g : ℕ) (p : Places) :
    value (spread 28 5 0 (banks g).2.1) p = colCap g p.2 := by
  have h : OddCoverPacked.Axis 28 5 := by unfold OddCoverPacked.Axis;decide
  have e : replaceAt 28 5 0 (index p) = 7*p.2.1.val + p.2.2.val := by unfold replaceAt index;omega
  unfold value colCap
  rw [protect_at _ (position p),slot_spread h _ _ (position p),e,protect_at _ (by omega)]

theorem end_at (g : ℕ) (p : Places) :
    value (spread 28 5 0 (wave (banks g).2.2)) p = endCap g := by
  have h : OddCoverPacked.Axis 28 5 := by unfold OddCoverPacked.Axis;decide
  have e : replaceAt 28 5 0 (index p) / 28 = 0 := by unfold replaceAt index;omega
  unfold value endCap
  rw [protect_at _ (position p),slot_spread h _ _ (position p),
    wave_at _ (replace_lt h (by decide) (position p)),e,protect_at _ (by decide : 0 < 140)]

end
end OddCoverCorners21
#print axioms OddCoverCorners21.lanes
