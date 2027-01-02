import LocalMax25
/-! Kernel evaluator for all 39 prices in each of 12 layers in a single natural number.
For fixed mark s, S is the sum before concentration. A claimed cap D
works if S ≤ D and at every cell, new ≤ old + (D - S) in every lane.
This avoids computing a packed maximum and does not require convexity. -/
namespace EdgeWide26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverBatch21 OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false

abbrev width : ℕ := 468
abbrev U : ℕ := 18446744073709551615
def fits (x : ℕ) := (x &&& (units width * U)) == x
def subok (x y : ℕ) := decide (x ≤ y) && fits (y-x)
abbrev Triple := ℕ × ℕ × ℕ
def before (t : Triple) := t.1 * t.2.1
def after (t : Triple) := t.1 * t.2.2
def small (t : Triple) := decide (t.1 ≤ 64) && fits t.2.1 && fits t.2.2
def checkBill (xs : List Triple) (D : ℕ) :=
  let S := (xs.map before).sum
  decide (xs.length ≤ 20) && xs.all small && subok S D &&
    xs.all fun t => subok (after t) (before t + (D-S))
end
end EdgeWide26

namespace EdgeWide26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverBatch21 OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] price frame16

theorem fits_slot {x i : ℕ} (h : fits x = true) (hi : i < width) : slot x i ≤ U := by
  have he : x &&& (units width * U) = x := beq_iff_eq.mp h
  have hl := slot_and x (units width * U) i
  rw [he,digits width U i (by decide) hi] at hl
  exact le_trans hl.le Nat.and_le_right

theorem okSlot {x y i : ℕ} (h : subok x y = true) (hi : i < width)
    (hx : ∀ j ≤ i, slot x j ≤ 1280*U) :
    slot y i = slot x i + slot (y-x) i := by
  simp only [subok, Bool.and_eq_true,decide_eq_true_eq] at h
  have he : slot (x+(y-x)) i = slot x i + slot (y-x) i := by
    apply slot_add
    intro j hj
    have h₁ := hx j hj
    have h₂ := fits_slot h.2 (hj.trans_lt hi)
    unfold U B at *
    omega
  rwa [Nat.add_sub_of_le h.1] at he

theorem product_ok {k x i : ℕ} (hk : k ≤ 64) (hx : fits x = true) (hi : i < width) :
    slot (k*x) i = k*slot x i ∧ slot (k*x) i ≤ 64*U := by
  have h (j : ℕ) (hj : j ≤ i) := Nat.mul_le_mul hk (fits_slot hx (hj.trans_lt hi))
  have e := slot_mul (x:=x) (i:=i) (k:=k)
    (fun j hj => lt_of_le_of_lt (h j hj) (by decide : 64*U < B))
  exact ⟨e,le_trans e.le (h i le_rfl)⟩

theorem small_slots {t : Triple} {i : ℕ} (h : small t = true) (hi : i < width) :
    (slot (before t) i = t.1*slot t.2.1 i ∧ slot (before t) i ≤ 64*U) ∧
    (slot (after t) i = t.1*slot t.2.2 i ∧ slot (after t) i ≤ 64*U) := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨product_ok h.1.1 h.1.2 hi,product_ok h.1.1 h.2 hi⟩

theorem sum_slots (ts : List Triple) (hn : ts.length ≤ 20)
    (h : ∀ t ∈ ts, small t = true) (i : ℕ) (hi : i < width) :
    slot (ts.map before).sum i = (ts.map (fun t => slot (before t) i)).sum ∧
    slot (ts.map before).sum i ≤ ts.length*(64*U) := by
  induction ts generalizing i with
  | nil => simp [slot]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at hn ⊢
    have h₀ := small_slots (h t List.mem_cons_self) hi
    have ht := ih (by omega) (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [slot_add (by
      intro j hj
      have h₁ := (small_slots (h t List.mem_cons_self) (hj.trans_lt hi)).1.2
      have h₂ := (ht j (hj.trans_lt hi)).2
      unfold U B at *
      omega)]
    exact ⟨congrArg (slot (before t) i + ·) (ht i hi).1, by
      have h₁ := h₀.1.2
      have h₂ := (ht i hi).2
      unfold U at *
      omega⟩

theorem sound {ts : List Triple} {D i : ℕ} (h : checkBill ts D = true) (hi : i < width) :
    (∀ t ∈ ts, small t = true) ∧
    ∃ a : ℕ, (ts.map (fun t => slot (before t) i)).sum + a = slot D i ∧
      ∀ t ∈ ts, slot (after t) i - slot (before t) i ≤ a := by
  simp only [checkBill,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hn,hs⟩,hd⟩,hx⟩ := h
  have hsum := sum_slots ts hn hs
  have h₀ := okSlot hd hi (fun j hj =>
    le_trans (hsum j (hj.trans_lt hi)).2 (le_trans (Nat.mul_le_mul_right _ hn) (by decide)))
  refine ⟨hs,slot (D-(ts.map before).sum) i,?_,?_⟩
  · rw [← (hsum i hi).1,h₀]
  intro t ht
  have hb := okSlot (hx t ht) hi (fun j hj =>
    le_trans (small_slots (hs t ht) (hj.trans_lt hi)).2.2 (by decide))
  have hle : slot (after t) i ≤ slot (before t + (D-(ts.map before).sum)) i := by
    rw [hb]
    omega
  rw [slot_add (by
    intro j hj
    have ha := (small_slots (hs t ht) (hj.trans_lt hi)).1.2
    simp only [subok,Bool.and_eq_true] at hd
    have he := fits_slot hd.2 (hj.trans_lt hi)
    unfold U B at *
    omega)] at hle
  omega
end
end EdgeWide26
#print axioms EdgeWide26.sound
