import PriceBasis21

/-! Every used price digit is the exact rounded profile, for every mass
and at all loads through the common upper limit 140. -/
namespace OddCoverBatch21
open Finset OddCoverSlots OddCoverRows18 OddCoverRows19
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
set_option Elab.async false
attribute [local irreducible] coeff price rowAmount

def testPrice (j n : ℕ) :=
  let x := rowAmount false j n
  let y := rowAmount true j n
  (slot (price 35 n) j == value 35 x y) &&
  (slot (price 77 n) j == value 77 x y) &&
  (slot (price 119 n) j == value 119 x y) &&
  (slot (price 154 n) j == value 154 x y)

private theorem range0 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (0 + n.val) = true := by
  decide +kernel

private theorem range15 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (15 + n.val) = true := by
  decide +kernel

private theorem range30 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (30 + n.val) = true := by
  decide +kernel

private theorem range45 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (45 + n.val) = true := by
  decide +kernel

private theorem range60 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (60 + n.val) = true := by
  decide +kernel

private theorem range75 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (75 + n.val) = true := by
  decide +kernel

private theorem range90 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (90 + n.val) = true := by
  decide +kernel

private theorem range105 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (105 + n.val) = true := by
  decide +kernel

private theorem range120 : ∀ n : Fin 15, ∀ j : Fin 39, testPrice j (120 + n.val) = true := by
  decide +kernel

private theorem range135 : ∀ n : Fin 6, ∀ j : Fin 39, testPrice j (135 + n.val) = true := by
  decide +kernel

private theorem prices : ∀ n : Fin 141, ∀ j : Fin 39, testPrice j n = true := by
  intro n j
  by_cases e0 : n.val < 15
  · have h := range0 ⟨n.val-0, by omega⟩ j
    change testPrice j.val (0+(n.val-0)) = true at h
    rwa [show 0+(n.val-0) = n.val by omega] at h
  by_cases e15 : n.val < 30
  · have h := range15 ⟨n.val-15, by omega⟩ j
    change testPrice j.val (15+(n.val-15)) = true at h
    rwa [show 15+(n.val-15) = n.val by omega] at h
  by_cases e30 : n.val < 45
  · have h := range30 ⟨n.val-30, by omega⟩ j
    change testPrice j.val (30+(n.val-30)) = true at h
    rwa [show 30+(n.val-30) = n.val by omega] at h
  by_cases e45 : n.val < 60
  · have h := range45 ⟨n.val-45, by omega⟩ j
    change testPrice j.val (45+(n.val-45)) = true at h
    rwa [show 45+(n.val-45) = n.val by omega] at h
  by_cases e60 : n.val < 75
  · have h := range60 ⟨n.val-60, by omega⟩ j
    change testPrice j.val (60+(n.val-60)) = true at h
    rwa [show 60+(n.val-60) = n.val by omega] at h
  by_cases e75 : n.val < 90
  · have h := range75 ⟨n.val-75, by omega⟩ j
    change testPrice j.val (75+(n.val-75)) = true at h
    rwa [show 75+(n.val-75) = n.val by omega] at h
  by_cases e90 : n.val < 105
  · have h := range90 ⟨n.val-90, by omega⟩ j
    change testPrice j.val (90+(n.val-90)) = true at h
    rwa [show 90+(n.val-90) = n.val by omega] at h
  by_cases e105 : n.val < 120
  · have h := range105 ⟨n.val-105, by omega⟩ j
    change testPrice j.val (105+(n.val-105)) = true at h
    rwa [show 105+(n.val-105) = n.val by omega] at h
  by_cases e120 : n.val < 135
  · have h := range120 ⟨n.val-120, by omega⟩ j
    change testPrice j.val (120+(n.val-120)) = true at h
    rwa [show 120+(n.val-120) = n.val by omega] at h
  by_cases e135 : n.val < 141
  · have h := range135 ⟨n.val-135, by omega⟩ j
    change testPrice j.val (135+(n.val-135)) = true at h
    rwa [show 135+(n.val-135) = n.val by omega] at h
  omega

theorem price_eq (r : Profile15) (a : ℕ) (ha : a ∈ choices) (n : ℕ) (hn : n ≤ 140) :
    slot (price a n) (tag r) = curve r a n := by
  have h := prices ⟨n,Nat.lt_succ_of_le hn⟩ ⟨tag r,tag_lt r⟩
  simp only [testPrice,row_eq,Bool.and_eq_true,beq_iff_eq] at h
  by_cases hx : a = 0
  · rw [hx]
    simp [price,slot,curve]
  rw [curve_as_bill r (Nat.pos_of_ne_zero hx),bill]
  simp only [choices,mem_insert,mem_singleton,hx,false_or] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

end
end OddCoverBatch21
#print axioms OddCoverBatch21.price_eq
