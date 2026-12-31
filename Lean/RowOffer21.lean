import MatchInner21
import CheckOffer21
import RowData21

/-! Verify the base load and the extra increment for every zero-horizontal,
positive-vertical layer. One 39-profile block per pair of residual row
and vertical level. The positions are disjoint, including after scaling. -/
namespace OddCoverBatch21
open OddCoverRows18
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] rowOffer price

private def rowMask (t x : ℕ) :=
  let p := rowOffer t x
  ((p.1 &&& fill (M-1)) == p.1) && ((p.2 &&& fill (M-1)) == p.2)

private theorem rowSizes : ∀ t : Fin 49, ∀ x : Fin 5, rowMask t x = true := by decide +kernel

theorem row_small (t x : ℕ) (ht : t ≤ 48) (hx : x < 5) :
    Bounded (rowOffer t x).1 M ∧ Bounded (rowOffer t x).2 M := by
  have h := rowSizes ⟨t,Nat.lt_succ_of_le ht⟩ ⟨x,hx⟩
  simp only [rowMask,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨fun _ hi => Nat.lt_succ_of_le (masked h.1 (by decide) hi),
    fun _ hi => Nat.lt_succ_of_le (masked h.2 (by decide) hi)⟩

private def rowMass (j : Fin 5) : ℕ :=
  if j = 0 then 0 else if j = 1 then 35 else if j = 2 then 77 else if j = 3 then 119 else 154

private lemma massIndex (a : ℕ) (ha : a ∈ choices) : ∃ m, rowMass m = a := by
  simp only [choices,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem priceMasks : ∀ m : Fin 5, ∀ n : Fin 31,
    price (rowMass m) n &&& fill (M-1) = price (rowMass m) n := by decide +kernel

private lemma scalePrice (a n m i : ℕ) (ha : a ∈ choices) (hn : n ≤ 30) (hm : m ≤ 4)
    (hi : i < 39) : slot (m * price a n) i = m * slot (price a n) i := by
  obtain ⟨j,rfl⟩ := massIndex a ha
  apply slot_mul
  intro t ht
  have h : t < size := by unfold size; omega
  exact (Nat.mul_le_mul hm (masked (priceMasks j ⟨n,Nat.lt_succ_of_le hn⟩) (by decide) h)).trans_lt
    (by decide : 4*(M-1) < B)

private def rowTest (e f k a v x y : ℕ) :=
  let t := rowOffer (idx e f k a) x
  let n := 1+e+f+k*(v+2)
  let j := 8*y+v
  let m := if y = x then 1 else 4
  (block t.1 j == m * price a n) &&
    (block (t.1+t.2) j == m * price a (n+(v+2)))

private def rowTests (e f : ℕ) :=
  (List.finRange 3).all fun k => (List.finRange 5).all fun a =>
  (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
  (List.finRange 8).all fun v => rowTest e f k (rowMass a) v x y

private theorem row00 : rowTests 0 0 = true := by decide +kernel
private theorem row01 : rowTests 0 1 = true := by decide +kernel
private theorem row10 : rowTests 1 0 = true := by decide +kernel
private theorem row11 : rowTests 1 1 = true := by decide +kernel

private lemma rowChecked (e f k a v x y : ℕ) (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 2)
    (ha : a ∈ choices) (hv : v < 8) (hx : x < 5) (hy : y < 5) :
    rowTest e f k a v x y = true := by
  have h : rowTests e f = true := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl|rfl
    · exact row00
    · exact row01
    · exact row10
    · exact row11
  obtain ⟨m,rfl⟩ := massIndex a ha
  simp only [rowTests,List.all_eq_true,List.mem_finRange,true_implies] at h
  exact h ⟨k,Nat.lt_succ_of_le hk⟩ m ⟨x,hx⟩ ⟨y,hy⟩ ⟨v,hv⟩

theorem row_ok (e f k a v x y : ℕ) (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 2)
    (ha : a ∈ choices) (hv : v < 8) (hx : x < 5) (hy : y < 5) (i : ℕ) (hi : i < 39) :
    let t := rowOffer (idx e f k a) x
    let n := 1+e+f+k*(v+2)
    let j := i+39*(8*y+v)
    let m := if y = x then 1 else 4
    slot t.1 j = m * slot (price a n) i ∧
      slot t.2 j = m * (slot (price a (n+(v+2))) i - slot (price a n) i) := by
  have h := rowChecked e f k a v x y he hf hk ha hv hx hy
  simp only [rowTest,Bool.and_eq_true,beq_iff_eq] at h
  have hs := row_small (idx e f k a) x (by unfold idx; split_ifs <;> omega) hx
  have h1 := congrArg (fun z => slot z i) h.1
  have h2 := congrArg (fun z => slot z i) h.2
  have hk' := Nat.mul_le_mul hk (by omega : v+2 ≤ 9)
  have hm : (if y = x then 1 else 4 : ℕ) ≤ 4 := by split <;> decide
  simp only [slot_block _ _ hi] at h1 h2
  rw [scalePrice _ _ _ _ ha (by omega) hm hi] at h1 h2
  rw [slot_add] at h2
  · refine ⟨h1,?_⟩
    rw [Nat.mul_sub]
    omega
  · intro l hl
    have hh : l < size := by unfold size; omega
    have hl1 := hs.1 l hh
    have hl2 := hs.2 l hh
    unfold M B at *
    omega

end
end OddCoverBatch21
#print axioms OddCoverBatch21.row_small
#print axioms OddCoverBatch21.row_ok
