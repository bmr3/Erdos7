import Inner21
import Price21

/-! Each offer covers 88 positive-depth layer pairs, in consecutive
blocks of 39 exact prices. Check its initial prices and the new prices
after adding the increase, with a separate no-carry certificate. -/
namespace OddCoverBatch21
open OddCoverRows18
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option Elab.async false
attribute [local irreducible] offer price

private lemma block_slot (x k : ℕ) {i : ℕ} (h : i < 39) :
    slot (block x k) i = slot x (i+39*k) := by
  rw [block,slot_and,slot_right,digits _ _ _ (by decide) h]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=128) (slot_lt ..)

private def small (t : ℕ) :=
  let p := offer t
  ((p.1 &&& fill (M-1)) == p.1) && ((p.2 &&& fill (M-1)) == p.2)

private theorem sizes : ∀ t : Fin 49, small t = true := by decide +kernel

theorem offer_small (t : ℕ) (ht : t ≤ 48) :
    Bounded (offer t).1 M ∧ Bounded (offer t).2 M := by
  have h := sizes ⟨t,Nat.lt_succ_of_le ht⟩
  simp only [small,Bool.and_eq_true,beq_iff_eq] at h
  constructor
  · exact fun _ hi => Nat.lt_succ_of_le (masked h.1 (by decide) hi)
  · exact fun _ hi => Nat.lt_succ_of_le (masked h.2 (by decide) hi)

private def massAt (j : Fin 5) : ℕ :=
  if j = 0 then 0 else if j = 1 then 35 else if j = 2 then 77 else if j = 3 then 119 else 154

private def matchOffer (e f k a u v : ℕ) :=
  let t := offer (idx e f k a)
  let n := 1+e+f*(u+2)+k*(v+2)
  let q := 8*u+v
  (block t.1 q == price a n) &&
    (block (t.1+t.2) q == price a (n+(u+2)*(v+2)))

private def allMatch (e f : ℕ) :=
  (List.finRange 3).all fun k => (List.finRange 5).all fun a =>
  (List.finRange 11).all fun u => (List.finRange 8).all fun v =>
    matchOffer e f k (massAt a) u v

private theorem check00 : allMatch 0 0 = true := by decide +kernel
private theorem check01 : allMatch 0 1 = true := by decide +kernel
private theorem check10 : allMatch 1 0 = true := by decide +kernel
private theorem check11 : allMatch 1 1 = true := by decide +kernel

private lemma checked (e f k a u v : ℕ) (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 2)
    (ha : a ∈ choices) (hu : u < 11) (hv : v < 8) : matchOffer e f k a u v = true := by
  have h : allMatch e f = true := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl|rfl
    · exact check00
    · exact check01
    · exact check10
    · exact check11
  obtain ⟨m,hm⟩ : ∃ m, massAt m = a := by
    simp only [choices,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  simp only [allMatch,List.all_eq_true,List.mem_finRange,true_implies] at h
  rw [← hm]
  exact h ⟨k,Nat.lt_succ_of_le hk⟩ m ⟨u,hu⟩ ⟨v,hv⟩

theorem offer_ok (e f k a u v : ℕ) (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 2)
    (ha : a ∈ choices) (hu : u < 11) (hv : v < 8) (i : ℕ) (hi : i < 39) :
    let t := offer (idx e f k a)
    let n := 1+e+f*(u+2)+k*(v+2)
    let j := i+39*(8*u+v)
    slot t.1 j = slot (price a n) i ∧
      slot t.2 j = slot (price a (n+(u+2)*(v+2))) i - slot (price a n) i := by
  have h := checked e f k a u v he hf hk ha hu hv
  simp only [matchOffer,Bool.and_eq_true,beq_iff_eq] at h
  have hs := offer_small (idx e f k a) (by unfold idx; split_ifs <;> omega)
  have h1 := congrArg (fun x => slot x i) h.1
  have h2 := congrArg (fun x => slot x i) h.2
  simp only [block_slot _ _ hi] at h1 h2
  rw [slot_add] at h2
  · exact ⟨h1,by omega⟩
  · intro l hl
    have hm : l < size := by unfold size; omega
    have hx := hs.1 l hm
    have hy := hs.2 l hm
    unfold M B at *
    omega

end
end OddCoverBatch21
#print axioms OddCoverBatch21.offer_ok
#print axioms OddCoverBatch21.offer_small
