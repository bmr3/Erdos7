import Widths13

/-!
The geometric windows realize disjoint products. Their aggregate area
strictly beats every one of the mixed debits at every finite height.
-/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {d t : Table n}

theorem window_card (a b s : ℕ) (d t : Table n) (F : Frame) :
    (window a b s d t F).card =
      ∑ z ∈ F.active, (X a s d t F z).card * (Y b s d t F z).card := by
  unfold window
  rw [card_biUnion]
  · simp only [card_product]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    obtain ⟨xi,yi⟩ := mem_product.mp hi
    obtain ⟨xj,yj⟩ := mem_product.mp hj
    have ex : F.row i.1 = F.row j.1 :=
      (mem_filter.mp xi).2.1.symm.trans (mem_filter.mp xj).2.1
    have ey : F.col i.2 = F.col j.2 :=
      (mem_filter.mp yi).2.1.symm.trans (mem_filter.mp yj).2.1
    exact hij (Prod.ext (F.row_inj ex) (F.col_inj ey))

theorem lower_X (F : Frame) (M : Marks) (a s : ℕ) (z : Grid)
    (hm : Actual d t M) (ha : ∀ k, d k 0 ≤ a+3) :
    3^a < 2 * (X a s d t F z).card ∧
    (s = 0 → 3 * 3^a < 2 * (X a s d t F z).card) := by
  have h := X_card F M a s z hm ha
  have hu := charge_max (p:=3) (a:=a) (hit3 F M a z.1)
  have hg : (∑ i ∈ range (a+1), 3^i) * 2 + 1 = 3^(a+1) := geom_sum_mul_add (2:ℕ) (a+1)
  rw [pow_succ] at hg h
  unfold h135 at h
  split at h <;> omega

theorem lower_Y (F : Frame) (M : Marks) (b s : ℕ) (z : Grid)
    (hm : Actual d t M) (hb : ∀ k, d k 1 ≤ b+2) :
    3 * 5^b < 2 * (Y b s d t F z).card ∧
    (s ≤ 1 → 5 * 5^b < 2 * (Y b s d t F z).card) := by
  have h := Y_card F M b s z hm hb
  have hu := charge_max (p:=5) (a:=b) (hit5 F M b z.2)
  have hv := charge_max (p:=5) (a:=b) (hit15 F M b z)
  have hg : (∑ i ∈ range (b+1), 5^i) * 4 + 1 = 5^(b+1) := geom_sum_mul_add (4:ℕ) (b+1)
  rw [pow_succ] at hg h
  unfold h225 at h
  split at h <;> omega

theorem cell_beats_share (F : Frame) (M : Marks) (a b s : ℕ) (z : Grid)
    (hm : Actual d t M) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    cost s * (3^a * 5^b) < 128 * ((X a s d t F z).card * (Y b s d t F z).card) := by
  obtain ⟨hx,hx'⟩ := lower_X F M a s z hm ha
  obtain ⟨hy,hy'⟩ := lower_Y F M b s z hm hb
  by_cases hs : s = 0
  · have h := Nat.mul_lt_mul_of_lt_of_lt (hx' hs) (hy' (by omega))
    rw [mul_mul_mul_comm,mul_mul_mul_comm 2] at h
    rw [cost,if_pos hs]
    omega
  · have h := Nat.mul_lt_mul_of_lt_of_lt hx hy
    rw [mul_mul_mul_comm 2,mul_left_comm (3^a)] at h
    rw [cost,if_neg hs]
    split <;> omega

theorem window_surplus (a b s : ℕ) (d t : Table n) (F : Frame)
    (hi : Function.Injective d) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    cost s * (3^a * 5^b) < 8 * (window a b s d t F).card := by
  obtain ⟨M,hm⟩ := mark_table d t hi
  have hs : 16 ≤ F.active.card := by
    rw [Frame.active,form_size _ _ _ F.form]
    split <;> decide
  have hh : ∑ _z ∈ F.active, cost s * (3^a * 5^b) <
       ∑ z ∈ F.active, 128 * ((X a s d t F z).card * (Y b s d t F z).card) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      fun z _ => cell_beats_share F M a b s z hm ha hb
  rw [sum_const,smul_eq_mul,← mul_sum,← window_card] at hh
  have h := lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) hh
  omega

theorem realized_geometry (a b s : ℕ) (d t : Table n) (hi : Function.Injective d)
    (hn : ∀ k, d k ≠ 0) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    ∃ F : Frame, Clean d t F ∧ Prepared d t a b s (window a b s d t F) ∧
      cost s * (3^a * 5^b) < 8 * (window a b s d t F).card := by
  obtain ⟨F,hf,_,h⟩ := geometry a b s d t hi hn
  exact ⟨F,hf,h,window_surplus a b s d t F hi ha hb⟩

/-- For every stage one can find a genuinely free point within the
normalized window, including after removing the remaining mixed boxes. -/
theorem free_in_window (a b s : ℕ) (d t : Table n) (hi : Function.Injective d)
    (hn : ∀ k, d k ≠ 0) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    ∃ F : Frame, Clean d t F ∧ Prepared d t a b s (window a b s d t F) ∧
      ∃ z ∈ window a b s d t F, free d t z.1 z.2 := by
  obtain ⟨F,hf,hp,hu⟩ := realized_geometry a b s d t hi hn ha hb
  have hl := budget a b s d t hi ha hb
  have ht : ¬ window a b s d t F ⊆ deleted a b s d t := by
    intro h
    exact not_le_of_gt (hl.trans hu) (Nat.mul_le_mul_left _ (card_le_card h))
  obtain ⟨z,hz,hz'⟩ := not_subset.mp ht
  exact ⟨F,hf,hp,z,hz,outside hp hz hz'⟩
end
end OddCoverShape
#print axioms OddCoverShape.window_card
#print axioms OddCoverShape.realized_geometry
#print axioms OddCoverShape.free_in_window
