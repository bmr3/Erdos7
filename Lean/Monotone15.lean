import Offset13

/-! Raising the number M of available slots never decreases the charge
on a surviving pure or non-pure slot. The full variable entry also
increases under injections of slots preserving zero and load. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverHinge OddCoverSplit OddCoverAnalytic
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def piece (k m j x : ℕ) : ℝ :=
  if m < k then (if j = 0 then hinge (k/m) x else blended12 k m x) else hinge 1 x

lemma hinge_le {a b x y : ℕ} (h : b ≤ a) (e : x ≤ y) : hinge a x ≤ hinge b y :=
  Nat.cast_le.mpr (by omega)

lemma div_anti (k : ℕ) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : k/n ≤ k/m := by
  rw [Nat.le_div_iff_mul_le hm]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _)

lemma frac_anti (k : ℕ) {m n : ℕ} (hm : 1 < m) (h : m ≤ n) (e : k/n = k/m) :
    frac12 k n ≤ frac12 k m := by
  have nn : k%n ≤ k%m := by
    have a := Nat.div_add_mod k n
    have b := Nat.div_add_mod k m
    rw [e] at a
    have := Nat.mul_le_mul_right (k/m) h
    omega
  simp only [frac12,if_neg (by omega : n ≠ 1),if_neg (by omega : m ≠ 1)]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr nn) (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : 0 < m-1))
      (Nat.cast_le.mpr (Nat.sub_le_sub_right h 1)))

lemma blend_bounds (k x : ℕ) {m : ℕ} (hm : 0 < m) :
    hinge (k/m+1) x ≤ blended12 k m x ∧ blended12 k m x ≤ hinge (k/m) x := by
  obtain ⟨hf,hg⟩ := frac12_bounds k hm
  have h := hinge_le (Nat.le_succ (k/m)) (Nat.le_refl x)
  have a := mul_nonneg hf (sub_nonneg.mpr h)
  have b := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)
  unfold blended12
  constructor <;> linarith only [a,b]

lemma blend_step (k x : ℕ) {m n : ℕ} (hm : 1 < m) (h : m ≤ n) :
    blended12 k m x ≤ blended12 k n x := by
  rcases (div_anti k (by omega : 0 < m) h).eq_or_lt with e|e
  · have H := mul_nonneg (sub_nonneg.mpr (frac_anti k hm h e))
      (sub_nonneg.mpr (hinge_le (Nat.le_succ (k/m)) (Nat.le_refl x)))
    unfold blended12
    rw [e]
    linarith only [H]
  · exact (blend_bounds k x (by omega : 0 < m)).2.trans
      ((hinge_le e le_rfl).trans (blend_bounds k x (by omega : 0 < n)).1)

lemma piece_nn (k j x : ℕ) {m : ℕ} (hm : 0 < m) : 0 ≤ piece k m j x := by
  unfold piece
  split_ifs
  · exact Nat.cast_nonneg _
  · exact blended12_nn _ _ hm
  · exact Nat.cast_nonneg _

lemma piece_mono (k j : ℕ) {m x y : ℕ} (hm : 0 < m) (h : x ≤ y) :
    piece k m j x ≤ piece k m j y := by
  unfold piece
  split_ifs
  · exact hinge_le le_rfl h
  · obtain ⟨hf,hg⟩ := frac12_bounds k hm
    exact add_le_add (mul_le_mul_of_nonneg_left (hinge_le le_rfl h) (sub_nonneg.mpr hg))
      (mul_le_mul_of_nonneg_left (hinge_le le_rfl h) hf)
  · exact hinge_le le_rfl h

lemma piece_step (k x : ℕ) {m n i j : ℕ} (hi : i < m) (h : m ≤ n)
    (hz : i = 0 ↔ j = 0) : piece k m i x ≤ piece k n j x := by
  have hm : 0 < m := by omega
  unfold piece
  simp only [← hz]
  by_cases hk : m < k
  · rw [if_pos hk]
    by_cases hl : n < k
    · rw [if_pos hl]
      by_cases h0 : i = 0
      · rw [if_pos h0,if_pos h0]
        exact hinge_le (div_anti k hm h) le_rfl
      · rw [if_neg h0,if_neg h0]
        exact blend_step k x (by omega) h
    · rw [if_neg hl]
      have hl' : 1 ≤ k/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hk.le)
      split
      · exact hinge_le hl' le_rfl
      · exact (blend_bounds k x hm).2.trans (hinge_le hl' le_rfl)
  · rw [if_neg hk,if_neg (by omega : ¬ n < k)]

lemma entry_eq (k : ℕ) {m : ℕ} (hm : 0 < m) (Z : ℕ → ℕ) :
    variableEntry k m Z = ∑ j ∈ range m, piece k m j (Z j) := by
  by_cases hk : m < k
  · simp only [variableEntry,piece,if_pos hk]
    rw [← sum_range_add_sum_Ico _ hm, sum_range_one, if_pos rfl]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj =>
      (if_neg (by have := mem_Ico.mp hj; omega : j ≠ 0)).symm)
  · simp [variableEntry,piece,hk]

theorem entry_embed (k : ℕ) {m n : ℕ} (hm : 0 < m) (h : m ≤ n)
    (Z Y : ℕ → ℕ) (f : ℕ → ℕ)
    (hbound : ∀ i < m, f i < n)
    (hinj : Set.InjOn f (range m))
    (hz : ∀ i < m, i = 0 ↔ f i = 0)
    (hload : ∀ i < m, Z i ≤ Y (f i)) :
    variableEntry k m Z ≤ variableEntry k n Y := by
  have hn := hm.trans_le h
  rw [entry_eq k hm,entry_eq k hn]
  have hs : (range m).image f ⊆ range n :=
    image_subset_iff.mpr fun i hi => mem_range.mpr (hbound i (mem_range.mp hi))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
    piece_nn _ _ (Y j) hn))
  rw [sum_image hinj]
  exact sum_le_sum fun j hj =>
    (piece_step k (Z j) (mem_range.mp hj) h (hz j (mem_range.mp hj))).trans
      (piece_mono k (f j) hn (hload j (mem_range.mp hj)))

end
end OddCoverSlots
#print axioms OddCoverSlots.piece_step
#print axioms OddCoverSlots.entry_embed
