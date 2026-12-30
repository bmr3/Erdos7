import Tracking15

/-! Reindex a variable entry by cofactors, including the padded slots. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverHinge OddCoverSplit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n : ℕ} {d : Table n} {q : Axis (Fin n)}
  {qs : List (Axis (Fin n))} {b : Fin n → ℕ} {m : ℕ} {M K : Finset (Fin n)}

def piece (k m j x : ℕ) : ℝ := if m < k then
  (if j = 0 then hinge (k/m) x else blended12 k m x) else hinge 1 x

lemma piece_one (k j : ℕ) (hm : 0 < m) : piece k m j 1 = 0 := by
  unfold piece
  split
  next h =>
    have he : 1 ≤ k / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using h.le)
    simp [blended12,hinge,Nat.sub_eq_zero_of_le he,
      Nat.sub_eq_zero_of_le (show 1 ≤ k/m+1 by omega)]
  · simp [hinge]

theorem entry_sum (k : ℕ) (hm : 0 < m) (Z : ℕ → ℕ) :
    variableEntry k m Z = ∑ j ∈ range m, piece k m j (Z j) := by
  by_cases hk : m < k
  · have he : range m = insert 0 (Ico 1 m) := by
      ext j
      simp only [mem_range,mem_insert,mem_Ico]
      omega
    rw [he,sum_insert (by simp),variableEntry,if_pos hk]
    refine congrArg₂ (· + ·) (by simp [piece,hk]) (sum_congr rfl ?_)
    exact fun j hj => by simp [piece,hk,show j ≠ 0 by have := (mem_Ico.mp hj).1;omega]
  · simp only [variableEntry,piece,if_neg hk]

def groupCount (d : Table n) (W : Fin n → ℝ) (i : Fin n) :=
  (univ.filter fun l => tail7 d l = tail7 d i ∧ W l = 1).card

lemma live_count (H : Track d (q::qs) m b M) (W : Fin n → ℝ)
    {r : ℕ} {i : Fin n} (hi : live q qs M r i) :
    count q (endpoints q qs univ) b (mask M W) r (b i) = groupCount d W i := by
  unfold count groupCount
  apply congrArg Finset.card
  ext l
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hl,hr,hb,hw⟩
    by_cases h : l ∈ M
    · exact ⟨H.live_inj ⟨h,hl,hr⟩ hi hb,by simpa [mask,h] using hw⟩
    · simp [mask,h] at hw
  · rintro ⟨he,hw⟩
    obtain ⟨hm,hl,hr⟩ := (H.live_iff he r).mpr hi
    exact ⟨hl,hr,(H.respects l i he).1,by simp [mask,hm,hw]⟩

theorem entry_groups (H : Track d (q::qs) m b M) (hk : Reps d K)
    (W : Fin n → ℝ) (r k : ℕ) :
    variableEntry k m (padded q (endpoints q qs univ) b (mask M W) r) =
      ∑ i ∈ K, if live q qs M r i then piece k m (b i) (max 1 (groupCount d W i)) else 0 := by
  let G := K.filter (live q qs M r)
  have hsub : G.image b ⊆ range m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (H.bound i (mem_filter.mp hi).2.1)
  have hinj : Set.InjOn b G := by
    intro i hi l hl he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    exact hk.separates i hi l hl (H.live_inj hi' hl' he)
  rw [entry_sum _ H.pos,← sum_filter,← sum_subset hsub, sum_image hinj]
  · refine sum_congr rfl fun i hi => ?_
    rw [padded,live_count H W (mem_filter.mp hi).2]
  · intro j _ hj
    have h0 : count q (endpoints q qs univ) b (mask M W) r j = 0 := by
      unfold count
      rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro l hl
      obtain ⟨hl,hr,hb,hw⟩ := mem_filter.mp hl
      have hM : l ∈ M := by by_contra hh; simp [mask,hh] at hw
      obtain ⟨i,hi,he⟩ := hk.covers l
      exact hj (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨hi,(H.live_iff he r).mp ⟨hM,hl,hr⟩⟩, (H.respects l i he).1.symm.trans hb⟩)
    rw [padded,h0,show max 1 (0:ℕ) = 1 by decide,piece_one _ _ H.pos]

end
end OddCoverGroups
#print axioms OddCoverGroups.entry_groups
