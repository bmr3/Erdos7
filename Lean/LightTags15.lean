import LastTag15

/-! Exactly 27 normalized profiles with a nontrivial digit after seven
and at most two total exponent units. A repeated index represents a
single unit. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def lightPairs : Finset (Fin 7 × Fin 7) :=
  univ.filter fun p => p.1 ≤ p.2 ∧ 0 < p.2

def lightVec (p : Fin 7 × Fin 7) : Tail7 :=
  fun i => if i = p.1 ∨ i = p.2 then 1 else 0

def lightTags : Finset Tail7 := lightPairs.image lightVec

lemma lightPairs_inj : Set.InjOn lightVec lightPairs := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  change (a,b) ∈ lightPairs at hp
  change (c,d) ∈ lightPairs at hq
  unfold lightPairs at hp hq
  have h1 : a ≤ b := (mem_filter.mp hp).2.1
  have h2 : c ≤ d := (mem_filter.mp hq).2.1
  have h (i : Fin 7) : (i = a ∨ i = b) ↔ (i = c ∨ i = d) := by
    have hi := congrFun he i
    simp only [lightVec] at hi
    split_ifs at hi <;> omega
  have ha := (h a).mp (Or.inl rfl)
  have hb := (h b).mp (Or.inr rfl)
  have hc := (h c).mpr (Or.inl rfl)
  have hd := (h d).mpr (Or.inr rfl)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem lightTags_card : lightTags.card = 27 := by
  rw [lightTags,card_image_of_injOn lightPairs_inj]
  decide +kernel

lemma light_mem_pair (v : Tail7) (i j : Fin 7) (hj : 0 < j)
    (h : ∀ r, v r = if r = i ∨ r = j then 1 else 0) : v ∈ lightTags := by
  rcases le_total i j with he|he
  · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he,hj⟩,(funext h).symm⟩
  · refine mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,he,hj.trans_le he⟩,?_⟩
    funext r
    simp only [lightVec,h,or_comm]

lemma light_mem (v : Tail7) (j : Fin 7) (hj : 0 < j) (hv : v j = 1)
    (hs : ∑ i, v i ≤ 2) : v ∈ lightTags := by
  by_cases h : ∃ i, i ≠ j ∧ 0 < v i
  · obtain ⟨i,hi,hip⟩ := h
    have h' : v i + v j ≤ 2 := by
      have hf := (sum_le_sum_of_subset (subset_univ ({i,j} : Finset (Fin 7))) (f:=v)).trans hs
      simpa [hi] using hf
    refine light_mem_pair v i j hj fun r => ?_
    by_cases hr : r = i ∨ r = j
    · rw [if_pos hr]
      rcases hr with rfl|rfl <;> omega
    · rw [if_neg hr]
      obtain ⟨hri,hrj⟩ := not_or.mp hr
      have hf := (sum_le_sum_of_subset (subset_univ ({r,i,j} : Finset (Fin 7))) (f:=v)).trans hs
      simp [hri,hrj,hi] at hf
      omega
  · refine light_mem_pair v j j hj fun r => ?_
    by_cases hr : r = j
    · simp [hr,hv]
    · have hz : v r = 0 := Nat.eq_zero_of_not_pos fun hp => h ⟨r,hr,hp⟩
      simp [hr,hz]

lemma norm_tail (v : Tail7) (hd : ¬ dormant (tailDigits v)) :
    v 0 = lastTag v 0 ∧ normDigits (tailDigits v) = tailDigits (lastTag v) := by
  have h := (digits_last 1 v).1
  simp only [allDigits,normDigits,if_neg (fun h => hd h.1 : ¬(dormant (tailDigits v) ∧ 0 < v 0)),
    List.cons.injEq,Digit.mk.injEq,true_and] at h
  exact h

lemma lastIdx_pos (v : Tail7) (hd : ¬ dormant (tailDigits v)) :
    0 < lastIdx v ∧ lastTag v (lastIdx v) = 1 := by
  have hv : 0 < lastIdx v ∧ 0 < v (lastIdx v) := by
    simp only [tailDigits,dormant_cons,dormant_nil,and_true] at hd
    unfold lastIdx
    split_ifs <;> constructor <;> first | decide | omega
  rw [lastTag,if_pos rfl,min_eq_left (Nat.succ_le_of_lt hv.2)]
  exact ⟨hv.1,rfl⟩

theorem lastTag_light (v : Tail7) (hd : ¬ dormant (tailDigits v))
    (hs : v 0 + ((normDigits (tailDigits v)).map Digit.e).sum ≤ 2) :
    lastTag v ∈ lightTags := by
  obtain ⟨hj,hv⟩ := lastIdx_pos v hd
  obtain ⟨he,hn⟩ := norm_tail v hd
  refine light_mem _ _ hj hv ?_
  rw [he,hn] at hs
  simp [tailDigits] at hs
  rw [Fin.sum_univ_seven]
  omega

theorem exists_lightTag (v : Tail7) (hd : ¬ dormant (tailDigits v))
    (hs : v 0 + ((normDigits (tailDigits v)).map Digit.e).sum ≤ 2) :
    ∃ u ∈ lightTags, v 0 = u 0 ∧ normDigits (tailDigits v) = tailDigits u :=
  ⟨lastTag v,lastTag_light v hd hs,norm_tail v hd⟩

end
end OddCoverSlots
#print axioms OddCoverSlots.lightTags_card
#print axioms OddCoverSlots.exists_lightTag
