import Plan18

/-! Applying the row maps to the original maximum requires the six
local tests on the actual weighted prices, for the indicated exchanges. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked OddCoverInteger OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
attribute [local irreducible] reps18 maps18

theorem original_count : maps18.length * 5 * 5 = 5175 := by
  have h := congrArg List.length map_keys
  rw [List.length_map,reps18_counts.1] at h
  rw [h]

theorem has_map {g : ℕ} (hg : g ∈ reps18) : ∃ w, (g,w) ∈ maps18 := by
  rw [← map_keys] at hg
  obtain ⟨⟨k,w⟩,hm,hk⟩ := List.mem_map.mp hg
  exact ⟨w,by simpa only [← hk] using hm⟩

def Dominates (g : ℕ) (x i j : Row) :=
  j ≠ x ∧ branch i = branch j ∧ ∀ c, mass g i c ≤ mass g j c

theorem substitute {g w : ℕ} (hw : (g,w) ∈ maps18) (x i : Row)
    (hi : i ∉ (kept w x).toFinset) :
    moveTo w x i ∈ (kept w x).toFinset ∧ Dominates g x i (moveTo w x i) := by
  have h := List.all_eq_true.mp map_allowed (g,w) hw
  simp only [allowed,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at h
  simp only [kept,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq] at hi ⊢
  rcases h x i with he|⟨⟨⟨he,hx⟩,hb⟩,hc⟩
  · exact (hi he.symm).elim
  · exact ⟨he,by simpa using hx,hb,hc⟩

def PriceTests (g : ℕ) (P : Price) (t : Places) :=
  ∀ i j, i ≠ j → Dominates g t.1 i j → ∀ u < 12, ∀ v < 9,
    let F := frame16 (g/560)
    Six F (weighted (leadingSite F t) 0 (vertexCode t) P u v) u v i j

theorem restricted {g w : ℕ} (hw : (g,w) ∈ maps18) (P : Price) (t : Places)
    (ht : PriceTests g P t) :
    rawPeak (frame16 (g/560)) 12 9 P t =
    (univ.filter fun q : Quad => q.2.1 ∈ (kept w t.1).toFinset).sup
      (fun q => rawShort (frame16 (g/560)) 12 9 P q t) := by
  apply prune_six
  intro i hi
  obtain ⟨hj,hd⟩ := substitute hw t.1 i hi
  exact ⟨_,hj,hd.2.1,ht _ _ (by intro he; apply hi; rw [he]; exact hj) hd⟩

end
end OddCoverRows18
#print axioms OddCoverRows18.restricted
