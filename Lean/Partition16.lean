import Scan16

/-! Disjoint partition of the canonical key set into the three price
regimes. The labels alone are certified here. -/
namespace OddCoverShape
open Finset OddCoverReserve
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def hard16 : Finset Id16 := hardKeys.toFinset
def middle16 : Finset Id16 := middleList16.toFinset
def coarse16 : Finset Id16 := labels16 \ (hard16 ∪ middle16)
def ordinary16 : Finset Id16 := (ordinary.map key).toFinset
def special16 : Finset Id16 := {(2,11,47),(2,151,47),(2,207,47)}

attribute [local irreducible] ordinary labels16 middleList16

theorem hard_split16 : hard16 = special16 ∪ ordinary16 := by
  ext x
  simp only [hard16,hardKeys,special16,ordinary16,List.mem_toFinset,List.mem_cons,
    mem_union,mem_insert,mem_singleton,or_assoc]

theorem ordinary_card16 : ordinary16.card = 1900 := by
  have h := hard_unique
  simp only [hardKeys,List.nodup_cons] at h
  exact (List.toFinset_card_of_nodup h.2.2.2).trans
    (by rw [List.length_map,ordinary_size])

theorem special_card16 : special16.card = 3 := by decide +kernel

theorem hard_card16 : hard16.card = 1903 :=
  (List.toFinset_card_of_nodup hard_unique).trans hard_count

theorem ordinary_special_disjoint16 : Disjoint special16 ordinary16 := by
  apply card_union_eq_card_add_card.mp
  rw [← hard_split16,special_card16,ordinary_card16,hard_card16]

attribute [local irreducible] hardKeys

theorem middle_card16 : middle16.card = 209 :=
  (List.toFinset_card_of_nodup (sorted16_ok middle_sorted16).2).trans middle_length16

lemma hard_member16 (k : Id16) (h : k ∈ hard16) :
    k ∈ labels16 ∧ separator16 k = false := by
  have hh := List.all_eq_true.mp hard_checked16 k (List.mem_toFinset.mp h)
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hh
  exact ⟨eligible16_mem k hh.1,hh.2⟩

lemma middle_member16 (k : Id16) (h : k ∈ middle16) :
    k ∈ labels16 ∧ separator16 k = true := by
  have hh := List.all_eq_true.mp middle_checked16 k (List.mem_toFinset.mp h)
  simp only [Bool.and_eq_true] at hh
  exact ⟨eligible16_mem k hh.1,hh.2⟩

theorem hard_middle_disjoint16 : Disjoint hard16 middle16 := by
  refine disjoint_left.mpr (fun k hk hm => ?_)
  have he := (hard_member16 k hk).2.symm.trans (middle_member16 k hm).2
  contradiction

theorem pending_subset16 : hard16 ∪ middle16 ⊆ labels16 :=
  union_subset (fun k hk => (hard_member16 k hk).1) (fun k hk => (middle_member16 k hk).1)

theorem pending_card16 : (hard16 ∪ middle16).card = 2112 := by
  rw [card_union_of_disjoint hard_middle_disjoint16,hard_card16,middle_card16]

theorem coarse_card16 : coarse16.card = 38586 := by
  rw [coarse16,card_sdiff_of_subset pending_subset16,labels16_card,pending_card16]

theorem coarse_disjoint16 : Disjoint coarse16 (hard16 ∪ middle16) :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

theorem partition16 : labels16 = coarse16 ∪ (hard16 ∪ middle16) :=
  (sdiff_union_of_subset pending_subset16).symm

end OddCoverShape
#print axioms OddCoverShape.partition16
#print axioms OddCoverShape.coarse_card16
#print axioms OddCoverShape.middle_card16
#print axioms OddCoverShape.hard_card16
#print axioms OddCoverShape.ordinary_card16
#print axioms OddCoverShape.special_card16
