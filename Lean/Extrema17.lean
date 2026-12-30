import DirectVectors17
import LeafFunds17
import JoinBlend17

/-! Exact uniform ceilings for the supplied vertices. All direct rows
are used. For the secondary rows the cover selects a column, and a test
of the entire unfiltered table would be false. -/
namespace OddCoverVectors
open OddCoverSecondary OddCoverSummary
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def holds (a : Entry) (u : ℕ) := ∀ i < 140,
    120000 * OddCoverPacked.slot (cost a.packed) i ≤ u * OddCoverPacked.slot (funds a.packed) i

lemma holds_iff {a : Entry} {u : ℕ} (h : Attained a) : holds a u ↔ a.info.upper ≤ u := by
  refine ⟨h.sharp u,fun hu i hi => ?_⟩
  exact (h.upper i hi).2.2.trans (Nat.mul_le_mul_right _ hu)

def within (u : ℕ) (a : Entry) := decide (a.info.upper ≤ u)

def reaches (k u : ℕ) (a : Entry) := decide (a.info.key = k ∧ a.info.upper = u)

theorem intermediate_check : vectorMiddle.all (within 999988013) = true ∧
    vectorMiddle.any (reaches 73107 999988013) = true := by decide +kernel

theorem weighted_check : vectorMain.all (within 999999980) = true ∧
    vectorMain.any (reaches ((3*280+187)*140+49) 999999980) = true := by decide +kernel

theorem discarded_count :
    (vectorLeaf.filter fun a => decide (1000000000 < a.info.upper)).length = 74 := by
  decide +kernel

theorem unfiltered_check : vectorLeaf.all (within 1002261919) = true ∧
    vectorLeaf.any (reaches 5282339101 1002261919) = true := by decide +kernel

attribute [local irreducible] vectorMain vectorMiddle vectorLeaf coarseRows

theorem threshold {vs : List Entry} {k u : ℕ} (hv : vs.all verify = true)
    (h : vs.all (within u) = true ∧ vs.any (reaches k u) = true) :
    IsLeast {c : ℕ | ∀ a ∈ vs, holds a c} u := by
  constructor
  · intro a ha
    apply (holds_iff (attained (List.all_eq_true.mp hv _ ha))).mpr
    exact of_decide_eq_true (List.all_eq_true.mp h.1 _ ha)
  · intro c hc
    obtain ⟨a,ha,hx⟩ := List.any_eq_true.mp h.2
    have he : a.info.key = k ∧ a.info.upper = u := of_decide_eq_true hx
    rw [← he.2]
    exact (holds_iff (attained (List.all_eq_true.mp hv _ ha))).mp (hc a ha)

theorem intermediate_max : IsLeast {c : ℕ | ∀ a ∈ vectorMiddle, holds a c} 999988013 :=
  threshold vectorMiddle_ok intermediate_check

theorem weighted_max : IsLeast {c : ℕ | ∀ a ∈ vectorMain, holds a c} 999999980 :=
  threshold vectorMain_ok weighted_check

theorem unfiltered_max : IsLeast {c : ℕ | ∀ a ∈ vectorLeaf, holds a c} 1002261919 :=
  threshold vectorLeaf_ok unfiltered_check

def selectedUpper (u : ℕ) : Prop :=
  ∀ {j h l i : ℕ} {r : Record} {e : OddCoverReserve.Entry} {w : ℕ},
    Chosen j h l i r e w → ∃ a ∈ vectorLeaf, a.info = leafField r (position r i) ∧
      holds a u ∧ ∀ v : Fin 140, OddCoverPacked.slot (funds a.packed) v.val =
        OddCoverWords.funds (OddCoverWords.readAt v.val w)

theorem selected_pass : selectedUpper 999999610 := by
  intro j h l i r e w H
  obtain ⟨a,ha,he,hu,hr⟩ := leaf_attained H.link _ (position_lt H.checked)
  refine ⟨a,ha,he,(holds_iff hu).mpr ?_,hr⟩
  rw [he]
  simp only [leafField,ratio_position]
  refine (of_decide_eq_true H.checked).2.2.trans ?_
  unfold limit
  split_ifs <;> decide

end OddCoverVectors
#print axioms OddCoverVectors.intermediate_max
#print axioms OddCoverVectors.weighted_max
#print axioms OddCoverVectors.unfiltered_max
#print axioms OddCoverVectors.selected_pass
