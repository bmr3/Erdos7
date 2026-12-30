import Extrema17
import Worst17
import Inner17

/-! A sharp envelope for the supplied vectors, including the actual
choice condition on secondary records. It becomes an upper bound on
the prices of the cover once the inner estimates are available. -/
namespace OddCoverVectors
open OddCoverSummary OddCoverPacked OddCoverSecondary
set_option maxHeartbeats 1500000

def allVertices (u : ℕ) : Prop :=
  (∀ x ∈ coarseRows, MixedCap x u) ∧
  (∀ a ∈ vectorMiddle, holds a u) ∧
  (∀ a ∈ vectorMain, holds a u) ∧ selectedUpper u

lemma mono_holds {a : Entry} {u v : ℕ} (h : holds a u) (hu : u ≤ v) :
    holds a v := fun i hi => (h i hi).trans (Nat.mul_le_mul_right _ hu)

theorem global_ceiling17 : IsLeast {u : ℕ | allVertices u} 999999980 := by
  constructor
  · refine ⟨?_,?_,weighted_max.1,?_⟩
    · intro x hx
      exact (mixedCap_iff hx).mpr (((mixedCap_iff hx).mp
        (initial_threshold.1 x hx)).trans (by decide))
    · intro a ha
      exact mono_holds (intermediate_max.1 a ha) (by decide)
    · intro j h l i r e w H
      obtain ⟨a,ha,he,hp,hr⟩ := selected_pass H
      exact ⟨a,ha,he,mono_holds hp (by decide),hr⟩
  · intro u hu
    exact weighted_max.2 hu.2.2.1

theorem predecessor_unsafe : ¬allVertices 999999979 :=
  fun h => absurd (global_ceiling17.2 h) (by decide)

end OddCoverVectors
#print axioms OddCoverVectors.global_ceiling17
#print axioms OddCoverVectors.predecessor_unsafe
#check OddCoverVectors.global_ceiling17
#check OddCoverVectors.rank_ten_of_inner17
