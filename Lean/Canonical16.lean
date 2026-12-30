import List16
import Relabel16

/-! The original sufficient condition and its restriction to the
explicit list of 40,698 representative keys are equivalent. -/
namespace OddCoverGroups
open Finset OddCoverShape OddCoverMixed OddCoverMargin
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def Primary16 : Prop :=
  ∀ b r c (ha : (b,r,c) ∈ forms), ∀ x ∈ keys16 b r c,
    PrimaryKey15 (canonicalFrame b r c ha) x.1 x.2

theorem primary16_iff : Primary16 ↔ Primary15 := by
  constructor
  · intro h b r c ha v j
    let F := canonicalFrame b r c ha
    obtain ⟨T,hT⟩ := in_keys16 F (vertexCode.symm v) (quadCode.symm j)
    exact T.primary16 _ _ (h b r c ha _ hT)
  · intro h b r c ha x _
    have h' := h b r c ha (vertexCode x.1) (quadCode x.2)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h'
    exact h'

theorem certificate_of_primary16 (h : Primary16) : Certificate15 :=
  certificate_of_primary (primary16_iff.mp h)

theorem direct_of_primary16 (h : Primary16) : Direct14 :=
  direct_of_primary (primary16_iff.mp h)

theorem rank_ten_of_primary16 (h : Primary16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_primary (primary16_iff.mp h) c

end
end OddCoverGroups
#print axioms OddCoverGroups.primary16_iff
#print axioms OddCoverGroups.direct_of_primary16
#print axioms OddCoverGroups.rank_ten_of_primary16
#check OddCoverGroups.rank_ten_of_primary16
