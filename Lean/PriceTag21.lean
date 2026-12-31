import FinalSum21
import PriceBasis21

/-! The 39 batch lanes agree in order with the ledger labels, including
the Boolean indicating when to use the zero-address representative. -/
namespace OddCoverBatch21
open Finset OddCoverSlots OddCoverShape OddCoverInteger OddCoverPacked
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

private theorem light_tags : ∀ a b : Fin 7, 0 < b → a ≤ b →
    let m := pairMask (a,b)
    OddCoverSum21.tags[lightIndex m]? = some (m,m % 2 == 1) := by decide +kernel

private theorem rest_tags : ∀ (s : Bool) (i : Fin 6),
    OddCoverSum21.tags[27+6*s.toNat+i.val]? =
    some (OddCoverSum21.residualTag (s,i),s) := by decide +kernel

theorem ledger_lane (r : Profile15) :
    OddCoverSum21.tags[tag r]? = some (OddCoverSum21.label r) := by
  cases r with
  | inl v =>
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp v.property
    simp only [tag,OddCoverSum21.label,OddCoverSum21.tag,fixed18,← he,tagMask_eq]
    exact light_tags a b (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1
  | inr t => exact rest_tags t.1 t.2

end
end OddCoverBatch21
#print axioms OddCoverBatch21.ledger_lane
