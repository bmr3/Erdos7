import GlobalCap17
import HighLink17
import PeakCache17
import ResMass17
import QuadMax17
import Selected17

/-! A cost comparison can be certified one tariff at a time. In the
conditioned cases the upper ceilings for the high tariff and the 39
continuation tariffs have an exact sufficiency and necessity criterion.
The marked high price is discounted only after bounding its maximum. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverInteger OddCoverSummary OddCoverPacked
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
variable {F : Frame}

def adjusted (S : Site F) (s : ℕ) (P : Price) (p : Cube) (o : Option Quad) (u : ℕ) :=
  match o with
  | none => u
  | some l => creditCost u (pickup S s P l p)

lemma adjusted_mono (S : Site F) (s : ℕ) (P : Price) (p : Cube) (o : Option Quad)
    {u v : ℕ} (h : u ≤ v) : adjusted S s P p o u ≤ adjusted S s P p o v := by
  cases o with
  | none => exact h
  | some l =>
    simp only [adjusted,creditCost]
    omega

def certifiedBill (S : Site F) (s : ℕ) (p : Cube) (A : PriceArrays) (M : ℕ)
    (j : Quad) (o : Option Quad) (B : ℕ) :=
  ∃ (u : ℕ) (v : Profile15 → ℕ),
    (∀ q, thresholdCheck S s A.high p u q = true) ∧
    (∀ r q, thresholdCheck S s (A.rest r) p (v r) q = true) ∧
    pickup S s A.low j p + adjusted S s A.high p o u + (∑ r, v r) +
      tailBill F.active.card 12 9 M ≤ B

theorem bill_iff (S : Site F) (s : ℕ) (p : Cube) (A : PriceArrays) (M : ℕ)
    (j : Quad) (o : Option Quad) (B : ℕ) :
    billN S s 12 9 (vertexCode p) A M j o ≤ B ↔ certifiedBill S s p A M j o B := by
  have he : higher S s 12 9 (vertexCode p) A.high o =
      adjusted S s A.high p o (peakN S s 12 9 (vertexCode p) A.high) := by
    cases o <;> simp only [higher,adjusted,cap_eq]
  rw [billN,he,cap_eq]
  constructor
  · intro h
    exact ⟨peakN S s 12 9 (vertexCode p) A.high,
      fun r => peakN S s 12 9 (vertexCode p) (A.rest r),
      (peak_le_iff ..).mp le_rfl, fun _ => (peak_le_iff ..).mp le_rfl, h⟩
  · rintro ⟨u,v,hu,hv,h⟩
    have hm := adjusted_mono S s A.high p o ((peak_le_iff ..).mpr hu)
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hm)
      (sum_le_sum fun r _ => (peak_le_iff ..).mpr (hv r))) le_rfl) h

def cachedBase (g : ℕ) (p : Cube) :=
  let F := frame16 (g/560)
  let j := decodeQ16 (g/2%280)
  let W := basicRule F j (g%2) mainW main_small
  costAt W rates16 F 1377820778 j p

theorem base_iff : CostCaps17 rates16 ↔
    ∀ g ∈ groups17, ∀ p : Cube, cachedBase g p ≤ ceilingCost g p := by
  simp only [CostCaps17,baseTable,cachedBase,costAt_eq,massTable_center17]

end
end OddCoverAxes
#print axioms OddCoverAxes.bill_iff
#print axioms OddCoverAxes.base_iff
