import MiddleDefs27
import ToLater27

/-! Exact invoices already suffice for Later20. Later21's middle field
uses a different pair of upper estimates. The difference below involves
only low and high, with the usual truncated subtraction in ℕ. -/
namespace OddCoverIntegration27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverSecondary OddCoverVectors OddCoverDirect20
open OddCoverPrefix21 OddCoverClosure21
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] directBill Corner.bill Corner.boundary credit
  High.highBill vectorMiddle pairedMain18

theorem to_later20 (h : Stage26.Bills) : Later20 := later_iff.mpr (to_later18 h)

def exactLowHigh (a : Entry) (p : Places) : ℕ :=
  OddCoverInteger.cap (site a) 0 12 9 (vertexCode p) (tariff a) (markOf a) +
    peakN (site a) 0 12 9 (vertexCode p) (High.upperPrice a)

def cornerLowHigh (a : Entry) (p : Places) : ℕ :=
  min (Corner.boundary a p + credit a)
    (secondSum (site a) 0 12 9 (vertexCode p) (tariff a) (markOf a)) +
    High.highBill a p

def MiddleMargin : Prop :=
  ∀ a ∈ vectorMiddle, ∀ i ∈ keep a (source a), ∀ v : VertY,
    cornerLowHigh a (i,v) - exactLowHigh a (i,v) ≤
      classCap a (source a) i v - directBill a (source a) (i,v)

private theorem sub_bill (x y t s : ℕ) : x + t + s - (y + t + s) = x - y := by omega

theorem exact_gap (a : Entry) (p : Places) :
    Corner.bill a p - directBill a (source a) p = cornerLowHigh a p - exactLowHigh a p := by
  unfold Corner.bill directBill billN
  exact sub_bill _ _ _ _

private theorem budget_gap {x y c : ℕ} (h : y ≤ c) :
    x ≤ c ↔ x - y ≤ c - y := by omega

theorem margin_iff (h : Later20) : Corner.Remaining21 ↔ MiddleMargin := by
  constructor
  · intro hc a ha i hi v
    rw [← exact_gap]
    exact (budget_gap (h.middle a ha i hi v)).mp (hc a ha i hi v)
  · intro hm a ha i hi v
    apply (budget_gap (h.middle a ha i hi v)).mpr
    rw [exact_gap]
    exact hm a ha i hi v

theorem to_later21 (h : Stage26.Bills) (hm : MiddleMargin) : Later21 := by
  have hd := to_later20 h
  exact ⟨(margin_iff hd).mpr hm,hd.ordinary,hd.secondary⟩

end
end OddCoverIntegration27
#print axioms OddCoverIntegration27.to_later20
#print axioms OddCoverIntegration27.exact_gap
#print axioms OddCoverIntegration27.margin_iff
#print axioms OddCoverIntegration27.to_later21
