import Complete24
namespace OddCoverReplay24
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000
set_option Elab.async false

theorem entryCounts :
    (IndependentData.map List.length).sum = 11322 ∧
    (CommonData.map List.length).sum = 2808 := by decide +kernel

def family (c : Bool) := if c then CommonData else IndependentData

theorem coversBill (c : Bool) (xs : List Entry) (h : xs ∈ family c)
    (e : Entry) (he : e ∈ xs) {j : Nat}
    (hindex : if c then j < 280 else j < 140 ∧ digit e.aux j = 0) :
    bill e.amounts j ≤ allowance e.tag e.g (if c then e.aux else j) := by
  cases c with
  | false =>
    have hz : j < 140 ∧ digit e.aux j = 0 := hindex
    exact (allIndependent xs h e he).2 j hz.1 hz.2
  | true =>
    have hz : j < 280 := hindex
    have z : e.aux < 140 ∧ ∀ k < 280, bill e.amounts k ≤ allowance e.tag e.g e.aux :=
      (allCommon xs h e he).2
    exact z.2 j hz

/-- The minimum over every fiber is safe once each actual source vertex
has a matching record billed against an allowance no larger than its own. -/
theorem paidAcross {X : Type} (src : X → Nat) (charge : Nat) (c : Bool)
    (hmatch : ∀ x, ∃ xs ∈ family c, ∃ e ∈ xs, ∃ j,
      (if c then j < 280 else j < 140 ∧ digit e.aux j = 0) ∧
      charge ≤ bill e.amounts j ∧ allowance e.tag e.g (if c then e.aux else j) ≤ src x) :
    ∀ x, charge ≤ src x := by
  intro x
  obtain ⟨xs,hx,e,he,j,hj,hb,hs⟩ := hmatch x
  exact Nat.le_trans hb (Nat.le_trans (coversBill c xs hx e he hj) hs)
end OddCoverReplay24
#print axioms OddCoverReplay24.entryCounts
#print axioms OddCoverReplay24.paidAcross
