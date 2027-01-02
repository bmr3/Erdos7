import Select26
import InitialParts25
import BudgetDefs26

/-! Restore the actual minimum over normalized vertices for both types of
jobs. Independent bills require a non-selection proof before transport. -/
namespace OddCoverBridge26
open Finset OddCoverShape OddCoverGroups OddCoverRows18 OddCoverCols20 OddCoverSlots
open OddCoverPacked OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25
noncomputable section
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price selected20 OddCoverSum21.select

theorem pay_eq (r : Profile15) (g : ℕ) (p : Places) :
    OddCoverSum21.budget r g p = budgetAt (code r) g (normalize g) p := by
  change univ.inf' (univ_nonempty : (univ : Finset Places).Nonempty)
    (fun t => ledger r g (if normalize g t = p then t else p)) = _
  simp only [ledger_eq,budgetAt]

def SplitOrigins : Prop :=
  ∀ xs ∈ IndependentData, ∀ e ∈ xs, ∀ j < 140, digit e.aux j = 0 → ∀ b : Fin 2, e.key = b.val →
    branchBill e.g (primary e.tag e.g j) b ≤ bill e.amounts j

theorem common_cap (hp : InitialBills) {r : Profile15}
    {g w : ℕ} (hw : (g,w) ∈ plans19 r) (p : Places) (q : Quad) :
    markedBill g (rate g (lane (slotIndex r)) p) q ≤ OddCoverSum21.budget r g p := by
  have h := budget_bound hp (on_plan hw) (normalize_action g) p
  rw [source] at h
  rw [pay_eq]
  exact (Finset.le_sup (f := markedBill g (rate g (lane (slotIndex r)) p)) (mem_univ q)).trans h

theorem separated_origin (hp : SplitOrigins)
    (hsel : ∀ xs ∈ IndependentData, SelectedBlock xs)
    {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r)
    (p : Places) (hn : (r,g,normalize g p) ∉ selected20) (b : Fin 2) :
    branchBill g (rate g (lane (slotIndex r)) p) b ≤ ledger r g p := by
  obtain ⟨xs,hx,e,he,eq⟩ := allPlans (code r) g (on_plan hw) b.val b.isLt
  simp only [stamp,Prod.mk.injEq] at eq
  obtain ⟨ht,hg,hb⟩ := eq
  have hz : digit e.aux (address p) = 0 := by
    by_contra hne
    have h := hsel xs hx e he _ hne r ht.symm
    rw [normal,hg,decode_address] at h
    exact hn h
  have H := hp xs hx e he (address p) (address_lt p) hz b hb
  have H2 := H.trans ((allIndependent xs hx e he).2 _ (address_lt p) hz)
  rw [ht,hg,primary,source,decode_address] at H2
  rw [ledger_eq]
  exact H2

theorem separate_cap (hp : SplitOrigins)
    (hsel : ∀ xs ∈ IndependentData, SelectedBlock xs)
    {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r)
    {x : Row} {y : VertY} (hx : x ∈ leaders19 g) (hy : y ∈ ys g)
    (hn : (r,g,(x,y)) ∉ selected20) (b : Fin 2) :
    branchBill g (rate g (lane (slotIndex r)) (x,y)) b ≤ OddCoverSum21.budget r g (x,y) := by
  unfold OddCoverSum21.budget
  apply Finset.le_inf'
  intro p _
  split
  · next he =>
    obtain ⟨T,hT⟩ := normalize_action g p
    have ht := T.branch_eq (lane (slotIndex r)) p b
    rw [hT,he] at ht
    rw [← ht]
    exact separated_origin hp hsel hw p (by rwa [he]) b
  · exact separated_origin hp hsel hw (x,y) (by rwa [normalize_fixed hx hy]) b
end
end OddCoverBridge26
#print axioms OddCoverBridge26.common_cap
#print axioms OddCoverBridge26.separate_cap
