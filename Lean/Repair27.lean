import LeafBills26

/-! A secondary invoice uses its full high tariff whenever the fixed
components and the high maximum already fit. Only the other visible
columns require the marked comparison. -/
namespace Repair27
open OddCoverTotals25 OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverShape OddCoverLater25 OddCoverPacked OddCoverBridge26
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] rowsLeaf terminal OddCoverVectors.vectorLeaf
  OddCoverVectors.entryAt18 Good Spatial site expanded weightedCost
  high amount limit rates peak commonPart secondOption

def Budget : Prop :=
  ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ k < r.columns.length, ∀ p, r.columns[k]? = some p →
    ∀ v < 140, hiddenCode e r.columns.length = false →
      amount r v + high r v > limit p v →
      7 * amount r v + high r v + 6 * rates 1120 (site e v).highT
        (secondCode e r.columns.length k) ≤ 7 * limit p v

private theorem exact_charge {g : ℕ} {B : WeightedBills} {G : Geometry}
    (h : OddCoverBridge26.Fits g B G) (j q : ℕ) :
    weightedCost g B (decodeQ16 j) (some (decodeQ16 q)) =
      commonPart g j G + peak g G.highT -
        6 * (peak g G.highT - rates g G.highT q) / 7 := by
  have hn := invoice_none h j
  simp only [weightedCost,agree_peak h.2.1,agree_best h.2.1,rates] at hn ⊢
  omega

private theorem arithmetic {x X y Y z c : ℕ} (hx : x ≤ X) (hy : y ≤ Y)
    (h : X+Y > c → 7*X+Y+6*z ≤ 7*c) :
    x+y-6*(y-z)/7 ≤ c := by
  by_cases h₁ : X+Y > c
  · have := h h₁
    omega
  · omega

theorem leaf (h : Budget) {e : Entry} (he : e ∈ terminal)
    {r : Certificate} (hr : r ∈ rowsLeaf) (hid : leafGroup r = terminalId e)
    {k : ℕ} (hk : k < r.columns.length) {v : ℕ} (hv : v < 140)
    (hs : Spatial 1120 e.xi7 e r v) :
    let a := OddCoverVectors.entryAt18 (terminalId e * 280 + k)
    weightedCost 1120 (expanded e v) (decodeQ16 e.xi7) (secondOption e r.columns.length k) ≤
      slot (OddCoverVectors.cost a.packed) v := by
  obtain ⟨_,_,p,_,hi,hw,hb⟩ := secondary_by_key hr he hid hk
  cases hh : hiddenCode e r.columns.length with
  | true =>
    exact hb v hv hs (fun hno => False.elim (Bool.noConfusion (hh.symm.trans hno)))
  | false =>
    obtain ⟨f,hf,hg⟩ := tailSecondary r hr
    have hf' : f = e := terminal_unique hf he ((selected_id hg).symm.trans hid)
    subst f
    have ht := insert_tail hg (paidLeaf r hr).1 _ _ v hv hs
    have hc : commonPart 1120 e.xi7 (site e v) ≤ amount r v := by
      rw [← parts_eq,amount]
      exact sum_bound _ _ _ ht.1
    have hc' := arithmetic hc ht.2 (h e he r hr hid k hk p hi v hv hh)
    dsimp only
    rw [secondOption,if_neg (by simp [hh]),exact_charge (expanded_fits e v _)]
    unfold limit at hc'
    rw [hw] at hc'
    exact hc'

end
end Repair27
#print axioms Repair27.leaf
