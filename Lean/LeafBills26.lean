import LeafMarks26
namespace OddCoverBridge26
open OddCoverTotals25 OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverShape OddCoverLater25 OddCoverPacked
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 35000
set_option Elab.async false
attribute [local irreducible] rowsLeaf terminal OddCoverVectors.vectorLeaf
  OddCoverVectors.entryAt18 Good Spatial site expanded weightedCost

theorem selected_id {r : Certificate} {e : Entry}
    (hg : Good true e r) : leafGroup r = terminalId e := by
  unfold Good at hg
  have h := hg.1
  change r.key = terminalId e * 280 at h
  unfold leafGroup
  omega

theorem secondary_by_key {r : Certificate} (hr : r ∈ rowsLeaf)
    {e : Entry} (he : e ∈ terminal) (hid : leafGroup r = terminalId e)
    {k : ℕ} (hk : k < r.columns.length) :
    let a := OddCoverVectors.entryAt18 (terminalId e * 280 + k)
    a ∈ OddCoverVectors.vectorLeaf ∧ a.info.key = terminalId e * 280 + k ∧
    ∃ p ∈ r.columns, r.columns[k]? = some p ∧ p.1 = a.packed ∧
      ∀ v < 140, Spatial 1120 e.xi7 e r v →
      (hiddenCode e r.columns.length = false →
        rates 1120 (site e v).highT (secondCode e r.columns.length k) ≤ charge r p v) →
      weightedCost 1120 (expanded e v) (decodeQ16 e.xi7)
        (secondOption e r.columns.length k) ≤ slot (OddCoverVectors.cost a.packed) v := by
  obtain ⟨a,ha,haKey,hlookup⟩ := entry_lookup hr hk
  have hb := Nat.lt_of_lt_of_le hk (of_decide_eq_true (List.all_eq_true.mp leaf_length r hr))
  have hq : a.info.key / 280 = leafGroup r := by omega
  have hm : a.info.key % 280 = k := by omega
  obtain ⟨s,hs,f,hf,p,hp,hg,hh,hi,hw,hbill⟩ := secondary_bills a ha
  have hs' : s = r := List.inj_on_of_nodup_map leaf_ids hs hr (hh.trans hq)
  subst s
  have hf' : f = e := terminal_unique hf he ((selected_id hg).symm.trans hid)
  subst f
  rw [hid] at hlookup haKey
  rw [hm] at hi hbill
  have hl : lowMark true a = e.xi7 := by
    change a.info.key / (280*281*18*18) = e.xi7
    rw [haKey]
    exact first_code he k hb
  obtain ⟨hx,hy,hz⟩ := terminal_marks he hid k hb
  rw [hl,hx,hy,hz] at hbill
  dsimp only
  rw [hlookup]
  exact ⟨ha,haKey,p,hp,hi,hw,hbill⟩

end
end OddCoverBridge26
#print axioms OddCoverBridge26.secondary_by_key
