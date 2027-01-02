import LeafKey26
namespace OddCoverBridge26
open OddCoverTotals25 OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverShape OddCoverLater25
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem exact_groups : rowsLeaf.map leafGroup = terminal.map terminalId := by decide +kernel

attribute [local irreducible] rowsLeaf terminal OddCoverVectors.vectorLeaf

theorem terminal_for {r : Certificate} (hr : r ∈ rowsLeaf) :
    ∃! e, e ∈ terminal ∧ terminalId e = leafGroup r := by
  have h := List.mem_map_of_mem (f := leafGroup) hr
  rw [exact_groups] at h
  obtain ⟨e,he,hk⟩ := List.mem_map.mp h
  exact ⟨e,⟨he,hk⟩,fun _ h' => terminal_unique h'.1 he (h'.2.trans hk.symm)⟩

theorem row_for {e : Entry} (he : e ∈ terminal) :
    ∃! r, r ∈ rowsLeaf ∧ leafGroup r = terminalId e := by
  have h := List.mem_map_of_mem (f := terminalId) he
  rw [← exact_groups] at h
  obtain ⟨r,hr,hk⟩ := List.mem_map.mp h
  exact ⟨r,⟨hr,hk⟩,fun _ h' => List.inj_on_of_nodup_map leaf_ids h'.1 hr (h'.2.trans hk.symm)⟩

theorem entry_lookup {r : Certificate} (hr : r ∈ rowsLeaf) {k : ℕ} (hk : k < r.columns.length) :
    ∃ a ∈ OddCoverVectors.vectorLeaf, a.info.key = leafGroup r * 280 + k ∧
      OddCoverVectors.entryAt18 (leafGroup r * 280 + k) = a := by
  have hm : leafGroup r * 280 + k ∈ OddCoverVectors.vectorLeaf.map (fun a => a.info.key) := by
    rw [leaf_order]
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
  obtain ⟨a,ha,hh⟩ := List.mem_map.mp hm
  exact ⟨a,ha,hh,hh ▸ OddCoverVectors.entryAt18_eq ha⟩

def hiddenCode (e : Entry) (arity : ℕ) := arity == 1 && e.extra == 280
def secondCode (e : Entry) (arity k : ℕ) := if arity = 1 then e.extra else k
def secondOption (e : Entry) (arity k : ℕ) :=
  if hiddenCode e arity then none else some (decodeQ16 (secondCode e arity k))

theorem terminal_marks {r : Certificate} {e : Entry}
    (he : e ∈ terminal) (hid : leafGroup r = terminalId e) (k : ℕ)
    (hk : k < 280) :
    suppressed r = hiddenCode e r.columns.length ∧
    markId r k = secondCode e r.columns.length k ∧
    (selectedMark r k).map (fun t => decodeQ16 t.val) =
      secondOption e r.columns.length k := by
  have hx := of_decide_eq_true (List.all_eq_true.mp limits e he)
  have hf : fixMark r = e.extra := by
    change leafGroup r % 281 = _
    rw [hid,terminalId]
    omega
  have hs : suppressed r = hiddenCode e r.columns.length := by rw [suppressed,hf];rfl
  have hm : markId r k = secondCode e r.columns.length k := by rw [markId,hf];rfl
  refine ⟨hs,hm,?_⟩
  unfold selectedMark secondOption
  rw [hs]
  split
  · rfl
  · rename_i h
    have hb : secondCode e r.columns.length k < 280 := by
      unfold secondCode
      split
      · rename_i hv
        have hne : e.extra ≠ 280 := fun hq => h (by simp [hiddenCode,hv,hq])
        omega
      · exact hk
    simp only [Option.map_some,hm,Nat.mod_eq_of_lt hb]

theorem first_code {e : Entry} (he : e ∈ terminal) (k : ℕ) (hk : k < 280) :
    (terminalId e * 280 + k) / (280*281*18*18) = e.xi7 := by
  have hx := of_decide_eq_true (List.all_eq_true.mp limits e he)
  unfold terminalId
  omega

end
end OddCoverBridge26
#print axioms OddCoverBridge26.terminal_for
#print axioms OddCoverBridge26.row_for
#print axioms OddCoverBridge26.entry_lookup
#print axioms OddCoverBridge26.terminal_marks
#print axioms OddCoverBridge26.first_code
