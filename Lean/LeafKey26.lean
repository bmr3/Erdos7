import LaterBills26
import Mathlib.Data.List.Nodup

namespace OddCoverBridge26
open OddCoverTotals25 OddCoverTail26 OddCoverTail26.OddCoverReserve
set_option maxHeartbeats 38000000
set_option maxRecDepth 50000
set_option Elab.async false

def terminalId (e : Entry) := ((e.xi7*18+e.h)*18+e.l)*281+e.extra
def leafGroup (r : Certificate) := r.key / 280
def codes26 (r : Certificate) :=
  (List.range r.columns.length).map fun k => leafGroup r * 280 + k

theorem leaf_order :
    OddCoverVectors.vectorLeaf.map (fun a => a.info.key) = rowsLeaf.flatMap codes26 :=
  by decide +kernel
theorem leaf_ids : (rowsLeaf.map leafGroup).Nodup := by decide +kernel
theorem leaf_length : rowsLeaf.all (fun r => decide (r.columns.length ≤ 280)) = true :=
  by decide +kernel
theorem terminal_ids : (terminal.map terminalId).Nodup := by decide +kernel
theorem limits : terminal.all (fun e => decide
    (e.shape = 2 ∧ e.first = 47 ∧ e.xi7 < 280 ∧ e.h < 18 ∧ e.l < 18 ∧ e.extra ≤ 280)) = true :=
  by decide +kernel

attribute [local irreducible] rowsLeaf terminal OddCoverVectors.vectorLeaf
theorem terminal_unique {e f : Entry} (he : e ∈ terminal) (hf : f ∈ terminal)
    (h : terminalId e = terminalId f) : e = f :=
  List.inj_on_of_nodup_map terminal_ids he hf h

theorem vector_nodup :
    (OddCoverVectors.vectorLeaf.map (fun a => a.info.key)).Nodup := by
  rw [leaf_order]
  have hp : rowsLeaf.Pairwise (fun x y => leafGroup x ≠ leafGroup y) :=
    List.pairwise_map.mp leaf_ids
  refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, (List.Pairwise.and_mem.1 hp).imp ?_⟩
  · apply List.Nodup.map (fun i k e => Nat.add_left_cancel e)
    exact List.nodup_range
  · intro x y h z hx hy
    obtain ⟨mx,my,hne⟩ := h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hy
    have h1 := Nat.lt_of_lt_of_le (List.mem_range.mp hi)
      (of_decide_eq_true (List.all_eq_true.mp leaf_length x mx))
    have h2 := Nat.lt_of_lt_of_le (List.mem_range.mp hk)
      (of_decide_eq_true (List.all_eq_true.mp leaf_length y my))
    omega
end OddCoverBridge26

namespace OddCoverVectors
set_option Elab.async false
attribute [local irreducible] vectorLeaf
-- Same lookup declaration as LeafKeys18 in the isolated build.
def entryAt18 (key : ℕ) : Entry :=
  (vectorLeaf.find? (fun a => a.info.key == key)).getD ⟨⟨0,0,0⟩,0,0⟩

lemma entryAt18_eq {a : Entry} (ha : a ∈ vectorLeaf) : entryAt18 a.info.key = a := by
  unfold entryAt18
  cases he : vectorLeaf.find? (fun b => b.info.key == a.info.key) with
  | none => exact False.elim (List.find?_eq_none.mp he a ha (by simp))
  | some b =>
    have hb := List.find?_some he
    exact List.inj_on_of_nodup_map OddCoverBridge26.vector_nodup (List.mem_of_find?_eq_some he)
      ha (beq_iff_eq.mp hb)

end OddCoverVectors
#print axioms OddCoverBridge26.terminal_unique
#print axioms OddCoverVectors.entryAt18_eq
