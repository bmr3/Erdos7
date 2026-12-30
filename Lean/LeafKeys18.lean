import LeafList18
import AllVectors17

/-! Verify that the key of each secondary entry uniquely locates its vector. -/
namespace OddCoverVectors
open OddCoverSecondary
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000

def keysAt18 (x : Linked18) :=
  (List.range x.1.arity).map (fun k => groupKey18 x * 280 + k)

theorem key_match18 :
    vectorLeaf.map (fun a => a.info.key) = linked18.flatMap keysAt18 := by decide +kernel

theorem short18 : linked18.all (fun x => decide (x.1.arity ≤ 280)) = true := by decide +kernel

attribute [local irreducible] linked18 vectorLeaf

theorem vectorLeaf_unique18 : (vectorLeaf.map (fun a => a.info.key)).Nodup := by
  rw [key_match18]
  have hp : linked18.Pairwise (fun x y => groupKey18 x ≠ groupKey18 y) :=
    List.pairwise_map.mp groupKeys18_nodup
  refine List.nodup_flatMap.mpr ⟨fun x _ => ?_,(List.Pairwise.and_mem.1 hp).imp ?_⟩
  · apply List.Nodup.map (fun i k e => Nat.add_left_cancel e)
    exact List.nodup_range
  · intro x y h z hx hy
    obtain ⟨mx,my,hne⟩ := h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hy
    have h1 := Nat.lt_of_lt_of_le (List.mem_range.mp hi)
      (of_decide_eq_true (List.all_eq_true.mp short18 x mx))
    have h2 := Nat.lt_of_lt_of_le (List.mem_range.mp hk)
      (of_decide_eq_true (List.all_eq_true.mp short18 y my))
    omega

def entryAt18 (key : ℕ) : Entry :=
  (vectorLeaf.find? (fun a => a.info.key == key)).getD ⟨⟨0,0,0⟩,0,0⟩

lemma entryAt18_eq {a : Entry} (ha : a ∈ vectorLeaf) : entryAt18 a.info.key = a := by
  unfold entryAt18
  cases he : vectorLeaf.find? (fun b => b.info.key == a.info.key) with
  | none => exact False.elim (List.find?_eq_none.mp he a ha (by simp))
  | some b =>
    have hb := List.find?_some he
    exact List.inj_on_of_nodup_map vectorLeaf_unique18 (List.mem_of_find?_eq_some he)
      ha (beq_iff_eq.mp hb)

end OddCoverVectors
#print axioms OddCoverVectors.vectorLeaf_unique18
#print axioms OddCoverVectors.entryAt18_eq
