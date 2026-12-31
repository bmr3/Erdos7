import FreeData21

/-! Test direct reachability only. There is no partially constrained
projection after relaxing all but the branch within each layer. -/
namespace OddCoverFree21
open OddCoverShape OddCoverBits20
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option Elab.async false

def check (b : Fin 2) (flat : Bool) :=
  axis.all fun s => contained (book b).root
    (targets b flat s ||| anyBit axis fun t =>
      targets b flat t &&& pass (book b) b flat s t)

theorem normal : ∀ b, check b false = true := by decide +kernel
theorem flat : ∀ b, check b true = true := by decide +kernel

theorem route (b : Fin 2) (f : Bool) (n : ℕ) (s : VertY)
    (h : (book b).root.testBit n = true) (hs : (targets b f s).testBit n = false) :
    ∃ t, (targets b f t).testBit n = true ∧
      (pass (book b) b f s t).testBit n = true := by
  have hc : check b f = true := by cases f; exact normal b; exact flat b
  have ht := contained_sound (List.all_eq_true.mp hc s (in_axis s)) h
  rw [Nat.testBit_or,hs,Bool.false_or] at ht
  obtain ⟨t,_,he⟩ := any_sound ht
  rw [Nat.testBit_and,Bool.and_eq_true] at he
  exact ⟨t,he⟩

end OddCoverFree21
#print axioms OddCoverFree21.route
