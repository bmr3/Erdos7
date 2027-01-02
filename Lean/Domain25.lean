import PlanLists25
import Packed24

/-! The exact domain is defined by the original 39 tags and the plan lists.
An independent entry must exist for both branches, including the indices
which are subsequently handled with a common mark. -/
namespace OddCoverReplay25
open OddCoverReplay24 OddCoverRows18
set_option maxHeartbeats 25000000
set_option maxRecDepth 60000
set_option Elab.async false

abbrev Key := Nat × Nat × Nat
def addresses (flag : Bool) := (if flag then plain19 else maps18).map Prod.fst
def required (t g : Nat) : Prop :=
  ∃ flag, (t,flag) ∈ OddCoverSum21.tags ∧ g ∈ addresses flag
def flagAt (g : Nat) (b : Bool) := if b then g%560 == 0 else g != 1680 && g != 2240
def outstanding (g : Nat) : List (Nat × Bool) :=
  OddCoverSum21.tags.filter (fun z => flagAt g z.2)
def headers := groups.flatMap fun g =>
  (outstanding g).flatMap fun tag => [(tag.1,g,0),(tag.1,g,1)]
def stamp (e : Entry) : Key := (e.tag,e.g,e.key)
theorem all_groups : ∀ b : Bool, (addresses b).all groups.contains = true := by decide +kernel
theorem active_addresses : ∀ b : Bool, (addresses b).all (fun g => flagAt g b) = true := by decide +kernel
theorem required_mem {t g b : Nat} (hr : required t g) (hb : b < 2) :
    (t,g,b) ∈ headers := by
  obtain ⟨f,hf,hg⟩ := hr
  have h : g ∈ groups := by simpa using List.all_eq_true.mp (all_groups f) g hg
  have h₁ : (t,f) ∈ outstanding g := List.mem_filter.mpr ⟨hf,List.all_eq_true.mp (active_addresses f) g hg⟩
  apply List.mem_flatMap.mpr
  refine ⟨g,h,List.mem_flatMap.mpr ⟨(t,f),h₁,?_⟩⟩
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> simp



def Exhaustive (I : List (List Entry)) : Prop :=
  ∀ t g, required t g → ∀ b < 2, ∃ xs ∈ I, ∃ e ∈ xs, stamp e = (t,g,b)
theorem byStamps (I : List (List Entry))
    (h : (I.flatten.map stamp == headers) = true) : Exhaustive I := by
  intro t g ht b hb
  have he := required_mem ht hb
  rw [← (beq_iff_eq.mp h)] at he
  obtain ⟨e,he,hk⟩ := List.mem_map.mp he
  obtain ⟨xs,hx,h⟩ := List.mem_flatten.mp he
  exact ⟨xs,hx,e,h,hk⟩
end OddCoverReplay25
#print axioms OddCoverReplay25.byStamps
