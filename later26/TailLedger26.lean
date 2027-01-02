import Knobs26
import AllTotals25
namespace OddCoverTail26
open OddCoverTotals25 OddCoverReserve
set_option maxHeartbeats 280000000
set_option maxRecDepth 65000
set_option Elab.async false

def ordinary := Ordinary0Reserve13.entries ++ Ordinary1Reserve13.entries ++
  Ordinary2Reserve13.entries ++ Ordinary3Reserve13.entries ++ Ordinary4Reserve13.entries
def terminal := ProjectionReserve13.entries ++ TerminalReserve13.entries
def intermediate := rowsMiddle.map fun r => midEntry r.key

def matchAll (leaf : Bool) : List Entry → List Certificate → Bool
  | [], [] => true
  | e::es, r::rs => linked leaf e r && matchAll leaf es rs
  | _,_ => false

def Supplied (leaf : Bool) (es : List Entry) (rs : List Certificate) : Prop :=
  ∀ r ∈ rs, ∃ e ∈ es, Good leaf e r

theorem match_ok {leaf : Bool} {es : List Entry} {rs : List Certificate}
    (hm : matchAll leaf es rs = true) : Supplied leaf es rs := by
  induction rs generalizing es with
  | nil => simp [Supplied]
  | cons r rs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [matchAll, Bool.and_eq_true] at hm
      intro y h
      rcases List.mem_cons.mp h with rfl|hy
      · exact ⟨e,List.mem_cons_self,linked_good hm.1⟩
      obtain ⟨a,ha,hh⟩ := ih hm.2 y hy
      exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩

theorem tailMid : Supplied false intermediate rowsMiddle := match_ok (by decide +kernel)
theorem tailSecondary : Supplied true terminal rowsLeaf := match_ok (by decide +kernel)
theorem tailMain : Supplied false ordinary rowsMain := match_ok (by decide +kernel)

end OddCoverTail26
#print axioms OddCoverTail26.tailMid
#print axioms OddCoverTail26.tailSecondary
#print axioms OddCoverTail26.tailMain
