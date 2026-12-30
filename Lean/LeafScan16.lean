import LeafData16
/-! Exhaustive tests on the two projection slices and the 868 reduced
terminal states. Non-observed 49 marks require a constant reported bound. -/
namespace OddCoverSecondary
open OddCoverTerminal
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option Elab.async false

def limit (j : ℕ) : ℕ :=
  if j = 11 then 999997184 else if j = 151 then 999975870 else 999999610

lemma limit_le (j : ℕ) : limit j ≤ 999999980 := by
  unfold limit
  split_ifs <;> decide

def Record.ratio (r : Record) (i : ℕ) :=
  if r.arity = 1 then r.packed else (r.packed >>> (32*i)) % 4294967296

def Record.ok (r : Record) (i : ℕ) : Bool :=
  decide (800000 ≤ r.minimum ∧ (r.arity = 1 ∨ (r.arity = 280 ∧ i < 280)) ∧
    r.ratio i ≤ limit r.j)

def projCheck (q : Bool) (i : ℕ) :=
  match projectionRows[prSlot q i]? with
  | none => false
  | some r => r.j == (if q then 151 else 11) && r.h == 17 && r.l == 17 &&
      r.i == prTag q i && r.ok i

def termCheck (a : Leaf) :=
  match terminalRows[a.slot]? with
  | none => false
  | some r => r.j == 207 && r.h == a.h && r.l == a.l && r.i == a.extra && r.ok a.i

theorem leaf_count : projectionRows.length + terminalRows.length = 107 := by decide +kernel

theorem projection_scan (q : Bool) : scan (projCheck q) 280 = true := by
  cases q <;> decide +kernel

theorem terminal_scan : scan (fun b => termCheck (decode b)) 868 = true :=
  by decide +kernel

end OddCoverSecondary
#print axioms OddCoverSecondary.leaf_count
#print axioms OddCoverSecondary.projection_scan
#print axioms OddCoverSecondary.terminal_scan
