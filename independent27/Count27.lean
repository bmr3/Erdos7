import HighCheck27
namespace High27
open OddCoverShape OddCoverTotals25 OddCoverBridge26
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
set_option Elab.async false

def workCount := (tasks.map fun w => (todo w.1 w.2.1 w.2.2).length).sum
def zeroCount := (tasks.map fun w => w.2.1.columns.countP fun p =>
  charge w.2.1 p w.2.2 == 0).sum
def zeroSafe := tasks.all fun w =>
  let r := w.2.1
  let v := w.2.2
  let t := amount r v + high r v
  r.columns.all fun p => charge r p v != 0 || decide (t ≤ limit p v)

theorem needed : workCount = 21768 := by native_decide
theorem zeros : zeroCount = 55476 ∧ zeroSafe = true := by native_decide
end High27
#print axioms High27.needed
#print axioms High27.zeros
