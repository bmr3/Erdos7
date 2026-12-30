import LightEval17
namespace OddCoverLight
open OddCoverInteger
set_option maxHeartbeats 10000000
set_option maxRecDepth 23000

theorem groupD :
    ((indices16.filter present16).filter fun x => decide (x.1.2.val = 6 ∧ 4 ≤ x.1.1.val)).all accepted = true := by
  decide +kernel

end OddCoverLight
