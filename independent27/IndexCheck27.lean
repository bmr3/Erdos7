import Recover27
import Reads27x0
import Reads27x1
import Reads27x2
import Reads27x3

namespace Exact27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 OddCoverCols20 CommonCorner26
set_option maxRecDepth 60000
set_option maxHeartbeats 7000000
set_option Elab.async false

def batches := packs0 ++ packs1 ++ packs2 ++ packs3
def indices := batches.flatten.map Prod.fst
theorem allChecks : batches.all (fun ps => ps.all (fun z => check book z.1 z.2)) = true := by
  simp only [batches,List.all_append,checks0,checks1,checks2,checks3,Bool.and_self]
theorem allReads : batches.all (fun ps => ps.all packedLink) = true := by
  simp only [batches,List.all_append,reads0,reads1,reads2,reads3,Bool.and_self]
theorem size_distinct : indices.length = 208 ∧ indices.Nodup := by native_decide
theorem covered : IndependentData.all (fun xs =>
    xs.all fun e => e.g == 0 || indices.contains e.g) = true := by native_decide

end Exact27
#print axioms Exact27.size_distinct
#print axioms Exact27.covered
