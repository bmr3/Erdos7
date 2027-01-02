import Fewer26
import FastMark27
import Batch27
namespace FastMark27
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverReplay24 OddCoverReplay25 CommonCorner26 OddCoverBatch21
def prices (i m : Nat) := ((List.range 141).map fun n => slot (price m n) i).toArray
def cache := ((List.range 195).map fun k => prices (k/5) (Exact27.massAt (k%5))).toArray
def lookup (i m : Nat) :=
  let k := 5*i + Exact27.rank m
  if k < 195 ∧ k/5 = i ∧ Exact27.massAt (k%5) = m then (cache[k]?).getD #[] else prices i m
def mk (e : Entry) (q : Quad) (z : Grid) : Cell :=
  let F := frame16 (e.g/560)
  let p := decodeV16 e.key
  ⟨z.1,z.2,F.block z,1 + (if q.1 = branch z.1 then 1 else 0),
    topX (rowUnit p z) 0,topY (colUnit F.b p z) 0,
    lookup (plane e.tag) (mass e.g z.1 z.2)⟩
def cells (e : Entry) (q : Quad) := (Local25.cells25 e.g).map (mk e q)
def verify (w : Entry × Quad) :=
  let e := w.1
  let q := w.2
  decide (piece e.amounts (quadIndex q) 0 + total q.2 (cells e q) Local25.marks ≤ room e)
end FastMark27
