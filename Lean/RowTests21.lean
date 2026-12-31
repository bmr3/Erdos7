import RowEval21
import RowResult21

namespace OddCoverBatch21
open OddCoverRows18 OddCoverRows19
noncomputable section

def rowTest (g : ℕ) (b : Fin 2) :=
  (List.range 5).all fun x => rowTotal (rowOpt g b) x == rowResult g b.val x
def rowPair (z : ℕ × ℕ) := rowTest z.1 0 && rowTest z.1 1

end
end OddCoverBatch21
