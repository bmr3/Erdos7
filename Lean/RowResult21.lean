import Wide21
import RowValues0Data21
import RowValues1Data21
import RowValues2Data21
import RowValues3Data21

namespace OddCoverBatch21

def rowResult (g b x : ℕ) : ℕ :=
  if b < 2 ∧ x < 5 then
    if g < 2033 then
      if g < 1471 then
        rowChunk21_0 g b x
      else
        rowChunk21_1 g b x
    else
      if g < 2543 then
        rowChunk21_2 g b x
      else
        rowChunk21_3 g b x
  else 0

end OddCoverBatch21
