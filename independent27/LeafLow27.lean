import SpatialCheck27
namespace Spatial27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
def leafLow (w : Entry × Certificate) :=
  let e := w.1
  let t := cache (first false e)
  let b := clean ((w.2.parts[0]?).getD 0)
  (List.range 140).all fun i => under (cells t e i) (decodeQ16 e.xi7) (slot b i)
def leafPack (i : ℕ) := ((terminal.zip rowsLeaf).drop (18*i)).take 18
end Spatial27
