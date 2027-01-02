import HighCore27
import Stage26

namespace Spatial27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open High27

abbrev Curve := Grid → ℕ → ℕ
abbrev Cache := Array (Array ℕ)
def cache (T : Curve) : Cache := ((List.range 20).map fun k =>
  ((List.range 141).map (T (⟨k/4%5,by omega⟩,⟨k%4,by omega⟩))).toArray).toArray
def make (t : Cache) (e : Entry) (i : ℕ) (z : Grid) : C :=
  let l := decodeV16 e.first
  let p := decodeV16 i
  let j := index e.shape z
  let F := frame16 e.shape
  let x := (if l.1 = z.1 then 2 else 0) + (if e.h = j then 2 else 0) +
    (if p.1 = z.1 then 1 else 0)
  let y := (if l.2.1 = z.2 then 4 else 0) + (if l.2.2 = F.block z then 4 else 0) +
    (if e.l = j then 4 else 0) + (if p.2.1 = z.2 then 1 else 0) +
    (if p.2.2 = F.block z then 1 else 0)
  ⟨z.1,z.2,F.block z,branch z.1,numX x 0,numX x 1,numY y 0,
    (t[4*z.1.val+z.2.val]?).getD #[]⟩
def cells (t : Cache) (e : Entry) (v : ℕ) := (Local25.cells25 (560*e.shape)).map (make t e v)
def under (xs : List C) (q : Quad) (d : ℕ) :=
  decide (rangeSum (coarse q xs Local25.marks) ≤ d) ||
  (let t := table q xs Local25.marks
   xs.all fun y => decide (rangeSum (refined q t y) ≤ d))
def low (r : Certificate) :=
  let e := midEntry r.key
  let t := cache (first false e)
  let w := clean ((r.parts[0]?).getD 0)
  (List.range 140).all fun i => under (cells t e i) (decodeQ16 e.xi7) (slot w i)
def pack (i : ℕ) := (rowsMiddle.drop (21*i)).take 21
end Spatial27
