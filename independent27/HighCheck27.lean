import HighCore27
import Stage26
namespace High27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26

def make (e : Entry) (i : ℕ) (z : Grid) : C :=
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
    ((List.range 141).map (first true e z)).toArray⟩
def cells (e : Entry) (v : ℕ) := (Local25.cells25 1120).map (make e v)
def todo (e : Entry) (r : Certificate) (v : ℕ) :=
  let a := amount r v
  let h := high r v
  ((List.range r.columns.length).filterMap fun k =>
    (r.columns[k]?).bind fun p =>
      if a+h > limit p v then some (secondCode e r.columns.length k,limit p v) else none)
def row (e : Entry) (r : Certificate) (v : ℕ) :=
  let ks := todo e r v
  if ks.isEmpty then true else
    let xs := cells e v
    let a := amount r v
    let h := high r v
    ks.all fun k => passes (decodeQ16 k.1) xs Local25.marks a h k.2
def tasks := (terminal.zip rowsLeaf).flatMap fun z =>
  if hiddenCode z.1 z.2.columns.length then [] else
    (List.range 140).map fun v => (z.1,z.2,v)
def part (i : ℕ) := tasks.filter fun z => z.2.2%8 == i
def verify (w : Entry × Certificate × ℕ) := row w.1 w.2.1 w.2.2
end High27
