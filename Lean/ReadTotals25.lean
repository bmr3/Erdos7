import Totals25
import Lean.Elab.Term
import Lean.Meta.AppBuilder

/-! A data reader for untrusted certificate proposals. It constructs only
raw Nat literals and list, product, option and certificate constructors.
The proofs are elaborated and checked separately with decide +kernel. -/
namespace OddCoverTotals25
open Lean Meta Elab Term

private def readNat (d : ByteArray) (start count : Nat) : Nat := Id.run do
  let mut x := 0
  for j in [start:start+count] do
    x := x * 256 + d[j]!.toNat
  return x

elab "readTickets25 " f:str : term => do
  let b ← IO.FS.readBinFile f.getString
  let mut cur := 0
  let mut rows : Array Expr := #[]
  let ty := Lean.mkConst ``Nat
  let opt := mkApp (Lean.mkConst ``Option [.zero]) ty
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) ty opt
  while cur < b.size do
    let key := mkRawNatLit (readNat b cur 8)
    let count := readNat b (cur+8) 2
    let peak := mkRawNatLit (readNat b (cur+10) 1120)
    cur := cur+1130
    let mut parts : Array Expr := #[]
    for _ in [:41] do
      parts := parts.push (mkRawNatLit (readNat b cur 1120))
      cur := cur+1120
    let mut cols : Array Expr := #[]
    for _ in [:count] do
      let src := mkRawNatLit (readNat b cur 1120)
      let present := readNat b (cur+1120) 1
      cur := cur+1121
      let mut val := mkApp (Lean.mkConst ``Option.none [.zero]) ty
      if present == 1 then
        val := mkApp2 (Lean.mkConst ``Option.some [.zero]) ty (mkRawNatLit (readNat b cur 1120))
        cur := cur+1120
      cols := cols.push (mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) ty opt src val)
    rows := rows.push (mkApp4 (Lean.mkConst ``Certificate.mk) key peak
      (← mkListLit ty parts.toList) (← mkListLit pair cols.toList))
  if cur != b.size then throwError "invalid certificate length"
  mkListLit (Lean.mkConst ``Certificate) rows.toList

end OddCoverTotals25
