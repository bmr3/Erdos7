import Lean.Elab.Term
import Lean.Meta.AppBuilder

/-! Plain literal reader for proposed upper bounds. Each 64-bit quantity
is embedded in a 128-bit field. No theorem is supplied by the reader. -/
namespace Exact27
open Lean Meta Elab Term
private def number (d : ByteArray) (p n : Nat) : Nat := Id.run do
  let mut w := 0
  for i in [0:n] do
    let mut a := 0
    for k in [0:8] do a := a*256 + d[p+8*i+k]!.toNat
    w := (w <<< 128) + a
  return w

elab "caps27 " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  let mut atByte := 0
  let mut nums := #[]
  for _ in [0:2] do
    for (a,b) in [(140,1),(28,11),(16,8)] do
      for _ in [0:a] do
        nums := nums.push (mkRawNatLit (number bytes atByte (39*b)))
        atByte := atByte + 8*39*b
  if bytes.size != atByte then throwError "Invalid number of bounds"
  mkAppM ``List.toArray #[← mkListLit (mkConst ``Nat) nums.toList]
end Exact27
