import Init
namespace Exact27
abbrev Pair := Nat × Nat
abbrev Line := List Pair
abbrev Packet := Nat × Pair
def pos (t : Packet) := t.1 * t.2.1
def after (t : Packet) := t.1 * t.2.2
def ok (mask d : Nat) := (d &&& mask) == d
def sub (mask x y : Nat) := decide (x ≤ y) && ok mask (y-x)
def test (mask : Nat) (ts : List Packet) (d : Nat) :=
  let s := (ts.map pos).sum
  sub mask s d && ts.all fun z => sub mask (after z) (pos z + (d-s))
def verify (mask : Nat) (rows : List Line) (w : List Nat) (d : Nat) : Bool :=
  rows.all fun r => test mask (w.zip r) d
end Exact27
