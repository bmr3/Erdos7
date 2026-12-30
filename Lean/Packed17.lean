import Init

/-! A vertex table uses 140 unsigned 64-bit fields, in row-major order.
Masks and broadcast shifts keep the fields disjoint. Bounds on the input
and intermediate fields will rule out overflow or underflow. -/
namespace OddCoverPacked
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev B : Nat := 18446744073709551616
abbrev Bias : Nat := 18014398509481984
abbrev Half : Nat := 9223372036854775808

def slot (p i : Nat) := (p >>> (64*i)) % B

def fill (d : Nat) := (2^8960-1)/(B-1) * d
def pattern (s d : Nat) := ((2^8960-1)/(2^(64*(s*d))-1)) * (2^(64*s)-1)

def copy (s y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => y ||| ((copy s y k) <<< (64*s))

def spread (s d a x : Nat) : Nat :=
  copy s ((x >>> (64*(s*a))) &&& pattern s d) d

def bcast (s d a m x : Nat) : Nat := m * spread s d a x + x

def mix (i j k x : Nat) : Nat :=
  bcast 28 5 i 2 (bcast 7 4 j 4 (bcast 1 7 k 4 x))

def slack (a r u : Nat) := fill Bias + u*r - 120000*a

def check (a r u v : Nat) : Bool :=
  (a &&& fill (2^37-1) == a) &&
  (r &&& fill (2^21-1) == r) &&
  decide (u < 1000000000) &&
  ((fill (Half-75*Bias) + mix (v/28%5) (v/7%4) (v%7) (slack a r u)) &&&
    fill Half == fill Half)

end OddCoverPacked
