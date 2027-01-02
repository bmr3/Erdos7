import Core27
import EdgeWide26
import ShadowDef26
import Complete24
import PartOrigins25
import Read27

namespace Exact27
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverInteger OddCoverReplay24
open OddCoverReplay25 OddCoverBatch21
set_option maxRecDepth 46000
set_option maxHeartbeats 6000000
set_option Elab.async false

-- mode 0 is the corner. Modes 14 and 1 cover u=1 and u=2..11. Modes 2..13
-- cover the eight positive vertical levels at fixed horizontal depth.
def size (q : Nat) := if q = 0 ∨ q = 14 then 1 else if q = 1 then 10 else 8
def ux (q l : Nat) := if q = 1 then l+2 else if q = 14 then 1 else q-2
def vy (q l : Nat) := if q < 2 ∨ q = 14 then 0 else l+1
def count (q : Nat) := if q = 0 then 140 else if q = 1 ∨ q = 14 then 28 else if q = 2 then 5 else 1
def start (q : Nat) := if q = 0 then 0 else if q = 1 ∨ q = 14 then 140 else if q = 2 then 168 else 170+q
def target (q i : Nat) := decodeV16 (if q = 2 then 28*i else i)
def rank (m : Nat) := m / 35
def massAt (n : Nat) : Nat := match n with
  | 0 => 0 | 1 => 35 | 2 => 77 | 3 => 119 | _ => 154

abbrev Book := Array Pair
abbrev Caps := Array Nat

def big (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (f n <<< (4992*n)) + big f n

def priceAt (q m t l : Nat) (extra : Bool) :=
  let u := ux q l
  let v := vy q l
  let n := Panel26.arg u t v
  price m (if extra then n+(u+1)*(v+1) else n)

def entry (q m t : Nat) : Pair :=
  (big (fun l => priceAt q m t l false) (size q),
   big (fun l => priceAt q m t l true) (size q))

def book : Book := ((List.range (15*60)).map fun n =>
  entry (n/60) (massAt (n/12%5)) (n%12)).toArray

def pair (T : Book) (q m t : Nat) : Pair := (T[60*q+12*rank m+t]?).getD (0,0)
def layer (T : Book) (q g : Nat) (b : Fin 2) (s : Places) (z : Grid) :=
  pair T q (mass g z.1 z.2) (Masked26.code g b s z)

def offsets (g q i : Nat) (z : Grid) :=
  factor (frame16 (g/560)) (target q i) (ux q 0) (vy q 0) z
def cap (D : Caps) (b : Fin 2) (q i : Nat) :=
  let d := (D[184*b.val + start q + i]?).getD 0
  if q = 14 then d % (2^4992) else if q = 1 then d >>> 4992 else d

def mask := units EdgeWide26.width * EdgeWide26.U
def packetOK (p : Pair) := EdgeWide26.fits p.1 && EdgeWide26.fits p.2

def audit (T : Book) (q g : Nat) (b : Fin 2) (D : Caps) :=
  let xs := Local25.cells25 g
  let rows := Local25.marks.map fun s => xs.map (layer T q g b s)
  rows.all (fun r => r.all packetOK) &&
    (List.range (count q)).all fun i =>
      let w := xs.map (offsets g q i)
      w.all (fun k => decide (k ≤ 64)) && verify mask rows w (cap D b q i)

def check (T : Book) (g : Nat) (D : Caps) :=
  decide ((Local25.cells25 g).length ≤ 20) && Masked26.valid g &&
  (List.range 15).all fun q => (List.finRange 2).all fun b => audit T q g b D
end Exact27
