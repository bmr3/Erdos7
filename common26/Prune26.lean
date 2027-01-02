import Word26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1600000
set_option Elab.async false

abbrev Route26 := ℕ × ℕ × ℕ × List ℕ
def lowWord := ones 140
def highWord := B^140 * ones 140

def amount (e : Entry) (x y : ℕ) :=
  piece e.amounts x 12 + ((List.range 11).map (fun u => piece e.amounts y (u+1))).sum

def agrees (e a : Entry) (x y b : ℕ) :=
  (a.tag == e.tag) && (a.g == e.g) && (a.key == b) &&
  (digit a.aux x == 0) && (digit a.aux y == 0)

def removed (xs : List ℕ) := positions (xs.map fun k => (k,0,0))
def room (e : Entry) := allowance e.tag e.g e.aux
def corner (e : Entry) := clean ((e.amounts[0]?).getD 0)
def over (e : Entry) (a b : ℕ) (bad : List ℕ) :=
  decide (a ≤ W) && decide (b ≤ W) &&
    lim (corner e + (a*lowWord + b*highWord))
      (room e * ones 280 ||| removed bad)
def usable (e a d : Entry) (x y : ℕ) (bad : List ℕ) :=
  decide (x < 140) && decide (y < 140) &&
  ((decodeV16 x).1 == (decodeV16 e.key).1) &&
  ((decodeV16 y).2 == (decodeV16 e.key).2) &&
  agrees e a x y 0 && agrees e d x y 1 &&
  over e (amount a x y) (amount d x y) bad

def validRoute26 (I : TableOfEntries) (e : Entry) (r : Route26) : Bool :=
  if r.2.1 == 140 then true else
  match pick I r.1, pick I (r.1+1) with
  | some a, some d => usable e a d r.2.1 r.2.2.1 r.2.2.2
  | _, _ => false

def good (I : TableOfEntries) : List Entry → List Route26 → Bool
  | [], [] => true
  | e::es, r::rs => validRoute26 I e r && good I es rs
  | _, _ => false

def countOne (r : Route26) := if r.2.1 == 140 then 280 else r.2.2.2.length
def active26 (r : Route26) (q : Quad) : Prop :=
  r.2.1 = 140 ∨ quadIndex q ∈ r.2.2.2

end
end CommonCorner26
