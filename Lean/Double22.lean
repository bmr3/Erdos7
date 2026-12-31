import Std

/-!
Finite arithmetic for the double-cofactor argument in note/Double22.md.
This file checks a recurrence, its ratios, a split of the cofactors and
the sum of rounded upper bounds. It does not formalize the probability
argument or imply rank ten in Lean.
-/
namespace OddCoverDouble22

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def prime (i : Nat) : Nat :=
  match i with
  | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 17 | 4 => 19 | 5 => 23 | _ => 29

def bits (a : Nat) := (List.range 7).filter fun i => a / 2^i % 2 == 1

def submasks (a : Nat) := (List.range (a+1)).filter fun t => Nat.land a t == t

def rad (s : Nat) := ((bits s).map prime).foldr (· * ·) 1
def denom (s : Nat) := ((bits s).map fun i => prime i - 1).foldr (· * ·) 1

-- A proposed table of B(A) = Z(A) prod_{p in A}(p-1), 32 bits per entry.
def packed : Nat := 857581596694773332078274934119948694659338349482880200846823778426192984609387023212616354038805876411186961311463845818688928312675305030887912926684041492866287773746223940276358507548312870966966570133447953760085958614787915763975112603579072138843224793754705870649082505551254628229789468097331738481015143967148039753888195927488477791018748480373098075394640200160736028918884160919098332763300569777851789098270893613971771270363454738401117127917790896203401744189293953551567029719047393562055768722443293186846581073740922339671194336270188135228904985943568798088961909692977554629883115232063543655664115125889050245932640215181676453213263787715574555627429375092259340796089417164893833688464897947616848926154127833330717217057294354871731417671808555618746631919429508627294221715249410979517729637111514518848440422063477781279952945753601576597219903413412061842509576713048356507594396868749649655101240092934855599149251001497708589709358341060828583533343242424935528932455452980077459431693656084089238062383661776930392169043801086865809029568269796359061995325928732739663860823942847640556082857795798964896336580535784246309212801095807360812007582131313861731710324763873061653856365787881117577117697

def b (a : Nat) := packed / 2^(32*a) % 2^32

def recur (a : Nat) : Bool :=
  if a == 0 then b 0 == 1 else
  let i := Nat.log2 a
  let r := a - 2^i
  0 < b a && b a + 3 * ((submasks r).map b).sum == (prime i - 1) * b r

def ratios (a : Nat) : Bool :=
  (submasks a).all fun s =>
    b a * b (127-s) >= b 127 * b (a-s)

theorem positive_table : (List.range 128).all recur = true ∧
    b 127 = 3526737 ∧ denom 127 = 127733760 := by decide +kernel

theorem ratio_table : (List.range 128).all ratios = true := by decide +kernel

-- R_d = d * b(127) / base(s).
def base (s : Nat) := denom s * b (127-s)
def small (s d : Nat) : Bool := d * b 127 < 40 * base s

-- All but the radical and, for singletons, the square have R_d >= 40.
def splitOK (s : Nat) : Bool :=
  let d := rad s
  let p := prime ((bits s).headD 0)
  let lower := if (bits s).length == 1 then d^3 else d*p
  0 < base s && !(small s lower)

def casesFor (s : Nat) : List (Nat × Nat) :=
  let d := rad s
  let ds := if (bits s).length == 1 then [d,d^2] else [d]
  ((ds.filter (small s)).map fun x => (s,x))

def supports := (List.range 127).map (· + 1)
def short := supports.flatMap casesFor

theorem cofactor_split : supports.all splitOK = true ∧ short.length = 17 := by
  decide +kernel

-- 8*15^h times E[((1+u)(1+v)-h)_+]. The indices start at zero.
def corr (h : Nat) : Nat :=
  ((List.range h).map fun i =>
    ((List.range (h/(i+1))).map fun j =>
      (h - (i+1)*(j+1)) * (15^h / (15*3^i*5^j))).sum).sum

def momentN (h : Nat) := 15*15^h + 64*corr h - 8*h*15^h
def momentD (h : Nat) := 8*15^h
def ceilDiv (n d : Nat) := (n+d-1)/d
def scale : Nat := 1000000000

def cut (d : Nat) : Nat :=
  match d with
  | 7 => 3 | 11 => 5 | 13 => 6 | 17 => 8 | 19 => 10 | 23 => 12
  | 29 => 18 | 49 => 8 | 77 => 8 | 91 => 9 | 119 => 12 | 121 => 35
  | 133 => 15 | 143 => 21 | 161 => 18 | 187 => 32 | 203 => 24 | _ => 0

def threshold (s d : Nat) := 3 + ceilDiv (d * b 127) (base s)

def goodCut (x : Nat × Nat) : Bool :=
  0 < cut x.2 && cut x.2 < threshold x.1 x.2

def contribution (x : Nat × Nat) :=
  let h := cut x.2
  ceilDiv (scale * momentN h) (momentD h * (threshold x.1 x.2 - h))

def headPrice := (short.map contribution).sum
def tailPrice :=
  ceilDiv (scale * 5 * momentN 35 * ((List.range 127).map b).sum)
    (momentD 35 * b 127)

theorem valid_cuts : short.all goodCut = true := by decide +kernel

theorem bound : 60 * (headPrice + tailPrice) < 13 * scale := by decide +kernel

theorem rounded_values : headPrice = 216204462 ∧ tailPrice = 259357 := by
  decide +kernel

-- An obstruction to extending the *two-copy* positivity assertion from
-- three exterior primes to eight. Each (q,s) means X = s/q.
def polynomial : List (Int × Int) → List Int
  | [] => [1]
  | (q,s)::xs =>
    let prev := polynomial xs
    List.zipWith (· + ·) ((prev.map (q * ·)) ++ [0]) (0 :: prev.map (s * ·))

def outer : List (Int × Int) :=
  [(125,31),(49,8),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]

def twoCopy := ([1,-2,2,2,-6,-14,26,178,90] : List Int)

theorem negative_example :
    (List.zipWith (· * ·) twoCopy (polynomial outer)).sum = -908932647 ∧
    (outer.map Prod.fst).foldr (· * ·) 1 = 188699385875 := by decide +kernel

#print axioms negative_example
#print axioms rounded_values
#print axioms positive_table
#print axioms ratio_table
#print axioms cofactor_split
#print axioms valid_cuts
#print axioms bound
end OddCoverDouble22
