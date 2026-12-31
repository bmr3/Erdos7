import Init
/-!
Arithmetic of note/Triple23.md. The 27 distinguished cofactors are indexed by
0..26, the generic contribution by 27. The encoding of the prices is in units
of 1/22680. Only finite arithmetic is certified here.
-/
namespace OddCoverTriple23
set_option maxRecDepth 10000
set_option Elab.async false
set_option maxHeartbeats 5000000

def p : Nat → Nat
  | 0 => 7
  | 1 => 11
  | 2 => 13
  | 3 => 17
  | 4 => 19
  | 5 => 23
  | 6 => 29
  | _ => 1

def special : Nat → Nat
  | 0 => 11
  | 1 => 13
  | 2 => 17
  | 3 => 19
  | 4 => 23
  | 5 => 29
  | 6 => 49
  | 7 => 77
  | 8 => 91
  | 9 => 119
  | 10 => 133
  | 11 => 143
  | 12 => 161
  | 13 => 187
  | 14 => 203
  | 15 => 209
  | 16 => 221
  | 17 => 247
  | 18 => 253
  | 19 => 299
  | 20 => 319
  | 21 => 323
  | 22 => 377
  | 23 => 391
  | 24 => 437
  | 25 => 493
  | 26 => 551
  | _ => 0

def units : Nat := 22680
def terms : Nat → List (Nat × Nat)
  | 0 => [(1,5670)]
  | 1 => [(3,7560)]
  | 2 => [(3,4536)]
  | 3 => [(4,2520), (5,2520)]
  | 4 => [(6,3780)]
  | 5 => [(7,3240)]
  | 6 => [(3,2520)]
  | 7 => [(3,2835)]
  | 8 => [(3,3780)]
  | 9 => [(4,1512), (5,756)]
  | 10 => [(5,2520)]
  | 11 => [(6,1890)]
  | 12 => [(7,2520)]
  | 13 => [(9,1890)]
  | 14 => [(7,2160)]
  | 15 => [(9,2835)]
  | 16 => [(11,1512), (12,504)]
  | 17 => [(11,2520)]
  | 18 => [(12,1890)]
  | 19 => [(13,60), (14,1440)]
  | 20 => [(12,1890)]
  | 21 => [(14,840)]
  | 22 => [(14,1560), (15,440)]
  | 23 => [(18,945)]
  | 24 => [(21,1260)]
  | 25 => [(22,864)]
  | 26 => [(21,1260)]
  | 27 => [(9,2835)]
  | _ => []

def fee (r e : Nat) : Nat :=
  ((terms r).map (fun t => t.2*(e-t.1))).sum
def capScale : Nat := 10^12
def up (m n : Nat) := (m+n-1)/n
def moment (h : Nat) := 44408959543693434626221797629685968893262679217410969336845048183927116735652735788276548240647880058273809321500928070890111467472439516362725631510040248652871152731528876024234793139324749060053121886284849308376954748416510551128617260591239577906532541119250775055722476550857736534261179423874892536923606401704161141072465591035307176316083079282413656645351243187753052225539798796891868532385343899124347321998947641661968688820911336102264997450773141898223744061548898371159630574180115373276153907549557771498525808824806655834099158713449240802364993763513525049692518028071521315990059618395043131955079556280937004064361636113869397256400505608005955407356868308204411994821692401989862828144078060984749354868818258315651482796542091047978882039808 / 2^(40*h) % 2^40

-- For h >= 2, moment h is an upper bound on J_h(1/2,3/4), scaled by 10^12.
def correctMoment (h : Nat) : Bool :=
  let w := 15^h
  let corr := ((List.range h).map fun i =>
    let a := i+1
    let q := h/a
    let t := w/3^a
    4*h*t + (a*(4*q+5)-4*h)*(t/5^q) - 5*a*t).sum
  let z := 15*w + 4*corr - 8*h*w - w/3^(h-1) - w/5^(h-1)
  moment h == up (capScale*z) (8*w)
def tranche (start len : Nat) := (List.range len).all fun i => correctMoment (start+i)

theorem moments2 : tranche 2 8 = true := by decide +kernel
theorem moments10 : tranche 10 8 = true := by decide +kernel
theorem moments18 : tranche 18 8 = true := by decide +kernel
theorem moments26 : tranche 26 8 = true := by decide +kernel
theorem moments34 : tranche 34 8 = true := by decide +kernel
theorem moments42 : tranche 42 8 = true := by decide +kernel
theorem moments50 : tranche 50 8 = true := by decide +kernel
theorem moments58 : tranche 58 6 = true := by decide +kernel

def templates : List (List Nat) := [
  [1, 1, 2, 2, 3, 4, 6],
  [1, 1, 1, 2, 3, 4, 6],
  [1, 1, 1, 1, 2, 2, 3],
  [1, 1, 2, 1, 2, 2, 3],
  [1, 1, 1, 1, 1, 4, 6],
  [1, 1, 1, 2, 2, 2, 4],
  [1, 1, 2, 2, 2, 2, 4],
  [1, 1, 1, 1, 1, 1, 1]]

-- The coordinate maxima of (p-1)/(p-1-3k) are
-- 2, 10/7, 2, 8/5, 2, 11/5, 14/5. Scale by 35.
def base : Nat → Nat
  | 0 => 70 | 1 => 50 | 2 => 70 | 3 => 56 | 4 => 70 | 5 => 77 | _ => 98

def baseOK (i : Nat) : Bool :=
  templates.all fun row =>
    let a := row.getD i 0
    1 ≤ a && a ≤ 6 && (35 * (p i - 1) ≤ base i * (p i - 1 - 3*a)) &&
    35 ≤ base i && base i ≤ 175

theorem base_table : (List.range 7).all baseOK = true := by decide +kernel

-- The three quantities charged are C0, A, B, in units of 10^(-12).
structure Pay where
  c : Nat
  a : Nat
  b : Nat

def combine (u v : Pay) : Pay := ⟨u.c+v.c,u.a+v.a,u.b+v.b⟩
def total (xs : List Pay) := xs.foldr combine ⟨0,0,0⟩
def pay (h n d : Nat) : Pay :=
  if h < 2 || h > 63 || d == 0 then ⟨capScale,capScale,capScale⟩ else
  ⟨up (moment h * n) d, up (capScale*n) (d*4*5^(h-1)),
   up (capScale*n) (d*2*3^(h-1))⟩

def explicitPrice :=
  combine (pay 2 1 3) (total ((List.range 27).map fun i =>
    total ((terms i).map fun t => pay (3+t.1) t.2 units)))

def support (m : Nat) := (List.range 7).filter fun i => (m / 2^i) % 2 == 1
def mulList (xs : List Nat) := xs.foldr (· * ·) 1

def otherPrice (m : Nat) :=
  let s := support m
  let rad := mulList (s.map p)
  let r := if m == 1 then 49 else rad
  let den := mulList (s.map fun i => p i-1)
  let lo := (s.map p).foldr min 100
  let b := (s.map base).foldr min 175
  -- t = 50*C(S)/r = v/w
  let v := 50 * mulList (s.map base) * 175
  let w := (35^s.length) * b * r
  let first := if (List.range 27).any (fun j => special j == r)
    then (⟨0,0,0⟩ : Pay)
    else pay (3+min 60 (8*w/v)) v (8*w)
  let rest := pay (3+min 60 (8*lo*w/v)) (v*(rad-den)) (8*w*den)
  combine first rest


-- Split the support sum into consecutive blocks to bound replay memory.
def priceBlock (j : Nat) : Pay :=
  if j == 0 then explicitPrice else
  total ((List.range (if j==8 then 15 else 16)).map fun k => otherPrice (16*(j-1)+k+1))

def proposal : Nat → Pay
  | 0 => ⟨209266581686,17245423604,62320286836⟩
  | 1 => ⟨23077869261,23378304,633990913⟩
  | 2 => ⟨566984276,44,30690⟩
  | 3 => ⟨304692583,30,8520⟩
  | 4 => ⟨9215041,31,31⟩
  | 5 => ⟨304170967,30,8592⟩
  | 6 => ⟨1403920920,16823,3332461⟩
  | 7 => ⟨4100615,32,32⟩
  | 8 => ⟨2152,30,30⟩
  | _ => ⟨0,0,0⟩

def blockOK (j : Nat) : Bool :=
  let u := priceBlock j
  let v := proposal j
  u.c == v.c && u.a == v.a && u.b == v.b

theorem block0 : blockOK 0 = true := by decide +kernel
theorem block1 : blockOK 1 = true := by decide +kernel
theorem block2 : blockOK 2 = true := by decide +kernel
theorem block3 : blockOK 3 = true := by decide +kernel
theorem block4 : blockOK 4 = true := by decide +kernel
theorem block5 : blockOK 5 = true := by decide +kernel
theorem block6 : blockOK 6 = true := by decide +kernel
theorem block7 : blockOK 7 = true := by decide +kernel
theorem block8 : blockOK 8 = true := by decide +kernel

def globalOK : Bool :=
  let u := total ((List.range 9).map proposal)
  1000000*u.c < 234938*capScale && 4*u.a < 3*capScale && 2*u.b < capScale

theorem global_bound : globalOK = true := by decide +kernel
#print axioms base_table
#print axioms global_bound
end OddCoverTriple23
