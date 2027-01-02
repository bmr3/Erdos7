import Choice26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Masked26
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 80000
set_option Elab.async false

def clears (e a : Entry) (x y : ℕ) (q : Quad) (z : Masked26.Case) :=
  decide (x < 140) && decide (y < 140) &&
  ((decodeV16 x).1 == (decodeV16 e.key).1) &&
  ((decodeV16 y).2 == (decodeV16 e.key).2) &&
  ((decodeV16 z.2.1).2 == (decodeV16 e.key).2) &&
  agrees e a x y q.1.val &&
  (z.1 == e.g) && (decodeQ16 z.2.2.1 == q) &&
  decide (piece e.amounts (quadIndex q) 0 + subtotal1 a x y z.2.2.2 ≤ room e)

def discountOne (I : TableOfEntries) (e : Entry) (r : Route26) (k : ℕ) :=
  match quickChoice e.g e.key k with
  | none => false
  | some i =>
    match additions[i]?, pick I (r.1 + (decodeQ16 k).1.val) with
    | some z, some a => clears e a r.2.1 r.2.2.1 (decodeQ16 k) z
    | _, _ => false

def few (I A : TableOfEntries) (R : List (List Route26)) :=
  (A.zip R).flatMap fun z => (z.1.zip z.2).flatMap fun p =>
    ((keep verifiedCaps extraWitness I p.1 p.2).filter
      (fun k => !(discountOne I p.1 p.2 k))).map fun k => (p.1,decodeQ16 k)

def newJobs := few IndependentData CommonData routes
theorem newCount : newJobs.length = 15275 := by decide +kernel
end
end CommonCorner26
#print axioms CommonCorner26.newCount
