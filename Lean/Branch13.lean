import Reserve13
import Mathlib.Tactic.SplitIfs

/-! Classification of terminal branches. Fix h, l, i as marks of 135, 225
and ξ49. The disjoint codes 0..867 follow the order of leaves.csv. -/
namespace OddCoverTerminal
open OddCoverReserve
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Leaf where
  h : Nat
  l : Nat
  i : Nat

def observed (h l i : Nat) : Leaf :=
  if h = 3 then ⟨3,l,if l = 1 ∨ l = 11 ∨ l = 14 then i else 280⟩
  else ⟨h,17,280⟩

def code (h l i : Nat) : Nat :=
  if h < 3 then h else if 3 < h then h+852 else
  if l < 1 then 3 else if l = 1 then 4+i else
  if l < 11 then l+282 else if l = 11 then 293+i else
  if l < 14 then l+561 else if l = 14 then 575+i else 855

def decode (b : Nat) : Leaf :=
  if b < 3 then ⟨b,17,280⟩ else
  if b = 3 then ⟨3,0,280⟩ else
  if b < 284 then ⟨3,1,b-4⟩ else
  if b < 293 then ⟨3,b-282,280⟩ else
  if b < 573 then ⟨3,11,b-293⟩ else
  if b < 575 then ⟨3,b-561,280⟩ else
  if b < 855 then ⟨3,14,b-575⟩ else
  if b = 855 then ⟨3,15,280⟩ else ⟨b-852,17,280⟩

theorem classification {h l i : Nat} (hh : h < 16) (hl : l < 16) (hi : i < 280) :
    code h l i < 868 ∧ decode (code h l i) = observed h l i := by
  unfold code
  split_ifs <;> constructor
  all_goals first | omega | (simp (disch := omega) only [decode,observed,
    if_pos,if_neg, ite_true, ite_false, true_and, and_true, Leaf.mk.injEq]; try omega)

def high (l : Nat) : List Nat :=
  if l == 1 then
    [151,153,207,209,221,223,235,237,249,251,263,265,277,279]
  else if l == 11 || l == 14 then
    [11,67,151,153,165,167,179,181,193,195,207,209,221,223,235,237,249,251,263,265,277,279]
  else []

def Leaf.extra (a : Leaf) := if (high a.l).contains a.i then a.i else 280

def Leaf.slot (a : Leaf) : Nat :=
  if a.h < 3 then a.h else if 3 < a.h then a.h+73 else
  let base := if a.l < 2 then a.l+3 else if a.l < 12 then a.l+17
    else if a.l < 15 then a.l+39 else 76
  if (high a.l).contains a.i then base + 1 + (high a.l).idxOf a.i else base

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scanned {f : Nat → Bool} {n : Nat} (h : scan f n = true) (b : Nat) (hb : b < n) :
    f b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at h
    by_cases k : b = n
    · exact k.symm ▸ h.1
    · exact ih h.2 (by omega)

def consistent (es : List Entry) (a : Leaf) : Bool :=
  match es[a.slot]? with
  | none => false
  | some e => e.shape == 2 && e.xi7 == 207 && e.first == 47 && e.h == a.h &&
              e.l == a.l && e.extra == a.extra

theorem pick {es : List Entry} (ht : scan (fun b => consistent es (decode b)) 868 = true)
    (h l : Fin 16) (i : Fin 280) :
    let a := observed h.val l.val i.val
    ∃ e, es[a.slot]? = some e ∧ e.shape = 2 ∧ e.xi7 = 207 ∧ e.first = 47 ∧
      e.h = a.h ∧ e.l = a.l ∧ e.extra = a.extra := by
  try dsimp only
  obtain ⟨hb,hc⟩ := classification h.isLt l.isLt i.isLt
  have k := scanned ht _ hb
  try dsimp only at k
  rw [hc] at k
  unfold consistent at k
  split at k
  · contradiction
  · next e he =>
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    exact ⟨e,he,k.1.1.1.1.1,k.1.1.1.1.2,k.1.1.1.2,k.1.1.2,k.1.2,k.2⟩

end OddCoverTerminal
#print axioms OddCoverTerminal.classification
#print axioms OddCoverTerminal.pick

namespace OddCoverTerminal
open OddCoverReserve

/-- The 15 block is determined by its branch. These are the six distinguished
positions of 45 in the normalization used by the finite computation. -/
def pos45 (c : Nat) : Nat × Nat :=
  if c == 0 then (2,0) else if c == 1 || c == 4 then (2,1)
  else if c == 2 then (0,0) else (0,1)

def remain (c r k : Nat) : Bool :=
  !(k == 0 && (decide (2 ≤ r) == large c)) && !((r,k) == pos45 c)

def index (c r k : Nat) : Nat :=
  let middle := if large c then
      (if r < 2 then 4*r+k else 8+3*(r-2)+(k-1))
    else (if r < 2 then 3*r+(k-1) else 6+4*(r-2)+k)
  if middle < hole c then middle else middle-1

def loc (c r k : Nat) : Nat × Nat × Nat :=
  (r,k,if r < 2 then (if large c then k else k-1) else 3+k)

def geomCheck (c r k : Nat) : Bool :=
  !(remain c r k) || (decide (index c r k < size c) && (cell c (index c r k) == loc c r k))

theorem normalized (c : Fin 6) (r : Fin 5) (k : Fin 4)
    (h : remain c.val r.val k.val = true) :
    index c.val r.val k.val < size c.val ∧ cell c.val (index c.val r.val k.val) = loc c.val r.val k.val := by
  have check : scan (fun d => scan (fun a => scan (geomCheck d a) 4) 5) 6 = true := by decide +kernel
  have a := scanned (scanned (scanned check _ c.isLt) _ r.isLt) _ k.isLt
  simpa [geomCheck,h] using a

def siteCheck (c s : Nat) : Bool :=
  let a := cell c s
  decide (a.1 < 5) && decide (a.2.1 < 4) && decide (a.2.2 < 7) &&
  remain c a.1 a.2.1 && (index c a.1 a.2.1 == s)

theorem indices (c : Fin 6) (s : Fin (size c.val)) :
    let a := cell c.val s.val
    a.1 < 5 ∧ a.2.1 < 4 ∧ a.2.2 < 7 ∧ remain c.val a.1 a.2.1 = true ∧
    index c.val a.1 a.2.1 = s.val := by
  have check : scan (fun d => scan (siteCheck d) (size d)) 6 = true := by decide +kernel
  have a := scanned (scanned check _ c.isLt) _ s.isLt
  simp only [siteCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact ⟨a.1.1.1.1,a.1.1.1.2,a.1.1.2,a.1.2,a.2⟩

end OddCoverTerminal
#print axioms OddCoverTerminal.normalized
#print axioms OddCoverTerminal.indices
