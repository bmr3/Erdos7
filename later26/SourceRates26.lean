import Knobs26
import LaterGeo25

/-! At a later site the marked row, column and block and the two possible
deleted cells determine the layer numerators. Each knob combines all its
hinges before the upward rounding. -/
namespace OddCoverTail26
open OddCoverReserve OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false

def index (s : ℕ) (z : Grid) :=
  ((List.range (size s)).map fun i =>
    let x := cell s i
    4*x.1 + x.2.1).idxOf (4*z.1.val + z.2.val)

def numX (x : ℕ) : ℕ → ℕ
  | 0 => 4-x
  | 1 => 4-3*(x-4)
  | _+2 => 2
def numY (y : ℕ) : ℕ → ℕ
  | 0 => 16-y
  | _+1 => 4

def factor (e : Entry) (vtx u v : ℕ) (z : Grid) :=
  let l := decodeV16 e.first
  let p := decodeV16 vtx
  let j := index e.shape z
  let F := frame16 e.shape
  let x := (if l.1 = z.1 then 2 else 0) + (if e.h = j then 2 else 0) +
    (if p.1 = z.1 then 1 else 0)
  let y := (if l.2.1 = z.2 then 4 else 0) + (if l.2.2 = F.block z then 4 else 0) +
    (if e.l = j then 4 else 0) + (if p.2.1 = z.2 then 1 else 0) +
    (if p.2.2 = F.block z then 1 else 0)
  numX x u * numY y v

def first (b : Bool) (e : Entry) (z : Grid) (n : ℕ) :=
  ((List.finRange 3).map fun k =>
    up (firstRate b k * e.w (index e.shape z) k.val * (n-(k.val+1))) 1000).sum

def continuation (t : ℕ) (e : Entry) (z : Grid) (n : ℕ) :=
  let F := frame16 e.shape
  let x := (decodeQ16 e.xi7).score F z
  let y := if e.extra < 280 then (decodeQ16 e.extra).score F z else 0
  ((List.finRange 3).map fun k =>
    let d := 203-49*k.val
    let m := d - (42*x + 6*y - 49*k.val)
    let raw := ((List.finRange 16).map fun i =>
      (coefficient t k false i * m + coefficient t k true i * d) * (n - (i.val+1))).sum
    up (raw * e.w (index e.shape z) k.val) (1000*d)).sum

def weigh (e : Entry) (vtx : ℕ) (P : Grid → ℕ → ℕ) : Table :=
  fun u v z n => factor e vtx u v z * P z n

def tag (i : Fin 39) := ((OddCoverSum21.tags[i.val]?).getD (0,false)).1

def site (e : Entry) (vtx : ℕ) : Geometry where
  low := weigh e vtx (first false e)
  mid := fun i => weigh e vtx (continuation (tag i) e)
  highT := weigh e vtx (first true e)
  tail := tail e

def body (g j : ℕ) (F : Geometry) :=
  (fun _ : ℕ => rates g F.low j) ::
    ((List.finRange 39).map fun i => rates g (F.mid i))

def Spatial (g j : ℕ) (e : Entry) (r : Certificate) (v : ℕ) :=
  let F := site e v
  covers v (body g j F) (r.parts.take 40) ∧ peak g F.highT ≤ high r v

theorem append_last (v : ℕ) (fs : List OddCoverTotals25.Price) (ws : List ℕ)
    (h : covers v fs ws) (t a : ℕ) (ht : slot (clean a) v = t) :
    covers v (fs ++ [fun _ => t]) (ws ++ [a]) := by
  induction fs generalizing ws with
  | nil =>
    cases ws with
    | nil => exact ⟨fun _ _ => ht.ge, trivial⟩
    | cons => contradiction
  | cons f fs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [covers] at h
      exact ⟨h.1,ih ws h.2⟩

theorem list_last (l : List ℕ) (n : ℕ) (hl : l.length = n+1) :
    l.take n ++ [(l[n]?).getD 0] = l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons x xs =>
      have : xs.length = 0 := Nat.succ.inj hl
      rw [List.length_eq_zero_iff.mp this];rfl
  | succ n ih =>
    cases l with
    | nil => contradiction
    | cons x xs =>
      simp only [List.take_succ_cons,List.cons_append,List.getElem?_cons_succ,ih xs (Nat.succ.inj hl)]

theorem insert_tail {e : Entry} {r : Certificate} {b : Bool} (ht : Good b e r)
    (hl : r.parts.length = 41) (g j v : ℕ) (hv : v < 140) (h : Spatial g j e r v) :
    localFits g j (site e v) r v := by
  refine ⟨?_,h.2⟩
  have hh := append_last v (body g j (site e v)) (r.parts.take 40) h.1
    (tail e) ((r.parts[40]?).getD 0) (ht.2 v hv)
  rw [list_last _ 40 hl] at hh
  exact hh

end
end OddCoverTail26
#print axioms OddCoverTail26.insert_tail
