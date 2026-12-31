import Mixture14

/-! One bit for each group and residual column/block pair. An entry
contains contexts licensing a transfer, possibly to an occupied cell.
No vertex row occurs in the transfer policy. -/
namespace OddCoverBits20
open OddCoverShape OddCoverLive
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev Layers := Bool → Fin 2 → Col → Col → Bool → ℕ
abbrev St := Col → ℕ
abbrev Path := List (Col × Col)

structure Matrix where
  root : ℕ
  lane : Layers
  keep : VertY → ℕ
  cols : Col → Col → ℕ
  blocks : Block → Block → ℕ

def code (y : VertY) := 7*y.1.val + y.2.val

def axis := (List.finRange 4).flatMap fun c => (List.finRange 7).map fun k => (c,k)

lemma in_axis (s : VertY) : s ∈ axis :=
  List.mem_flatMap.mpr ⟨s.1,List.mem_finRange _,List.mem_map.mpr ⟨s.2,List.mem_finRange _,rfl⟩⟩

def contained (x y : ℕ) := x &&& y == x
def anyBit {α : Type} (l : List α) (f : α → ℕ) :=
  l.foldr (fun i a => f i ||| a) 0

lemma contained_sound {x y : ℕ} (h : contained x y = true) {n : ℕ}
    (hn : x.testBit n = true) : y.testBit n = true := by
  have he : x &&& y = x := beq_iff_eq.mp h
  have ha := congrArg (fun a : ℕ => a.testBit n) he
  simpa [Nat.testBit_and,hn] using ha

lemma any_sound {α : Type} {l : List α} {f : α → ℕ} {n : ℕ}
    (h : (anyBit l f).testBit n = true) : ∃ i ∈ l, (f i).testBit n = true := by
  induction l with
  | nil => simp [anyBit] at h
  | cons i l ih =>
    change (f i ||| anyBit l f).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hi|hl
    · exact ⟨i,List.mem_cons_self,hi⟩
    · obtain ⟨j,hj,he⟩ := ih hl
      exact ⟨j,List.mem_cons_of_mem _ hj,he⟩

def arm (b : Fin 2) (k : Block) : Fin 2 := if k.val < 3 + b.val then 0 else 1
def leg (b : Fin 2) (k : Block) : Col :=
  ⟨(k.val + (if k.val < 4*b.val then 0 else 1)) % 4, by omega⟩
def other (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0

def load (b e : Fin 2) (s : VertY) : St := fun c =>
  (if s.1 = c then 1 else 0) +
  (if (e,c) ≠ (b,0) ∧ s.2 = blockNumber b (e,c) then 1 else 0)

def pour (x : St) (i j : Col) : St :=
  fun c => if c = i then 0 else if c = j then x j + x i else x c

def run (M : Matrix) (flat : Bool) (e : Fin 2) (x y : St) : Path → ℕ
  | [] => if (List.finRange 4).all fun c => x c == y c then M.root else 0
  | (i,j)::tail =>
    if i ≠ j ∧ ((x j = 0 ∧ (x i = 1 ∨ x i = 2)) ∨ (x j = 1 ∧ x i = 1)) then
      M.lane flat e i j (x j != 0) &&& run M flat e (pour x i j) y tail
    else 0

def one (i j : Col) : Path := if i = j then [] else [(i,j)]

def options (b e : Fin 2) (s t : VertY) : List Path :=
  let c := s.1
  let d := leg b s.2
  let C := t.1
  let D := leg b t.2
  if arm b s.2 ≠ e ∨ c = d then [one c C]
  else [one c C ++ one d D,one d D ++ one c C,one c D ++ one d C,one d C ++ one c D]

def pass (M : Matrix) (b : Fin 2) (flat : Bool) (s t : VertY) : ℕ :=
  let pay := fun e => anyBit (options b e s t) (run M flat e (load b e s) (load b e t))
  if arm b s.2 = arm b t.2 then pay 0 &&& pay 1 else 0

def checkColumns (M : Matrix) (b : Fin 2) :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    (List.finRange 7).all fun k =>
      contained (M.cols i j) (anyBit (List.finRange 7) fun K => pass M b true (i,k) (j,K))

def checkBlocks (M : Matrix) (b : Fin 2) :=
  (List.finRange 7).all fun k => (List.finRange 7).all fun K =>
    (List.finRange 4).all fun i =>
      contained (M.blocks k K) (anyBit (List.finRange 4) fun j => pass M b true (i,k) (j,K))

def checkTargets (M : Matrix) (b : Fin 2) :=
  axis.all fun s => contained M.root
    (M.keep s ||| anyBit axis fun t =>
      M.keep t &&& M.cols s.1 t.1 &&& M.blocks s.2 t.2 &&& pass M b false s t)

end OddCoverBits20
