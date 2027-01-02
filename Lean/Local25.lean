import PermCert25
import PackedTransport25
/-! Kernel evaluator for all 39 prices in a single natural number.
For fixed mark s, S is the sum before concentration. A claimed cap D
works if S ≤ D and at every cell, new ≤ old + (D - S) in every lane.
This avoids computing a packed maximum and does not require convexity. -/
namespace Local25
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open OddCoverBatch21 OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false

abbrev U : ℕ := 18446744073709551615
def fits (x : ℕ) := (x &&& (units 39 * U)) == x
def subok (x y : ℕ) := decide (x ≤ y) && fits (y-x)
def cells25 (g : ℕ) := ((List.finRange 5).flatMap fun i =>
  (List.finRange 4).map fun j => (i,j)).filter (fun z => decide (present (frame16 (g/560)) z.1 z.2))
def packed (g : ℕ) (p : Places) (b : Fin 2) (u v : ℕ) (s : Places) (z : Grid) :=
  let F := frame16 (g/560)
  let k := factor F p u v z
  let m := mass g z.1 z.2
  let x := base F b u v s z
  (k,price m x,price m (x+(u+1)*(v+1)))
abbrev Triple := ℕ × ℕ × ℕ
def before (t : Triple) := t.1 * t.2.1
def after (t : Triple) := t.1 * t.2.2
def small (t : Triple) := decide (t.1 ≤ 64) && fits t.2.1 && fits t.2.2
def checkBill (xs : List Triple) (D : ℕ) :=
  let S := (xs.map before).sum
  decide (xs.length ≤ 20) && xs.all small && subok S D &&
    xs.all fun t => subok (after t) (before t + (D-S))
def marks := (List.range 140).map decodeV16
def scan (g : ℕ) (p : Places) (b : Fin 2) (u v D : ℕ) :=
  marks.all fun s => checkBill ((cells25 g).map (packed g p b u v s)) D
end
end Local25
