import Std

/-! Five secondary records indexed by the 49-mark. The argument converts
    exact debits to a common ratio floor and checks the sparse exceptions.
    The relationship of the packed data to the spatial maximum is external. -/
namespace OddCoverDiscount24
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option Elab.async false

def budget (u r : Nat) := (u*r)/120000
def due (base peak mark : Nat) := base + (peak - 6*(peak-mark)/7)

theorem fits (cost u r : Nat) :
    120000 * cost ≤ u*r ↔ cost ≤ budget u r := by
  unfold budget
  omega

theorem scaled (base peak mark : Nat) (h : mark ≤ peak) (t : Nat) :
    due base peak mark ≤ t ↔ 7*base + peak + 6*mark ≤ 7*t := by
  unfold due
  omega

/-- A checked upper invoice b and upper peak m suffice. Only the vertices
    exceeding the common floor require inspection of the selected marks. -/
theorem discharge (base peak mark b m u r : Nat)
    (hp : peak ≤ m) (hm : mark ≤ peak) (hb : base + m ≤ b)
    (check : budget u r < b → 7*b + 6*mark ≤ 7*budget u r + 6*m) :
    120000 * due base peak mark ≤ u*r := by
  rw [fits,scaled base peak mark hm]
  by_cases h : budget u r < b
  · have := check h
    omega
  · omega

def exceptions (word u : Nat) :=
  (List.range 140).filter fun v =>
    let pair := word >>> (64*v)
    decide (budget u (pair % 2097152) < (pair >>> 21) % 137438953472)

end OddCoverDiscount24
#print axioms OddCoverDiscount24.discharge

namespace OddCoverDiscount24
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option Elab.async false

structure Slice where
  j : Nat
  h : Nat
  l : Nat
  word : Nat
  mask : Nat
  credits : List (Nat × Nat)

namespace Slice
def rate (s : Slice) :=
  if s.j = 11 then 999997184 else if s.j = 151 then 999975870 else 999999610
def count (s : Slice) :=
  ((List.range 280).filter fun i => s.mask.testBit i).length
def amount (s : Slice) (v : Nat) := (s.word >>> (64*v+21)) % 137438953472
def reserve (s : Slice) (v : Nat) := (s.word >>> (64*v)) % 2097152
def threshold (s : Slice) (v : Nat) := budget s.rate (s.reserve v)
def credit (s : Slice) (v i : Nat) :=
  let packed := ((s.credits.find? fun p => p.1 == v).getD (0,0)).2
  (packed >>> (32*i)) % 4294967296

def valid (s : Slice) :=
  (List.range 140).all fun v =>
    decide (s.amount v ≤ s.threshold v) ||
    (List.range 280).all fun i =>
      !s.mask.testBit i || decide (s.amount v ≤ s.threshold v + s.credit v i)

theorem discharge_selected (s : Slice) (verified : s.valid = true)
    {v i : Nat} (hv : v < 140) (hi : i < 280) (sel : s.mask.testBit i = true)
    {base peak mark m : Nat} (hp : peak ≤ m) (hm : mark ≤ peak)
    (hb : base+m ≤ s.amount v)
    (charge : s.threshold v < s.amount v → 7 * s.credit v i + 6*mark ≤ 6*m) :
    120000 * due base peak mark ≤ s.rate * s.reserve v := by
  apply discharge _ _ _ _ _ _ _ hp hm hb
  intro h
  have h' : s.threshold v < s.amount v := h
  have hz := List.all_eq_true.mp verified v (List.mem_range.mpr hv)
  simp only [decide_eq_false (Nat.not_le.mpr h'), Bool.false_or] at hz
  have hy := List.all_eq_true.mp hz i (List.mem_range.mpr hi)
  have hu : s.amount v ≤ s.threshold v + s.credit v i := by simpa [sel] using hy
  have hc := charge h'
  unfold threshold at hu
  omega

end Slice
end OddCoverDiscount24
#print axioms OddCoverDiscount24.Slice.discharge_selected
