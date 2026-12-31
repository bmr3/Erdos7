import MatrixData20
import MargData17

/-! A slice of an integer contains the 28 possible residual pairs for
one address. Local permissions are checked simultaneously on a slice. -/
namespace OddCoverBits20
open OddCoverShape OddCoverLive OddCoverAxes
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def all28 := 0xfffffff
def slice (g w : ℕ) := (w >>> offset g) &&& all28

lemma whole (y : VertY) : all28.testBit (code y) = true := by
  revert y
  decide +kernel

lemma slice_spec (g w : ℕ) (y : VertY) :
    (slice g w).testBit (code y) = w.testBit (offset g + code y) := by
  simp only [slice,Nat.testBit_and,Nat.testBit_shiftRight,whole,Bool.and_true]

def penalty (b e : Fin 2) (c j : Col) :=
  let w : ℕ := 0xfffffffff02fdfffbe06fffdfbc041fdfbffffffffdffd06fefffba020fffbfbe43fdffffffffefdff9010fdfffbe22fffdfbc47ffffffffffffffffe23dfbfff447dfffbf0809ffbf7ffffffffbfc27dfdfff0405dfff7f60bffbffffffffdfbf8203dfbfff607dfffbf40ffffffffffffffffff02fdfffbe06fffdfbc041fdfbffffffffdffd06fefffba020fffbfbe43fdffffffffefdff9010fdfffbe22fffdfbc47ffffffffffffffffe13efdfff827efffbf0405ffdfbffffffffdfc17efdfff0203efffbfa07ffdffffffffffff8003efdfffa07efffffc07ffffffff
  (w >>> (28*(32*b.val+16*e.val+4*c.val+j.val))) &&& all28

theorem penalty_ok (b : Fin 2) (r : Row) (c j : Col) (p : Cube)
    (h : (penalty b (branch r) c j).testBit (code p.2) = true) :
    colUnit b p (r,j) ≤ colUnit b p (r,c) := by
  have ht : ∀ b e c j y, (penalty b e c j).testBit (code y) = true →
      (if y.1 = j then 5 else 0) + (if y.2 = blockNumber b (e,j) then 5 else 0) ≤
      (if y.1 = c then 5 else 0) + (if y.2 = blockNumber b (e,c) then 5 else 0) := by
    decide +kernel
  exact ht _ _ _ _ _ h

def permit (b e : Fin 2) (c j : Col) (a z : ℕ) (flat strong : Bool) :=
  if a ≤ z ∧ (strong = false ∨ a = 0 ∨ a < z ∨ z = 154) then
    if a = 0 ∨ flat = true then all28 else penalty b e c j
  else 0

def localCheck (g : ℕ) (b e : Fin 2) (c j : Col) (a z : ℕ) :=
  let ok := fun f k => contained (slice g ((book b).lane f e c j k)) (permit b e c j a z f k)
  ok true false && ok true true && ok false false && ok false true

lemma localOk (g : ℕ) (b : Fin 2) (r : Row) (c j : Col) (a z : ℕ)
    (p : Cube) (flat : Bool) (k : ℕ) (hc : localCheck g b (branch r) c j a z = true)
    (ht : ((book b).lane flat (branch r) c j (k != 0)).testBit (offset g + code p.2) = true) :
    a ≤ z ∧ (a = 0 ∨ flat = true ∨ colUnit b p (r,j) ≤ colUnit b p (r,c)) ∧
      (k = 0 ∨ a = 0 ∨ a < z ∨ z = 154) := by
  rw [← slice_spec] at ht
  simp only [localCheck,Bool.and_eq_true] at hc
  have h (f l : Bool) :
      contained (slice g ((book b).lane f (branch r) c j l)) (permit b (branch r) c j a z f l) = true := by
    cases f <;> cases l
    · exact hc.1.2
    · exact hc.2
    · exact hc.1.1.1
    · exact hc.1.1.2
  have hh := contained_sound (h flat (k != 0)) ht
  unfold permit at hh
  split at hh
  · next hp =>
    refine ⟨hp.1,?_,by simpa using hp.2⟩
    split at hh
    · tauto
    · exact Or.inr (Or.inr (penalty_ok b r c j p hh))
  · simp at hh

end OddCoverBits20
#print axioms OddCoverBits20.localOk
