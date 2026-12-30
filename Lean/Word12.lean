import Mathlib.Data.Nat.Basic
/-! Digits store a cost in 48 bits and a reserve in 32 bits. -/
namespace OddCoverWords

def bill (z : Nat) := z % 281474976710656
def funds (z : Nat) := (z / 281474976710656) % 4294967296
def nextWord (z : Nat) := z / 1208925819614629174706176
def ok (z : Nat) : Bool := decide (120000 * bill z < 1000000000 * funds z)

def check : Nat → Nat → Bool
  | 0, z => z == 0
  | n+1, z => ok z && check n (nextWord z)

def readAt : Nat → Nat → Nat
  | 0, z => z
  | n+1, z => readAt n (nextWord z)

theorem checked {n z : Nat} (h : check n z = true) {i : Nat} (hi : i < n) :
    120000 * bill (readAt i z) < 1000000000 * funds (readAt i z) := by
  induction n generalizing i z with
  | zero => omega
  | succ n ih =>
    simp only [check, Bool.and_eq_true] at h
    cases i with
    | zero => exact of_decide_eq_true h.1
    | succ j => exact ih h.2 (Nat.lt_of_succ_lt_succ hi)

end OddCoverWords
#print axioms OddCoverWords.checked
