import SummaryData16
/-! Integer-only scan of the packed summary records. Keys are sorted by
the shape, code of seven and leading vertex in that order. The three lists
use different radices because only conditioned rows report minimum funds. -/
namespace OddCoverSummary
open OddCoverShape OddCoverReserve
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

abbrev Block := ℕ × ℕ
def radix (tag : ℕ) := if tag = 0 then 524288000000000 else 1048576000000000000000
def code (w : ℕ) := w % 262144
def ceiling (w : ℕ) := (w / 262144) % 1000000000
def discount (w : ℕ) := (w / 262144000000000) % 2
def fund (w : ℕ) := w / 524288000000000
def idx (w : ℕ) : Id16 := (code w / 39200,code w / 140 % 280, code w % 140)

lemma serial_idx (w : ℕ) : serial16 (idx w) = code w := by
  simp only [serial16,idx]
  omega

def marked (tag : ℕ) (k : Id16) : Bool :=
  if tag = 0 then !pendingBit k
  else if tag = 1 then pendingBit k && separator16 k
  else pendingBit k && !separator16 k &&
    !(k == (2,11,47) || k == (2,151,47) || k == (2,207,47))

def accepted (tag w : ℕ) : Bool :=
  decide (ceiling w ≤ 999999980) &&
  (tag == 0 || decide (800000 ≤ fund w)) &&
  eligible16 (idx w) && marked tag (idx w)

def scan (tag : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,z,lo,hi => z == 0 && decide (lo ≤ hi)
  | m+1,z,lo,hi =>
    let w := z % radix tag
    decide (lo ≤ code w) && accepted tag w &&
      scan tag m (z / radix tag) (code w + 1) hi

def bound (tag hi : ℕ) : List Block → ℕ
  | [] => hi
  | (_,z)::_ => code (z % radix tag)

def verify (tag hi : ℕ) : ℕ → List Block → Bool
  | n,[] => n == 0
  | n,(m,z)::bs =>
    decide (m ≤ n) && scan tag m z (code (z % radix tag)) (bound tag hi bs) &&
      verify tag hi (n-m) bs

end OddCoverSummary
