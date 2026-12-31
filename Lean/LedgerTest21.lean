import BankData21
import Discount18
import Ceilings20

/-! Each of 504 identities uses 140 parallel 64-bit fields. The two
masks bound each entry before addition, independently of the data file.
The sums include the low and high tariffs, the 39 continuations and one
tail allowance. -/
namespace OddCoverSum21
open OddCoverPacked
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000
set_option Elab.async false

def protect (x : ℕ) := x &&& fill (2^37-1)

def word (t g : ℕ) := select t g &&& fill (2^32-1)

def atTag (g : ℕ) (t : ℕ × Bool) :=
  word t.1 (if t.2 then 560*(g/560) else rep18 g)

def tail (s : ℕ) := if s = 0 ∨ s = 1 ∨ s = 5 then 378247 else 374949

def items (g : ℕ) :=
  lowWord g :: highWord (g/560) :: fill (tail (g/560)) :: tags.map (atTag g)

def check (g : ℕ) := ((items g).map protect).sum == looseWord20 g

private def chunk (s : ℕ) := (groups17.filter (fun g => g/280 == s)).all check

private theorem check0 : chunk 0 = true := by decide +kernel
private theorem check1 : chunk 1 = true := by decide +kernel
private theorem check2 : chunk 2 = true := by decide +kernel
private theorem check3 : chunk 3 = true := by decide +kernel
private theorem check4 : chunk 4 = true := by decide +kernel
private theorem check5 : chunk 5 = true := by decide +kernel
private theorem check6 : chunk 6 = true := by decide +kernel
private theorem check7 : chunk 7 = true := by decide +kernel
private theorem check8 : chunk 8 = true := by decide +kernel
private theorem check9 : chunk 9 = true := by decide +kernel
private theorem check10 : chunk 10 = true := by decide +kernel
private theorem check11 : chunk 11 = true := by decide +kernel

private theorem chunks (s : Fin 12) : chunk s.val = true := by
  fin_cases s
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11

theorem checked : groups17.all check = true := by
  apply List.all_eq_true.mpr
  intro g hg
  have h : g < 3360 := members_lt hg
  have ht := chunks ⟨g/280,by omega⟩
  exact List.all_eq_true.mp ht g (List.mem_filter.mpr ⟨hg,beq_self_eq_true _⟩)


end
end OddCoverSum21
#print axioms OddCoverSum21.checked
