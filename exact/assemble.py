"""Combine the exported checks in a conditional rank theorem."""
import sys
from pathlib import Path
import json
N=['Early','Projection','Terminal']+['Ordinary'+str(i) for i in range(5)]
T=[n+'Rows12' for n in N]
s=''.join('import '+n+'\n' for n in T)+'''import FromRows12

/-! The checker proves all lane inequalities. Its input is data.
The connection from arbitrary layouts to these rows is still an explicit hypothesis. -/
namespace OddCoverAudit
open OddCoverMixed OddCoverWords OddCoverBridge Finset

def rows := '''+' ++ '.join(n+'.data' for n in T)+'''

theorem valid : rows.all (check 140) = true := by
  simp only [rows, List.all_append, '''+', '.join(n+'.valid' for n in T)+''', Bool.and_self]

theorem count : rows.length * 140 = 282660 := by
  simp only [rows, List.length_append, '''+', '.join(n+'.size' for n in T)+''']

theorem strict {z : ℕ} (hz : z ∈ rows) (i : Fin 140) :
    120000 * bill (readAt i.val z) < 1000000000 * funds (readAt i.val z) :=
  checked (List.all_eq_true.mp valid _ hz) i.isLt

/-- Conditional on the remaining analytic and geometric realization. -/
theorem rank_ten_of_realization (h : CoversLayouts rows)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  from_rows valid h c

end OddCoverAudit
#print axioms OddCoverAudit.count
#print axioms OddCoverAudit.strict
#print axioms OddCoverAudit.rank_ten_of_realization
#check OddCoverAudit.rank_ten_of_realization
'''
p=Path('../Lean/Audit12.lean')
if '--check' in sys.argv: assert p.read_text()==s
else:p.write_text(s)
