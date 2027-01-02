"""Build the masked-vertex proofs. A route is a zero-based vertex and common index."""
import sys
import numpy as np
from pathlib import Path
from relax20 import reps20
if not __debug__:raise RuntimeError('Assertions required')
d=np.load(sys.argv[1])
folder=Path(sys.argv[2])
ids={(g,l,p):i for i,(g,l,p,q,m,t) in enumerate(d['selected'])}
assert len(ids)==2808
rows=[]
for (g,l,t),fs in zip(d['keys'],d['flags'],strict=True):
    rep=reps20(int(g))
    rows.append([(int(j),ids[g,l,rep[j]]) for j in np.flatnonzero(fs)])
assert len(rows)==5661 and sum(map(len,rows))==3999
assert {m for row in rows for _,m in row}==set(range(2808))
names=[]
preamble="""namespace OddCoverReplay24
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000
set_option Elab.async false
"""
for b in range(5):
    code='import Routes24\n'+preamble
    for i in range(19*b,19*(b+1)):
        n=f'{i:03}'
        names.append(n)
        code+=f'''private def ps{n} : List (List Route) := {rows[60*i:60*(i+1)]}
theorem link{n} : RoutedBlock entriesSplit24x{n} :=
  link_sound _ ps{n} (by decide +kernel)
'''
    (folder/f'RouteBlock{b}.lean').write_text(code+'end OddCoverReplay24\n')
code=''.join(f'import RouteBlock{i}\n' for i in range(5))+preamble
code+='theorem fullLinks : ∀ xs ∈ IndependentData, RoutedBlock xs := by\n  unfold IndependentData\n'
code+=''.join('  apply addRouted link'+n+'\n' for n in names)
code+='''  simp

/-- Every unmasked coordinate is paid by its own bill. Every masked one
has a record of the same profile and group paying all 280 alternatives
against a budget at most that of this original coordinate. -/
theorem allVertices : ∀ xs ∈ IndependentData, ∀ e ∈ xs, ∀ j < 140,
    if digit e.aux j = 0 then bill e.amounts j ≤ allowance e.tag e.g j
    else routed e j := by
  intro xs hx e he j hj
  split
  · exact (allIndependent xs hx e he).2 j hj (by assumption)
  · exact fullLinks xs hx e he j (by assumption)

end OddCoverReplay24
#print axioms OddCoverReplay24.allVertices
'''
(folder/'AllVertices24.lean').write_text(code)
print('PASS 3999 individual masked positions mapped to 2808 joint entries')
