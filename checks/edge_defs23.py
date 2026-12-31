"""Print the actual definitions for an isolated check of the two low edges.
Each declaration is copied from the project sources, without substituting
any result or introducing a hypothesis. Use only for this narrow check.
"""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]/'Lean'
def select(name,names):
    src=(root/(name+'.lean')).read_text()
    ns=re.search(r'^namespace (\w+)',src,re.M)[1]
    print("namespace",ns)
    for d in names.split():
        a=re.search(r'^(?:lemma|theorem|def|abbrev|structure) '+re.escape(d)+r'(?=\s|$).*?(?=\n[^ \t\n]|\Z)',src,re.M|re.S)
        if not a: raise ValueError((name,d))
        print(a[0].rstrip(),'\n')
    print("end",ns)
print('''import Cache17
import Packed17
import CornerData21
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
open scoped Classical
open Finset OddCoverPacked OddCoverAxes
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
''')
select('Forms13','Row Col Grid branch forms cells Frame Frame.active')
print('open OddCoverShape')
select('Mixture14','Block blockNumber Frame.block VertY')
select('Marks14','Quad')
select('Load14','Quad.score')
select('Transport15','canonicalFrame')
select('Domain16','Form16 formOf16 decodeV16 decodeQ16')
select('Regimes16','formOf16_mem frame16')
print('open OddCoverGroups')
select('Layer16','denX denY')
select('Weighted16','up coarseDen up_le')
select('Hinge16','up_bound')
print('open OddCoverInteger')
select('MargData17','Weight onRow onCol onBlock total topX topY rowUnit colUnit weightAt')
select('PeakBound17','total_le')
select('Project17','combine project')
select('HingeCache17','HingeTable HingeTable.atMark touch hingeTable reprX reprY hingeLayer')
select('Interior21','cellsOf')
select('InteriorProof21','total_bound')
select('Classes17','groupsMask members groups17')
select('LedgerTest21','protect')
print('open OddCoverSum21')
select('CornerScan21','rate frame mark')
select('CornerFields21','rowCap colCap')
select('CornerGeometry21','pieces')
print('end')
