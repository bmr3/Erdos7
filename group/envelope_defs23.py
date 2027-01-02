"""Emit unchanged project definitions to check EnvelopeBridge23 in isolation."""
from pathlib import Path
import sys
import re
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'Lean'
def select(name,names):
    src=(root/(name+'.lean')).read_text()
    ns=re.search(r'^namespace (\w+)',src,re.M)[1]
    print("namespace",ns)
    for d in names.split():
        a=re.search(r'^(?:lemma|theorem|def|abbrev|structure) '+re.escape(d)+r'(?=\s|$).*?(?=\n[^ \t\n]|\Z)',src,re.M|re.S)
        if not a: raise ValueError((name,d))
        print(a[0].rstrip(),'\n')
    print("end",ns)
print('''import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
''')
select('AxisMax17','Cube')
select('Forms13','Row Col Grid branch forms cells Frame Frame.active')
print('open OddCoverShape OddCoverAxes')
select('Mixture14','Block blockNumber Frame.block VertY')
select('Marks14','Quad')
select('Load14','Quad.score Quad.score_le')
select('Jensen15','Places')
select('Transport15','canonicalFrame')
select('Domain16','Form16 formOf16 decodeV16 decodeQ16')
select('Regimes16','formOf16_mem frame16')
print('open OddCoverGroups')
select('Inc16','Price value jump gain base candidate')
select('MargData17','topX topY rowUnit colUnit')
select('Discount18','cut18')
print('open OddCoverPacked')
select('Plan18','mass')
print('open OddCoverInteger')
select('Six18','Curve cell')
select('Curves18','choices factor')
print('end')

