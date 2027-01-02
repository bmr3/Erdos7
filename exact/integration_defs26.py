"""Extract unmodified definitions and theorem bodies for an isolated Lean check."""
import sys,re
from pathlib import Path
L,work=map(Path,sys.argv[1:])
def mod(s):return (L/(s+'.lean')).read_text()
def take(s, names):
 t=mod(s)
 ns=re.search(r'^namespace (\w+(?:\.\w+)*)',t,re.M)[1]
 print('namespace '+ns)
 for x in names.split():
  b=re.search(r'^(?:private )?(?:abbrev|theorem|def|lemma|structure) '+re.escape(x)+r'(?=\s|$).*?(?=\n[^ \t\n]|\Z)',t,re.M|re.S)
  if not b:raise ValueError((s,x))
  print(b[0].rstrip()+'\n')
 print('end '+ns+'\n')
with (work/'ProfileDefs26.lean').open('w') as sys.stdout:
 print('''import Budget25
import Selection20
import Packed17
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open Finset OddCoverShape OddCoverInteger OddCoverGroups OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false''')
 take('Marks14','Tail7')
 take('LightTags15','lightPairs lightVec lightTags')
 take('Expand15','Residual')
 take('Basis15','Profile15')
 print('open OddCoverSlots')
 take('Fixed16','tagMask')
 take('Nonzero16','pairMask tagMask_eq')
 take('Discount18','fixed18')
 print('open OddCoverPacked')
 take('Restricted19','plans19')
 take('SparseSelection20','profile20 read20 selected20')
 take('PriceBasis21','tag light_lt tag_lt')
 take('FinalSum21','residualTag tag label')
 take('PriceTag21','light_tags rest_tags ledger_lane')
 take('LedgerTest21','word protect')
 print('end')
with (work/'OrbitDefs26.lean').open('w') as sys.stdout:
 print('''import ProfileDefs26
import Mathlib.Logic.Equiv.Basic
open Finset OddCoverShape OddCoverInteger OddCoverGroups OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000
set_option Elab.async false''')
 take('Fewer19','twins19 twins_iff19 leaders19 leader_iff19 twinsSet19 twins_self19 leader19 leader_spec19 leader_mem19 leader_fixed19')
 take('Perms16','colAction colInv blockAction col_action_ok block_action_ok colPerm16 blockPerm16')
 take('ColKinds20','classify permit label stable same preserves act rank domain mask reps domain_mem mem_reps which which_bit covers block_ok')
 take('ColOrbit20','eqCols kind yMask ys mass_act shift shift_ok repY repY_mem repY_fixed normalize')
 print('open OddCoverPacked')
 print('end')
with (work/'BudgetDefs26.lean').open('w') as sys.stdout:
 print('''import OrbitDefs26
open Finset OddCoverShape OddCoverSlots OddCoverPacked
open scoped Classical
noncomputable section''')
 take('Fuel17','Point17 index')
 take('FinalSum21','value allowance budget')
 print('end')
with (work/'SliceDefs26.lean').open('w') as sys.stdout:
 print('''import Core26
open Finset OddCoverShape OddCoverSlots OddCoverPacked
open scoped Classical
noncomputable section''')
 take('AxisMax17','sumN sumN_eq')
 take('Cache17','LayerTable Slices Slices.eval cut Independent uncached Independent.eval')
 print('end')
with (work/'JobDefs26.lean').open('w') as sys.stdout:
 print('''import SliceDefs26
open Finset OddCoverShape OddCoverSlots OddCoverPacked OddCoverRows18 OddCoverGroups
open scoped Classical
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option Elab.async false''')
 take('Plan18','moveTo kept')
 take('Geometry19','trimmed')
 print('open OddCoverRows19')
 take('Matrix20','Layers Matrix code axis contained')
 take('MatrixData20',' '.join(re.findall(r'^(?:private )?def (\w+(?:\.\w+)*) ',mod('MatrixData20'),re.M)))
 take('Toll20','all28 slice penalty permit localCheck')
 take('Local20','valid')
 take('Window20','chosen')
 take('Routes20','sideOf retain20')
 take('Common20','Triple')
 take('Charges20','marksAt jobs')
 print('end')
with (work/'PriceDefs26.lean').open('w') as sys.stdout:
 print('''import ProfileDefs26
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset OddCoverShape OddCoverSlots
open scoped Classical
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option Elab.async false''')
 take('Offset16','numerator denominator')
 print('open OddCoverAnalytic')
 take('Round16','fracDen fracNum rounded')
 take('MixRates16','Rates')
 take('RestRates16','TableRates')
 take('Book16','lightBook residualBook')
 take('Fixed16','bookEntry rates16')
 print('open OddCoverInteger')
 take('Curves18','curve')
 take('Separation19','value')
 take('Increment19','Coefs amount bill expand')
 print('open OddCoverRows18')
 take('Positive19','part19 curve_as_bill')
 print('open OddCoverRows19')
 print('attribute [local irreducible] OddCoverBatch21.coeff OddCoverBatch21.price')
 take('PriceBasis21','light_check rest_check coeff_eq rowAmount row_eq')
 print('end')
(work/'PriceCheck26.lean').write_text(mod('Price21').replace('import PriceBasis21','import PriceDefs26'))
