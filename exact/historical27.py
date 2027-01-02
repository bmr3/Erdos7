"""Historical bodies for an isolated build with revision 26. No proof stubs."""
from pathlib import Path
import re,sys
src,target=map(Path,sys.argv[1:])
inputs=set()
def body(name):
    inputs.add(name)
    return (src/(name+'.lean')).read_text()
def take(name, keys,extra='',ns=None):
    x=body(name)
    if ns is None:ns=re.search(r'^namespace ([\w.]+)',x,re.M)[1]
    print('namespace '+ns)
    if extra:print(extra)
    for key in keys.split():
        m=re.search(r'^(?:private )?(?:abbrev|structure|def|theorem|lemma) '+re.escape(key)+r'(?=\s|$).*?(?=\n[^ \t\n]|\Z)',x,re.M|re.S)
        if not m:raise ValueError((name,key))
        z=m[0].rstrip()
        if key=="charge":z=x[m.start():x.index("\nlemma amount",m.start())].rstrip()
        if z.count('[')==z.count(']')+1 and x[m.end():].startswith('\n]'):z+='\n]'
        print(z+'\n')
    print('end '+ns+'\n')
header='''open Finset OddCoverShape OddCoverGroups OddCoverSlots
open scoped Classical
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
set_option Elab.async false'''
with (target/'Historical27.lean').open('w') as sys.stdout:
 print('''import Initial26
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases''')
 print(header)
 take('Bridge11','Cover')
 take('Forms13','form_size')
 take('Jensen15','Frame.inhabited_active')
 take('Mixture14','Site')
 take('Pool14','Rule vertexCode vertexCode_val')
 take('Primary15','leadingSite')
 take('Layer16','x6 y20 numX numY','variable {F : Frame}')
 take('Weighted16','scale weighted first second','variable {F : Frame}')
 print('open OddCoverInteger')
 take('Hinge16','Hinges Hinges.cost')
 take('BaseInteger16','PriceArrays')
 print('open OddCoverCoarse')
 take('FirstRates16','firstRate Weights16 firstHinges firstPrice firstMass')
 take('MixRates16','denom7 multiplier7 dpos Rates.prices Rates.bound')
 take('RestRates16','priceTable massTable')
 take('Rules16','totalW smallW mainW main_total main_small basicRule')
 print('open OddCoverSummary')
 take('Discount18','rule18 multiplier18 tariff18')
 take('Edge16','edgeNum edgeDen tailBill')
 take('Envelope16','firstSum secondSum cap peakN creditCost','variable {F : Frame}')
 take('Invoice16','higher billN','variable {F : Frame}')
 take('AxisMax17','Marks')
 take('PeakBound17','row_eq col_eq topX_eq topY_eq')
 take('LayerKeys17','Choices early coarseLayer','variable {F : Frame}')
 print('open OddCoverPacked OddCoverAxes OddCoverRows18')
 take('Curves18','mass_cases bare_eq scaled_eq')
 take('Geometry19','terms')
 print('open OddCoverRows19')
 take('Compressed19','cache19')
 take('Reduced20','keptLayer20')
 take('Tasks20','Budget Common Separate','open OddCoverBits20')
 print('end')
for i in range(4):
 s='RowValues'+str(i)+'Data21'
 (target/('Chunk27x'+str(i)+'.lean')).write_text(body(s).replace('import Wide21','import Mathlib.Data.Fin.VecNotation'))
(target/'Interior27.lean').write_text(body('Result21').replace('import Offers21','import Mathlib.Data.Fin.VecNotation'))
with (target/'ColumnsDefs27.lean').open('w') as sys.stdout:
 print('''import Historical27
import Chunk27x0
import Chunk27x1
import Chunk27x2
import Chunk27x3
import Interior27''')
 print(header)
 print('open OddCoverInteger OddCoverPacked OddCoverRows18 OddCoverRows19 OddCoverAxes OddCoverBits20 OddCoverClosure20')
 take('FreeData21','targets00 targets01 targets10 targets11 targets')
 take('Free21','picked keepY reachLayer')
 print('open OddCoverFree21')
 take('RowResult21','rowResult')
 take('RowExact21','lastColumn Columns')
 take('Closure23','Initial23')
 print('end')
for j,id in enumerate(['Projection','Terminal']+['Ordinary'+str(i) for i in range(5)]):
 s=id+'Rows12'
 with (target/('Reserve27x'+str(j)+'.lean')).open('w') as sys.stdout:
  print('import Init\nset_option maxRecDepth 10000\nset_option maxHeartbeats 10000000')
  take(s,' '.join(re.findall(r'^def (part\d+|data) ',body(s),re.M)))
with (target/'InvoicesDefs27.lean').open('w') as sys.stdout:
 print('import Historical27\nimport LeafKey26')
 for j in range(7):print('import Reserve27x'+str(j))
 print(header)
 print('''namespace OddCoverReserve
abbrev Entry := OddCoverTail26.OddCoverReserve.Entry
end OddCoverReserve''')
 take('Reserve13','large size hole cell')
 take('Ordinary14','ordinary rowsOrd','open OddCoverTail26.OddCoverReserve OddCoverWords')
 take('Match14','shapeNo indexNo coords size_match Frame.shape Frame.idx Frame.idx_spec Frame.idx_inj Frame.idx_sum Site.Matches Frame.idx_lt','open OddCoverReserve\nvariable {F : Frame}')
 take('LeafData16','Record projectionRows terminalRows')
 take('LeafScan16','limit Record.ratio Record.ok')
 take('LeafList18','Linked18 linked18 positions18 columns18 hidden18 groupKey18','open OddCoverWords OddCoverTail26.OddCoverReserve')
 take('LeafRule16','F16 Record.stage observed16')
 print('open OddCoverInteger OddCoverCoarse OddCoverSecondary OddCoverSummary')
 take('Rules16','leafW','open OddCoverReserve')
 take('Inner17','shapeOf markOf leadOf cap weights used')
 take('MiddleFunds17','midEntry')
 take('LeafFunds17','leafField')
 take('LeafReduce18','coordinates18 cut18 cut18_idx leafSite18 leafMark18 leafOption18 scores18 columnRule18 columnCap18 ColumnCaps18')
 take('Grouped18','Invoice18')
 take('Grouped18','peak base rebate due exact_cost upper_cost','variable {F : Frame} (I : Invoice18 F)','OddCoverVectors.Invoice18')
 take('Grouped18','leafInvoice18 allowance18 GroupedCaps18 grouped_iff_columns18')
 take('Later18','directRule18 DirectCap18 pairedMain18 Later18')
 print('end')
with (target/'DirectTransport27.lean').open('w') as sys.stdout:
 print('import InvoicesDefs27')
 print(header)
 print('open OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSecondary OddCoverVectors OddCoverRows18')
 take('Transport15','Reorder Reorder.grid','variable {F : Frame}')
 take('Actions16','Reorder.v16 Reorder.q16','variable {F : Frame}')
 movevar='variable {F : Frame} (T : Reorder F)'
 take('Peaks16','Reorder.allowed16',movevar)
 take('TransportPeak19','sup_nat19 base_eq19 candidate_eq19 coarse_eq19',movevar)
 take('DirectMove20','sup_perm score_move load_move refined_move layer_move cap_move bill_move',movevar)
 take('DirectRows20','Source20 field signature same same_iff keep keep_iff pool in_pool rep fix_swap swap_preserves directBill bill_rows classCap Reduced reduced_iff')
 take('DirectCount20','Later20 later_iff','attribute [local irreducible] vectorMain vectorMiddle pairedMain18')
 print('end\n#print axioms OddCoverDirect20.later_iff')
with (target/'CostsDefs27.lean').open('w') as sys.stdout:
 print('import ColumnsDefs27')
 print(header)
 print('open OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverAxes OddCoverPacked OddCoverRows18 OddCoverRows19')
 take('Classes17','groupsMask members groups17')
 take('BaseInteger16','rawShort rawPeak')
 take('Discount18','discountWord18 rep18 address18 continuation18')
 take('ColTables20','restore')
 take('Ceilings20','loose20_0 loose20_1 loose20_2 loose20_3 loose20_4 loose20_5 looseWord20')
 take('Flexible20','looseCost20')
 take('Uncoupled20','freeLayer20 freePeak20')
 take('Reduced20','proposed20 Costs20')
 print('end')
with (target/'MiddleDefs27.lean').open('w') as sys.stdout:
 print('import DirectTransport27')
 print(header)
 print('open OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSecondary OddCoverVectors OddCoverAxes OddCoverDirect20')
 take('LayerKeys17','fixed','variable {F : Frame}')
 take('Marks14','quadCode')
 take('InteriorProof21','split edge','variable {F : Frame}')
 take('InteriorData21',' '.join(f'batch{i}' for i in range(12))+' totals')
 take('MiddlePrefix21','search credit source knobs site tariff')
 take('HighInteriorData21',' '.join(f'chunk{i}'for i in range(11))+' entries')
 take('HighInterior21','height universal lookup ceiling upperPrice highBill')
 take('MiddleCornerData21',' '.join(f'g{i}'for i in range(42)))
 take('MiddleParts21','words')
 take('MiddleCornerProof21','pick charge boundary bill Remaining21')
 take('Closure21','Later21')
 print('end')

(target/"Sources27.txt").write_text("".join(f"{n}.lean\n" for n in sorted(inputs)))
