"""Package integer certificates as untrusted input for the kernel-checked reader."""
import os,sys
from pathlib import Path
import numpy as np
import argparse
pa=argparse.ArgumentParser()
pa.add_argument('lean',type=Path)
pa.add_argument('exact',type=Path)
pa.add_argument('scratch',type=Path)
pa.add_argument('--family',choices=['Leaf','Middle','Main'])
pa.add_argument('--only',type=int)
args=pa.parse_args()
sys.path.insert(0,str(args.exact.resolve()))
import later24 as A
A.LEAN=args.lean.resolve()
dst=args.scratch
dst.mkdir(parents=True,exist_ok=True)
tasks=list(A.all_tasks())
def word(arr):
    assert arr.shape==(140,) and arr.min()>=0 and arr.max()<2**40
    return np.asarray(arr[::-1],dtype='>u8').tobytes()
def encode(idx):
    label,data,rows=tasks[idx]
    s,j,v,h,l,i,_=data
    z=np.load(dst/f'record{idx}.npz')
    parts,tail,sel=z['parts'],int(z['tail']),z['sel']
    out=bytearray()
    key=rows[0][0]
    out+=int(key).to_bytes(8,'big')
    out+=len(rows).to_bytes(2,'big')
    out+=word(parts[1])
    for row in (parts[0],*parts[2:],np.full(140,tail)):
        out+=word(row)
    for k,(key0,b,u,indices,value) in enumerate(rows):
        assert key0==key+k
        out+=value.to_bytes(1120,'big')
        use=bool(label=='secondary' and (len(rows)>1 or i<280))
        out+=int(use).to_bytes(1,'big')
        if use:out+=word(sel[k])
        else:assert np.array_equal(parts[1],sel[k])
    return bytes(out)
P="""namespace OddCoverTotals25
open OddCoverVectors
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000
set_option Elab.async false
"""
names=[]
for group,start,end,count in [('Leaf',2109,2216,25),('Middle',0,209,50),('Main',209,2109,50)]:
    if args.family and args.family!=group:continue
    members=[]
    for n,lo in enumerate(range(start,end,count)):
        if args.only is not None and n!=args.only:continue
        code=f'{group}{n:02}'
        mod='Charges25'+code
        members.append(code)
        path=dst/(mod+'.bin')
        path.write_bytes(b''.join(encode(idx) for idx in range(lo,min(lo+count,end))))
        (dst/(mod+'.lean')).write_text('import ReadTotals25\n'+P+f'''
def rows{code} : List Certificate := readTickets25 "{mod}.bin"
theorem verified{code} : rows{code}.all valid = true := by decide +kernel
end OddCoverTotals25
''')
    if args.only is not None:continue
    agg='import AllVectors17\n'+''.join('import Charges25'+a+'\n' for a in members)+P
    agg+='def rows'+group+' : List Certificate := '+ ' ++ '.join('rows'+a for a in members)+'\n'
    agg+=f'''theorem paid{group} : ∀ r ∈ rows{group}, Paid r := by
  apply allPaid
  simp only [rows{group},List.all_append,{','.join('verified'+a for a in members)},Bool.and_self]
theorem match{group} : rows{group}.flatMap source = vector{group}.map target := by decide +kernel
theorem bridge{group} : ∀ a ∈ vector{group}, ∃ r ∈ rows{group}, Paid r ∧
    ∃ p ∈ r.columns, ∃ k, r.columns[k]? = some p ∧ r.key + k = a.info.key ∧ p.1 = a.packed := by
  intro a ha
  obtain ⟨r,hr,hp⟩ := locate match{group} ha
  exact ⟨r,hr,paid{group} r hr,hp⟩
end OddCoverTotals25
#print axioms OddCoverTotals25.bridge{group}
'''
    (dst/f'Link{group}25.lean').write_text(agg)
    print('prepared',group,len(members),'chunks')
