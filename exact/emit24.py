"""Write only data and decidable packed comparisons. No native_decide."""
import sys
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError()
def pack(x):
    assert 0<=min(x)<=max(x)<2**32
    return hex(int.from_bytes(np.asarray(x,dtype='<u8').tobytes(),'little'))
def row(x):
    return hex(sum(int(a)<<(1792*i) for i,a in enumerate(x)))
def separate(d):
    cols,pre,corner,flags=[d[k] for k in ('columns','pre','corners','flags')]
    assert len(d['keys'])==5661
    for n,(g,l,t) in enumerate(d['keys']):
        f=pack(flags[n].astype('uint64')*(2**32-1))
        for b in (0,1):
            xs=[pack(corner[n,b])]+['repeatCol '+pack(u) for u in cols[n,b].T]+['repeatRow '+row(pre[n,b])]
            yield f'⟨{t},{g},{f},{b},['+','.join(xs)+']⟩'
def common(d,c):
    parts=c['parts']
    bykey={k:v for k,v in zip(zip(c['g'],c['r'],c['p']),parts)}
    assert len(bykey)==len(d['selected'])==2808 and parts.shape==(2808,280,4)
    for g,l,p,q,limit,t in d['selected']:
        z=bykey.pop((g,l,p))
        assert z.sum(1).max()==limit
        yield f'⟨{t},{g},{q},{p},['+','.join(pack(u) for u in z.T)+']⟩'
    assert not bykey
def main():
    d=np.load(sys.argv[1])
    c=np.load(sys.argv[2])
    root=Path(sys.argv[3])
    names=[]
    for flag,code,iterator in [('false','Split',separate(d)),('true','Joint',common(d,c))]:
        records=list(iterator)
        for i in range(0,len(records),120):
            name=f'{code}24x{i//120:03}'
            names.append((name,flag))
            rows=',\n'.join(records[i:i+120])
            (root/(name+'.lean')).write_text(f'''import Packed24
namespace OddCoverReplay24
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option Elab.async false
def entries{name} : List Entry := [
{rows}]
theorem pass{name} : ∀ e ∈ entries{name}, Valid {flag} e :=
  block _ _ (by decide +kernel)
end OddCoverReplay24
''')
    text=''.join('import '+name+'\n' for name,_ in names)+'\nnamespace OddCoverReplay24\nset_option maxRecDepth 40000\nset_option maxHeartbeats 9000000\n'
    for code,f in (('Independent','false'),('Common','true')):
        ns=[n for n,b in names if f==b]
        text+=f'def {code}Data : List (List Entry) := ['+', '.join('entries'+n for n in ns)+']\n'
        text+=f'theorem all{code} : ∀ xs ∈ {code}Data, ∀ e ∈ xs, Valid {f} e := by\n  unfold {code}Data\n'
        for n in ns:
            text+=f'  apply combine pass{n}\n'
        text+='  simp\n'
        text+=f'#print axioms all{code}\n'
    (root/'Complete24.lean').write_text(text+'end OddCoverReplay24\n')
    print('Generated',len(names),'batches')
if __name__=='__main__':main()
