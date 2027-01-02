"""Generate/check the five secondary credit words in DiscountData24.lean."""
import sys
from pathlib import Path
import numpy as np
import later24 as A

def emit(root):
    A.LEAN=root/'Lean'
    lines=['import Discount24','','namespace OddCoverDiscount24',
           'set_option maxHeartbeats 12000000','set_option maxRecDepth 24000',
           'set_option Elab.async false','']
    names=[]
    for kind,data,fields in A.all_tasks():
        if kind!='secondary' or len(fields)!=280:
            continue
        s,j,v,h,l,i,_=data
        assert (s,v,i)==(2,47,280)
        pairs=[A.decode(f) for f in fields]
        r=pairs[0][1]
        assert all(np.array_equal(r,p[1]) for p in pairs)
        a=np.stack([p[0] for p in pairs])
        b=a.max(0)
        T=A.LIMIT[j]*r//120000
        mask=sum(1<<ix for ix,f in enumerate(fields) if f[2]<=A.LIMIT[j])
        word=sum(((int(cost)<<21)+int(res))<<(64*x) for x,(cost,res) in enumerate(zip(b,r)))
        exc=np.flatnonzero(b>T).tolist()
        credits=[]
        for x in exc:
            gap=b[x]-a[:,x]
            assert gap.min()>=0 and gap.max()<2**32
            marks=sum(int(g)<<(32*ix) for ix,g in enumerate(gap))
            credits.append(f'({x},{marks:#x})')
        name='slice'+str(len(names))
        names.append(name)
        lines += [f'def {name} : Slice := ⟨{j},{h},{l},{word:#x},{mask:#x},',
                  '  ['+',\n   '.join(credits)+']⟩',
                  f'theorem {name}_checked : {name}.valid = true := by decide +kernel',
                  f'theorem {name}_shape : {name}.count = {mask.bit_count()} ∧',
                  f'    exceptions {name}.word {name}.rate = {exc} := by decide +kernel','']
    assert len(names)==5
    lines += ['def slices : List Slice := ['+','.join(names)+']',
              'theorem checked : slices.all Slice.valid = true := by',
              '  simp [slices,'+','.join(n+'_checked' for n in names)+']',
              'theorem size : (slices.map fun s => (exceptions s.word s.rate).length).sum = 9 ∧',
              '    (slices.map fun s => s.count * (exceptions s.word s.rate).length).sum = 2388 := by',
              '  decide +kernel',
              'end OddCoverDiscount24','#print axioms OddCoverDiscount24.checked',
              '#print axioms OddCoverDiscount24.size','']
    return '\n'.join(lines)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    root=Path(sys.argv[1]).resolve()
    src=emit(root)
    out=root/'Lean'/'DiscountData24.lean'
    if '--check' in sys.argv[2:]:
        assert src==out.read_text()
        print('PASS five packed rows, masks and sparse credits from the Lean budget vectors')
    else:
        out.write_text(src)
