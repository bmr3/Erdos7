"""Exact external cross-check of the proposed load and increase words."""
from pathlib import Path
from relax20 import P0
import re
import numpy as np

if not __debug__:
    raise RuntimeError('Assertions required')


def check(src):
    words={}
    for f in src.glob('Inner??Data21.lean'):
        for key,first,last in re.findall(r'def pair(\d+) : ℕ × ℕ :=\s*\((0x[\da-f]+),\s*(0x[\da-f]+)\)',f.read_text()):
            words[int(key)]=int(first,16),int(last,16)
    assert sorted(words)==list(range(48))
    p=P0[0][2:]
    upper=[0,0]
    for key,pair in words.items():
        e,f,k,a=key//24,key//12%2,key//4%3,(35,77,119,154)[key%4]
        q=(p[:,0]*a+153)//154+p[:,1]
        u,v=np.indices((11,8))
        n=1+e+f*(u+2)+k*(v+2)
        lift=n+(u+2)*(v+2)
        lo=q[:,n].transpose(1,2,0)
        hi=q[:,lift].transpose(1,2,0)
        for j,arr in enumerate([lo,hi-lo]):
            assert arr.min()>=0 and arr.max() < 2**35
            upper[j]=max(upper[j],int(arr.max()))
            assert b''.join(int(t).to_bytes(16,'little') for t in arr.flat)==pair[j].to_bytes(3432*16,'little')
    print('PASS',len(words)*3432,'paired entries, maxima',*upper)

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    check(here.parent/'Lean' if here.name=='exact' else here.parent/'repo'/'Lean')
