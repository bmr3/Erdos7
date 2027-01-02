"""Compute common ratio budgets for the five secondary 280-column records.
The independent run of later24.py verifies the original, tighter budgets.
"""
import later24 as A
import numpy as np
from pathlib import Path
import sys

def main(root):
    A.LEAN=root/'Lean'
    sys.path.insert(0,str(root/'exact'))
    import clipped as C
    floors=rows=old=after=oldverts=0
    for label,data,fields in A.all_tasks():
        if label!='secondary' or len(fields)!=280:
            continue
        s,j,v,h,l,i,word=data
        assert (s,v,i)==(2,47,280)
        g=C.Grid(s)
        C.condition(g,v)
        if h<17:
            g.x[:,h]+=2
            g.mixed=65
        if l<17:
            g.y[:,l]+=4
            g.mixed=41
        g.mass=((6-g.x[:,None,:])*(20-g.y)).reshape(140,g.n)
        w=A.read_weights(word,g.n)
        b,r,credits=C.tight(g,29,j,w,(1,2,3),special=2)
        grant=credits[7].T
        a=np.stack([A.decode(row)[0] for row in fields])
        assert np.array_equal(b,a.max(0))
        assert np.array_equal(a,b-grant)
        for row in fields:
            assert np.array_equal(A.decode(row)[1],r)
        selected=np.array([f[2]<=A.LIMIT[j] for f in fields])
        T=A.LIMIT[j]*r//120000
        keep=b>T
        assert np.all(b<=T+grant[selected])
        old+=int((a[selected]<b).sum())
        oldverts+=int((a[selected]<b).any(0).sum())
        rows+=1
        n=int(selected.sum())
        floors+=int(keep.sum())
        after+=int(keep.sum())*n
        print('key',j,h,l,'kept',n,'reduced vertices',np.flatnonzero(keep).tolist(),flush=True)
    assert (rows,oldverts,old,floors,after)==(5,189,50130,9,2388)
    print('PASS common limits for 5 rows of 280 marks, 189 -> 9 vertices, 50130 -> 2388 mark tests')
    print('These counts exclude the 102 single-column rows.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use assertions')
    main(Path(sys.argv[1]).resolve())
