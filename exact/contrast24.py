"""Compare all 280 high marks at five vertices against a separate NumPy calculation.
Usage: python3 contrast24.py /path/to/Erdos7 after exact/compile.sh.
"""
import sys
from pathlib import Path
import later24 as A
import numpy as np

def check(data,t):
    s,j,v,h,l,i,word=data
    marks,cells=A.frame(s)
    n=len(cells)
    x=marks[1,:140:28]+2*marks[1,v]
    y=marks[2:,:28].sum(0)+4*marks[2:,v].sum(0)
    if h<17:
        x[:,h]+=2
    if l<17:
        y[:,l]+=4
    a,_=A.tariffs(A.read_weights(word,n),marks,j,i)
    a=a[:2].copy()
    a[0]=0
    costs=a[1]
    out=np.empty((140,280),np.int64)
    scores=np.empty((2,140,280),np.int64)
    core=marks,x,y,a
    A.P.C.ff.prior(n,12,9,2,*(z.ctypes.data for z in core+(out,scores)))
    first=np.zeros(280,np.int64)
    second=np.zeros((280,n),np.int64)
    q=np.arange(n)
    hits=marks.sum(0)
    for u in range(12):
        wx=(4-x[t//28]).clip(0) if u==0 else 4-3*(x[t//28]-4).clip(0) if u==1 else 2
        for v0 in range(9):
            wy=16-y[t%28] if v0==0 else 4
            weight=wx*wy
            den=[6,18,3**(u+1)][min(2,u)]*(20 if v0==0 else 5**(v0+1))
            d=(u+1)*(v0+1)
            delta=u*marks[1]+v0*marks[2:].sum(0)
            load=1+hits+delta
            current=costs[load,q]*weight
            candidate=current.sum(1)+(costs[load+d,q]*weight-current).max(1)
            grid=candidate.reshape((2,5,4,7))
            combined=0
            for mask in range(8):
                z=grid.max(axis=tuple(k+1 for k in range(3) if mask>>k&1),keepdims=True)
                combined+=z*(u if mask&1 else 1)*(v0 if mask&2 else 1)*(v0 if mask&4 else 1)
            den1=den*d*(v0+1)
            first+=(combined.ravel()+den1-1)//den1
            # Enumerate every distinct load extension, including every combination
            # of row, column and block. Retain *all* singleton cells through all layers.
            extra=np.unique(delta[:140],axis=0)
            load=1+hits[:,None,:]+extra[None,:,:]
            b=costs[load,q]*weight
            one=costs[load+1,q]*weight-b
            other=(costs[load+d-1,q]*weight-b).max(2,keepdims=True)
            all_same=costs[load+d,q]*weight-b
            step=(b.sum(2,keepdims=True)+np.maximum(all_same,one+other)).max(1)
            second+=(step+den-1)//den
    assert np.array_equal(first,scores[1,t])
    target=np.minimum(first,second.max(1))
    result=out[:,0].copy()
    cut=result.copy()
    cut[t]=-1
    sec=np.zeros((2,140,280),np.int64)
    A.P.C.ff.improve(n,12,9,2,*(z.ctypes.data for z in core+(result,scores)),
                      j,cut.ctypes.data,2,sec.ctypes.data)
    assert np.array_equal(sec[1,t],target)
    assert result[t]==target.max()
    print('PASS',data[:6],t,'280 high scores, tightened',int((first>target).sum()),
          'old peak',int(first.max()),'new peak',int(target.max()),flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    root=Path(sys.argv[1]).resolve()
    A.LEAN=root/'Lean'
    sys.path.insert(0,str(root/'exact'))
    import primary16 as P
    A.P=P
    chosen={(1,242,27,17,17,280):22,(3,187,49,17,17,280):39,
            (2,207,47,3,14,235):15,(2,207,47,3,11,263):15,
            (2,207,47,3,11,280):15}
    for _,data,_ in A.all_tasks():
        if data[:6] in chosen:
            check(data,chosen.pop(data[:6]))
    assert not chosen
    print('PASS 1400 high scores including all 108 layers in both bounds')
