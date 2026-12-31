"""Exact integer control of positive-positive layers, central first tariffs."""
import numpy as np
import itertools
import json
from pathlib import Path
import sys

SHAPES = [(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)]
MARKS = np.array(list(itertools.product(range(2),range(5),range(4),range(7))))
RATES = [216196296, 36032716]

def coefficients(s):
    b,r,c=SHAPES[s]
    cells=[(int(i>=2),i,j) for i in range(5) for j in range(4)
           if (int(i>=2),j)!=(b,0) and (i,j)!=(r,c)]
    table=np.array([(a,i,j,4*a+j-int(4*a+j>4*b)) for a,i,j in cells])
    hits=MARKS[:,:,None]==table.T[None,:,:]
    assert (hits.sum(1).max(1)>=1).all()
    return (np.maximum(0,hits.sum(1)-1).sum(1),hits[:,1,:].sum(1),hits[:,2:,:].sum((1,2)))

def project(values):
    a=values.reshape(2,5,4,7)
    return np.stack([np.broadcast_to(a.max(axis=axes,keepdims=True),a.shape).ravel()
                     for axes in ((),(1,),(2,),(1,2),(3,),(1,3),(2,3),(1,2,3))])

def interior(s):
    offset,row,col=coefficients(s)
    result=np.zeros((280,2),dtype=np.int64)
    base={(i,j):project(offset+i*row+j*col) for i in (1,2) for j in (1,2)}
    for u in range(1,12):
        for v in range(1,9):
            t=(u+1)*(v+1)
            grid=base[min(2,u),min(2,v)]+max(0,u-2)*project(row)+max(0,v-2)*project(col)
            assert np.array_equal(grid,project(offset+u*row+v*col))
            proj=np.array([1,u,v,u*v,v,u*v,v*v,u*v*v])@(grid+t)
            d=(u+1)*(v+1)**2*3**(u+1)*5**(v+1)
            result+=(8*proj[:,None]*np.array(RATES)+d-1)//d
    return result


from functools import lru_cache
@lru_cache(None)
def pre(s):
    b,r,c=SHAPES[s]
    cells=[(int(i>=2),i,j) for i in range(5) for j in range(4)
           if (int(i>=2),j)!=(b,0) and (i,j)!=(r,c)]
    table=np.array([(a,i,j,4*a+j-int(4*a+j>4*b)) for a,i,j in cells])
    hits=(MARKS[:,:,None]==table.T[None,:,:]).astype(np.int64)
    return np.maximum(0,hits.sum(1)-1),hits[:,1,:],hits[:,2:,:].sum(1),(hits.sum(1)>0),interior(s)[:,1]
def axis(s,p):
    a,b,c,y,h=pre(s)
    x=4-2*b[p]-b[:140:28]
    z=16-4*c[p]-c[:28]
    def weights(W):
        return a@W.T,b@W.T,c@W.T,(W[None,:,:]*y[:,None,:]).max(-1),W.max(-1)
    A,B,C,Y,M=weights((x[:,None,:]*z[None,:,:]).reshape(140,-1))
    first=((A+Y)*36032716+119)//120
    A,B,C,Y,M=weights(2*z)
    rows=np.zeros((280,28),dtype=np.int64)
    for u in range(1,12):
        R=A+u*B+np.maximum(M*u,Y*(u+1))
        Z=R.reshape(2,5,4,7,28)
        t=Z+u*Z.max(1,keepdims=True)
        d=(u+1)*3**(u+1)*20
        rows+=(t.reshape(R.shape)*36032716+d-1)//d
    A,B,C,Y,M=weights(4*x)
    cols=np.zeros((280,5),dtype=np.int64)
    for v in range(1,9):
        R=A+v*C+np.maximum(M*v,Y*(v+1))
        Z=R.reshape(2,5,4,7,5)
        t=Z+v*(Z.max(2,keepdims=True)+Z.max(3,keepdims=True)+v*Z.max((2,3),keepdims=True))
        d=6*(v+1)**2*5**(v+1)
        cols+=(t.reshape(R.shape)*36032716+d-1)//d
    edge=first+(rows[:,None,:]+cols[:,:,None]).reshape(280,140)
    return edge,h

import re
import sys

def exact_high(s,p,edge,h):
 g=P.grid(s,p)
 a=np.zeros((2,200,g.n),dtype=np.int64)
 a[1]=np.maximum(np.arange(200)-2,0)[:,None]*36032716
 two=np.zeros((2,140,280),dtype=np.int64)
 two[1]=(edge+h[:,None]).T
 result=two[1].max(1).copy()
 inp=[g.mark,g.x,g.y,a,result,two]
 sec=np.zeros((2,140,280),dtype=np.int64)
 cut=np.zeros(140,dtype=np.int64)
 P.C.ff.improve(g.n,12,9,2,*(x.ctypes.data for x in inp),0,cut.ctypes.data,0,sec.ctypes.data)
 return result

def main(root):
    if not __debug__:
        raise RuntimeError('Assertions required')
    sys.path.insert(0, str(root))
    global P
    import primary16 as P
    lean = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else root.parent / 'Lean'
    entries = (lean / 'HighInteriorData21.lean').read_text()
    points = {int(k): int(z) for k,z in re.findall(r'\((\d+),(\d+)\)', entries)}
    assert len(points)==81
    interior_low = (lean / 'InteriorData21.lean').read_text()
    low = {int(k): int(z) for k,z in re.findall(r'\((\d+),(\d+)\)', interior_low)}
    keys = json.loads((root/'summary16.json').read_text())[1]
    mids = [(s,j,p) for s,j,p,E,*_ in keys if E is None]
    assert len(mids)==209
    assert set(low) == {280*s+j for s,j,_ in mids}
    for s in range(6):
        values = interior(s)
        assert int(values[:,1].max()) == (73564786 if s in (2,3,4) else 75966947)
        for k,v in low.items():
            if k//280==s:
                assert values[k%280,0]==v
    targets = sorted(set((s,p) for s,j,p in mids))
    witness = set()
    for s,p in targets:
        edge,h = axis(s,p)
        target = exact_high(s,p,edge,h)
        ceiling = np.array([points.get(280*s+i,int(h.max())) for i in range(280)])
        assert np.all(h<=ceiling)
        # A strictly enlarged coarse cap is below the original clipped
        # maximum at every vertex. Unchanged caps retain the original clip.
        assert np.all((edge+ceiling[:,None]<=target[None,:]) | (h[:,None]==ceiling[:,None]))
        need = (edge+h.max()>target[None,:]) & (h[:,None]<h.max())
        witness.update(280*s+int(i) for i in np.where(need.any(1))[0])
    assert witness == set(points)
    print('PASS 95 low interiors, 81 high overrides,', len(targets)*140,
          'high clipped maxima,',len(mids)*140,'middle bills covered by these components')

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent)
