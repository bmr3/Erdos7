"""Independent arithmetic audit of HingeCache17 versus the full C scan.

Run next to soporte.py and calc.so. No floating point arithmetic or
serialized C outputs are used. This is a reproducibility check, separate
from the Lean proofs of the symbolic identities and high-price bounds.
"""
from itertools import product
import numpy as np
from soporte import Grid


def table17(grid, ex, ey):
    x = 4-grid.x if ex == 0 else np.full((1,grid.n),4 if ex == 1 else 2)
    y = 16-grid.y if ey == 0 else np.full((1,grid.n),4)
    w = x[:,None,:]*y
    def total(h):
        return np.einsum('ijk,mk->ijm',w,h)
    return (
        total((grid.h-1).clip(0)),
        total(grid.mark[1]),
        total(grid.mark[2]),
        total(grid.mark[3]),
        (w[:,:,None,:]*(grid.h>0)).max(-1),
        w.max(-1,keepdims=True)
    )


def project17(a,u,v):
    t = a.reshape(a.shape[:-1]+(2,5,4,7))
    tx = t.max(axis=-3,keepdims=True)
    ty = t.max(axis=-2,keepdims=True)
    txy = tx.max(axis=-2,keepdims=True)
    def z(x):
        return x.max(axis=-1,keepdims=True)
    return ((t+u*tx) + v*(ty+u*txy + z(t)+u*z(tx) + v*(z(ty)+u*z(txy)))).reshape(a.shape)


def verify17(si):
    g = Grid(si)
    prices = np.array([216196296,36032716],dtype=np.int64)
    base = prices[:,None]*np.maximum(0,np.arange(200)-2)[None,:]
    _,_,reference = g.run((np.stack([np.zeros_like(base),base],1),0),second=True)
    tables = {(a,b):table17(g,a,b) for a,b in product(range(3),range(2))}
    assert sum(t[0].shape[0]*t[0].shape[1] for t in tables.values()) == 203
    corner = np.zeros((2,5,28,280),dtype=np.int64)
    rows = np.zeros((2,5,1,280),dtype=np.int64)
    cols = np.zeros((2,1,28,280),dtype=np.int64)
    tail = np.zeros((2,1,1,280),dtype=np.int64)
    for u,v in product(range(12),range(9)):
        a,r,c,b,touch,largest = tables[min(u,2),min(v,1)]
        width = (u+1)*(v+1)
        score = a+u*r+v*(c+b)+np.maximum(largest*(width-1),touch*width)
        d = ((6 if u==0 else 18 if u==1 else 3**(u+1)) *
             (20 if not v else 5**(v+1)) * width*(v+1))
        # At most 17 cells of load 1+1+12+9+9, plus 108 extra units.
        assert (17*32+108)*64*216196296*12*9**2+d < 2**63
        dest = (tail if v else cols) if u else (rows if v else corner)
        dest += (prices[:,None,None,None]*project17(score,u,v)+d-1)//d
    out = (corner+rows+cols+tail).reshape(2,140,280)
    low,high = out
    assert np.array_equal(high,reference)
    reverse = (np.stack([np.zeros_like(base),base[::-1]],1),0)
    _,_,ref_low = g.run(reverse,second=True)
    assert np.array_equal(low,ref_low)
    print('shape',si,'matched',out.size,'unmaximized layer sums')
    return out.size


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    checked = sum(verify17(i) for i in range(6))
    assert checked == 470400
    print('PASS',checked,'integer sums, including every choice of marks')
