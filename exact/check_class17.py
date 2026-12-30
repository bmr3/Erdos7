"""Audit the upper bounds of MaxClass17 and Bands17 against calc.so.

The C reference enumerates all 280 marks and all gains.  Here only
branch, column and block marginals are projected, with the rounding
inside the sum.  The external comparison is separate from the Lean
theorem proving an upper bound for arbitrary nonnegative cell prices
times the hinge (n-2)_+.
"""
from itertools import product
import numpy as np
from soporte import Grid, cases


def groups(g):
    br, row, col = np.array(g.g).T
    pairs = sorted(set(zip(br,col)))
    block = np.array([pairs.index((a,c)) for a,c in zip(br,col)])
    b,d,c,k = np.array(list(product(range(2),range(2),range(4),range(7)))).T
    chosen_row = np.arange(5)[:,None] == row
    chosen_col = c[:,None] == col
    chosen_block = k[:,None] == block
    chosen_branch = b[:,None] == br
    align = (chosen_block & (chosen_branch | chosen_col)).any(-1)
    return (b,d,chosen_row,chosen_col,chosen_block,chosen_branch,align)


def marginals(g,kernel,s,t):
    b,d,row,col,block,branch,align = kernel
    x = 4-g.x if not s else np.full((1,g.n),4 if s==1 else 2)
    y = 16-g.y if not t else np.full((1,g.n),4)
    w = x[:,None,:]*y
    def totals(mask):
        return np.einsum('ijk,mk->ijm',w,mask)
    rows = totals(row)
    rm = np.where(d==0,rows[:,:,:2].max(-1,keepdims=True),rows[:,:,2:].max(-1,keepdims=True))
    top = w.max(-1,keepdims=True)
    opposite = (w[:,:,None,:]*(col & ~branch)).max(-1)
    kb = totals(block)
    intercept = (np.where(b==d,rm,opposite) + totals(col & branch) +
                 np.where(align,kb,top))
    return intercept, rm, totals(col)+kb, top


def summary24(g,si,s,t):
    # Coordinates of the 24 labels, with singleton extra dimension
    # for broadcasting against individual cells, rows or columns.
    b,d,h,e = np.array(list(product(range(2),range(2),range(3),range(2)))).T[:,:,None]
    br,row,col = np.array(g.g).T
    pairs = sorted(set(zip(br,col)))
    block = np.array([pairs.index((a,c)) for a,c in zip(br,col)])
    tag = np.array([0 if c==0 else 1 if c==cases[si][-1] else 2 for c in range(4)])
    side = (np.arange(7)>=3+cases[si][0])
    assert np.array_equal(side,np.array(pairs)[:,0])
    x = 4-g.x if not s else np.full((1,g.n),4 if s==1 else 2)
    y = 16-g.y if not t else np.full((1,g.n),4)
    w = x[:,None,:]*y
    def total(m):
        return np.einsum('ijk,mk->ijm',w,m)
    def pool(m,v):
        return (v[:,:,None,:]*m).max(-1)
    row_cost = pool(d==(np.arange(5)>=2),total(np.arange(5)[:,None]==row))
    col_cost = pool(h==tag,total(np.arange(4)[:,None]==col))
    blocks = total(np.arange(7)[:,None]==block)
    block_cost = pool(e==side,blocks)
    opposite = pool((b!=br)&(h==tag[col]),w)
    cc = np.arange(4)[None,:,None]
    selected = ((b[:,None,:]==br)&(cc==col))
    coord_c = (w[:,:,None,None,:]*selected).sum(-1)
    coupled = (coord_c*(h==tag)).max(-1)
    # For each label and block, test existence of a column in the
    # requested stripe satisfying aligned, as in the Lean definition.
    ok = ((b==br)[:,None,:] | (cc==col)) & (h==tag)[:,:,None]
    aligned = (ok[:,:,None,:] & (np.arange(7)[:,None]==block)).any(axis=(1,3))
    matched = pool((e==side)&aligned,blocks)
    intercept = np.where((b==d).ravel(),row_cost,opposite)+coupled
    return intercept,row_cost,col_cost,block_cost,matched,w.max(-1,keepdims=True)


def project(a,u,v):
    dims = (2,2,3,2) if a.shape[-1]==24 else (2,2,4,7)
    x = a.reshape(a.shape[:-1]+dims)
    out = x.copy()
    for i,j,k in product(range(2),repeat=3):
        axes = tuple(a for a,y in zip((-3,-2,-1),(i,j,k)) if y)
        m = u**i * v**(j+k)
        if axes and m:
            out += m*x.max(axis=axes,keepdims=True)
    return out.reshape(a.shape)


def audit(si):
    g = Grid(si)
    kernel = groups(g)
    tables = {(s,t):marginals(g,kernel,s,t) for s,t in product(range(3),range(2))}
    bands = {(s,t):summary24(g,si,s,t) for s,t in tables}
    rate = 36032716
    out = np.zeros((5,28,112),dtype=np.int64)
    out24 = np.zeros((5,28,24),dtype=np.int64)
    for u,v in product(range(12),range(9)):
        a,r,c,m = tables[min(2,u),min(1,v)]
        score = a+u*r+v*c+((u+1)*(v+1))*m
        den = ((6 if not u else 18 if u==1 else 3**(u+1)) *
               (20 if not v else 5**(v+1)) * (u+1)*(v+1)**2)
        assert int(score.max())*rate*(u+1)*(v+1)**2+den < 2**63
        out += (rate*project(score,u,v) + den-1)//den
        i,r,c,k,h,m = bands[min(2,u),min(1,v)]
        score24 = i+u*r+v*c+np.maximum((v+1)*h,m+v*k)+((u+1)*(v+1))*m
        assert int(score24.max())*rate*(u+1)*(v+1)**2+den < 2**63
        out24 += (rate*project(score24,u,v) + den-1)//den
    base = np.array([0,rate])[:,None]*np.maximum(0,np.arange(200)-2)[None,:]
    _,_,raw = g.run((np.stack([np.zeros_like(base),base],1),0),second=True)
    # The first row axis has two entries on branch 0 and three on branch 1.
    label = [56*b+28*(r>=2)+7*c+k
             for b,r,c,k in product(range(2),range(5),range(4),range(7))]
    out = out.reshape(140,112)
    assert (out[:,label]>=raw).all()
    assert np.array_equal(out.max(-1),raw.max(-1))
    def stripe(c):
        return 0 if c==0 else 1 if c==cases[si][-1] else 2
    map24 = [12*b+6*d+2*stripe(c)+(k>=3+cases[si][0])
             for b,d,c,k in product(range(2),range(2),range(4),range(7))]
    out24 = out24.reshape(140,24)
    assert (out24[:,map24]>=out).all()
    assert np.array_equal(out24.max(-1),raw.max(-1))
    print('shape',si,'all',raw.size,'inequalities, equal maxima at all 140 vertices')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for i in range(6):
        audit(i)
    print('PASS all 235200 comparisons and 840 maxima with both 112 and 24 classes')
