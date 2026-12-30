"""External audit of a proposed column/block reduction for continuation prices.

Counts marks remaining in the outer maximum only. Lean proves a subset of these
reductions, including row transport and concentration into a single
column. The full reachability counts are external cross-checks.
"""
from itertools import combinations_with_replacement, product
import numpy as np
from blend17 import summaries
from check_rows18 import undominated
from soporte import Grid
from verified_prices import grouped

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def prices():
    z, _ = grouped((23, 29, 12, 16, 6), 6, 1, knew=(2, 4, 4, 6, 8, 12, 16))
    z = z[2:]
    assert z.shape == (39, 2, 200) and (~z[:, 0].any(axis=1)).sum() == 12
    f = {q: (z[:, 0]*q+21)//22+z[:, 1] for q in (5, 11, 17, 22)}
    f[0] = np.zeros_like(z[:, 1])
    assert all((np.diff(x) >= 0).all() for x in f.values())
    count = 0
    # The row and branch marks stay fixed. The common row weight factors out.
    for flat in (False, True):
        u,v,e,h = np.indices((12,8 if flat else 1,2,2)).reshape(4,-1)
        U,V = u+1,v+1+int(flat)
        D,L = U*V,1+e+h*U
        weights = (4,) if flat else (6,11,16)
        for a,b in combinations_with_replacement(sorted(f),2):
            for x,y in combinations_with_replacement(weights,2):
                X,Y = x*f[a],y*f[b]
                # Transfer m marks onto an empty cell or onto one with k=1.
                for m,k in ((1,0),(2,0),(1,1)):
                    if k and a == b and a not in (0,22):
                        continue
                    T,M = m*V,L+k*V
                    assert (M+T+D < 200).all()
                    old,new = X[:,L+T]+Y[:,M],X[:,L]+Y[:,M+T]
                    assert (old <= new).all()
                    old += np.maximum(X[:,L+T+D]-X[:,L+T],Y[:,M+D]-Y[:,M])
                    new += np.maximum(X[:,L+D]-X[:,L],Y[:,M+T+D]-Y[:,M+T])
                    assert (old <= new).all()
                    count += old.size
    return count

def groups():
    keys = list(summaries())
    for s in range(6):
        g = Grid(s)
        ms = {tuple([22]*g.n)}
        ms.update(tuple(22-np.maximum(6*g.h[j]-7, 0))
                  for ss, j, _, enabled, _ in keys if s == ss and enabled)
        yield g, sorted(ms, reverse=True)

def orders(g, ms, flat, branch):
    # At an absent cell use zero price and any formal weight (here the minimum).
    a = np.zeros((len(ms),5,4), dtype=np.int64)
    p = np.full((28,5,4), 6, dtype=np.int64)
    for j, (_,r,c) in enumerate(g.g):
        a[:,r,c] = [mu[j] for mu in ms]
        p[:,r,c] = 16-g.y[:,j]
    if flat:
        p[:] = 4
    r = slice(2,5) if branch else slice(0,2)
    a,p = a[:,None,r],p[None,:,r]
    low,high = a[...,None],a[...,None,:]
    ok = (low <= high) & (p[...,None] <= p[...,None,:])
    merge = ok & ((low < high) | (low == 0) | (low == 22))
    return [v.all(axis=2).reshape(-1,4,4) for v in (ok,merge)]

def reachable(g, ms, flat, branch):
    """Move all marks at i to j, possibly merging, within one branch."""
    cs = list(range(4))
    states = [(i,) for i in cs]+list(combinations_with_replacement(cs,2))
    ok,merge = orders(g,ms,flat,branch)
    d = np.zeros((len(ms)*28,len(states),len(states)), dtype=bool)
    for h,s in enumerate(states):
        d[:,h,h] = True
        for i,j in product(set(s),cs):
            if i == j:
                continue
            target = tuple(sorted(j if q == i else q for q in s))
            d[:,h,states.index(target)] |= (merge if j in s else ok)[:,i,j]
    for k in range(len(states)):
        d |= d[:,:,k,None] & d[:,None,k,:]
    blocks = sorted({(b,c) for b,r,c in g.g})
    codes = [states.index(tuple(sorted([c]+[j]*(b==branch))))
             for c in cs for b,j in blocks]
    return d[:,np.array(codes)[:,None],codes].reshape(-1,4,7,4,7)

def compare(g,ms):
    # Dropping the column or block gives a coefficient containing v.
    # Those projections require comparisons only when v>0 (flat weight).
    flat = reachable(g,ms,True,0) & reachable(g,ms,True,1)
    col = flat.any(axis=4).all(axis=2)  # every old block has a new choice
    blk = flat.any(axis=3).all(axis=1)  # every old column has a new choice
    d = reachable(g,ms,False,0) & reachable(g,ms,False,1)
    assert (~d | flat).all()
    d &= col[:,:,None,:,None] & blk[:,None,:,None,:]
    d = d.reshape(-1,28,28)
    # Representatives of maximal classes for this preorder.
    keep = ~(d & (~d.transpose(0,2,1) | (np.arange(28)[:,None] > np.arange(28)))).any(axis=2)
    assert (d & keep[:,None,:]).any(axis=2).all()
    return keep.reshape(-1,28,28)

def audit():
    total,after,before,ng = 0,0,0,0
    for g,ms in groups():
        keep = compare(g,ms)
        rows = np.array([sum(len(undominated(g,mu,x)) for x in range(5)) for mu in ms])
        copies = np.full(len(ms),27)
        assert set(ms[0]) == {22}
        copies[0] += 12
        ng += len(ms)
        total += int(keep.sum())
        before += int((copies * 2 * rows * 28**2).sum())
        after += int((copies * 2 * rows * keep.sum(axis=(1,2))).sum())
    return ng,total,before,after


def transported():
    # Reconstruct signature classes directly, independent of the Lean maps.
    peaks = base = focused = general = 0
    for g,ms in groups():
        a = np.zeros((len(ms),5,4),dtype=int)
        for i,(_,r,c) in enumerate(g.g):
            a[:,r,c] = [m[i] for m in ms]
        counts = np.zeros(len(ms),dtype=int)
        for j in [1,2,3]:
            other = np.delete(a,j,axis=2).max(axis=2)
            counts += ((a[:,:,j] == 22) | (a[:,:,j] > other)).all(axis=1)
        # Independently enumerate eligible columns at each vertex.
        ok = np.zeros((len(ms),28),dtype=bool)
        for j in [1,2,3]:
            win = ((a[:,:,j] == 22) | (a[:,:,j] > np.delete(a,j,axis=2).max(axis=2))).all(axis=1)
            undimmed = (g.y[:,[i for i,(_,_,c) in enumerate(g.g) if c == j]] == 0).all(axis=1)
            ok |= win[:,None] & undimmed
        assert np.array_equal(ok.sum(axis=1),np.array([0,15,24,28])[counts])
        def leaders(m):
            return [i for i in range(5) if all((i<2)!=(j<2) or not np.array_equal(m[i],m[j])
                                              for j in range(i))]
        copies = np.full(len(ms),27)
        copies[0] += 12
        rows = np.array([sum(len(undominated(g,mu,x)) for x in leaders(m)) for mu,m in zip(ms,a)])
        keep = compare(g,ms).sum(axis=2)
        assert (keep[ok] == 2).all()
        peaks += int(copies @ np.array([28*len(leaders(m)) for m in a]))
        base += int(copies @ (rows*2*784))
        focused += int(copies @ (rows*2*(784-26*ok.sum(axis=1))))
        general += int(copies @ (rows*2*keep.sum(axis=1)))
    return peaks,base,focused,general

if __name__ == '__main__':
    assert prices() == 1100736
    assert audit() == (207,42925,103130496,27282438)
    assert transported() == (550368,73297728,53186676,19428234)
    print("PASS 1100736 local tests for 39 continuation prices")
    print("PASS 550368 peaks, 73297728 marks after row transport, 53186676 after concentration")
    print("EXTERNAL full reachability: 42925 of 162288 pairs; 27282438 marks before transport,",
          "19428234 after transport")
