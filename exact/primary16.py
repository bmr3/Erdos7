"""External exact audit of all Primary15 keys, including every secondary choice.

Run compile.sh and build coarse16.so in this directory before launching.
The first filter interpolates only the coarse Jensen bound. In particular
it never interpolates the minimum of the coarse and refined bounds.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from collections import Counter
from functools import lru_cache
from multiprocessing import Pool
from pathlib import Path

for env in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[env] = '1'
import numpy as np
import clipped as C
import secondary16 as secondary

if not __debug__:
    raise RuntimeError('Assertions required')

data = Path(C.__file__).resolve().parent
S, W, U, V = C.S, C.W, C.U, C.V
assert (S,W,U,V) == (10**9,1000,12,9)
LIMIT = S-20
FLOOR = 800000
assert FLOOR*3 == 20*120000
assert 20*64*400*S*U*V**2+3**U*5**V*U*V**2 < 2**63
assert (U+2)*(V+1)<200
SPECIAL = {(2,j,47) for j in (11,151,207)}
coarse16 = ct.CDLL(str(Path(__file__).resolve().with_name('coarse16.so'))).coarse16
coarse16.argtypes = C.lib.argtypes
coarse16.restype = None


def keys(c):
    """Verify the entire orbit map (theta,v) -> (theta0,v0).

    The grid constructor checks preservation of all four incidence matrices.
    The same row, column and block permutations act on the leading vertex.
    """
    g = C.Grid(c)
    d,r,k = C.cases[c]
    assert g.g == [(int(i>=2),i,t) for i in range(5) for t in range(4)
                   if (int(i>=2),t)!=(d,0) and (i,t)!=(r,k)]
    for m,p in g.aut:
        assert sorted(map(int,p)) == list(range(g.n))
        assert np.array_equal(m[140:],140+m[:140])
        assert np.array_equal(g.x[m[:140]//28][:,p],g.x[np.arange(140)//28])
        assert np.array_equal(g.y[m[:140]%28][:,p],g.y[np.arange(140)%28])
    count = Counter()
    for j in range(280):
        j0 = int(g.rep[j])
        maps = [m[:140] for m,p in g.aut if m[j]==j0]
        best = np.minimum.reduce(maps)
        for v,v0 in enumerate(best):
            assert any(m[v]==v0 for m in maps)
            count[(c,j0,int(v0))] += 1
    assert sum(count.values()) == 39200
    return count


def early(c):
    g = C.Grid(c)
    reps = keys(c)
    weights = C.blending()
    assert (weights>=0).all() and (weights.sum(0)==75).all()
    p = C.tabla(29)
    costs, funds = g.run(p)
    assert int(funds.min()) >= FLOOR
    scale = funds@weights
    assert int(scale.min()) >= 75*FLOOR
    rows = []
    # At mode 0 the two layer laws are affine on the whole retained
    # interval. Interpolation has total weight 3 * 5 * 5 = 75.
    def worst(z):
        return C.ratio(z@weights,scale).reshape(140,140).max(1)
    for j in sorted(set(map(int,g.rep))):
        mx = worst(costs[:,j])
        discount = int(mx.max()) > LIMIT
        if discount:
            y, b = g.run(p,j)
            assert np.array_equal(b,funds)
            mx = worst(y[:,j])
        for v in range(140):
            if (c,j,v) in reps:
                rows.append((c,j,v,int(discount),int(mx[v])))
    return rows

@lru_cache(None)
def grid(c,v):
    g = C.Grid(c)
    assert 0<=v<140
    C.condition(g,v)
    assert g.x.max()<=3 and g.y.max()<=10 and g.n in (16,17)
    return g


def prices(g,j,w,ks):
    n = g.n
    if w is None:
        w = [[W]*n]
    w = np.array(w,dtype=np.int64).reshape(len(ks),n)
    assert (w>=0).all() and (w.sum(0)<=W).all()
    reserve = g.mass@w.sum(0)-105*W
    assert reserve.min()>=FLOOR
    a = 0
    slope = 0
    for m,k in enumerate(ks):
        pr,sl = C.tabla(29,k)
        slope += sl
        d = 49*(6-k)-42
        mult = d-np.maximum(0,42*g.h[j]+49*(1-k))
        assert mult.min()>=0 and mult.max()<=d
        a += C.ceildiv((pr[:,0,:,None]*mult+pr[:,1,:,None]*d)*w[m],d*W)
    assert a.min()>=0 and a.max()<=400*S and a.shape==(41,200,n)
    assert np.all(np.diff(a,axis=1)>=0)
    def lin(t,r):
        return n+12+4*(1+t)+8*(1+r)+(1+t)*(1+r)
    tail = C.up(slope*(lin(U+C.F(1,2),C.F(1,4))/3**U+lin(C.F(1,2),V+C.F(1,4))/5**V))
    return a,reserve,tail


def coarse(g,a,lib):
    out = np.empty((140,280),dtype=np.int64)
    two = np.empty((len(a),140,280),dtype=np.int64)
    inp = [g.mark,g.x,g.y,a,out,two]
    assert all(x.dtype==np.int64 and x.flags.c_contiguous for x in inp)
    lib(g.n,U,V,len(a),*(x.ctypes.data for x in inp))
    assert out.min()>=0 and out.max()<100*S
    return out,two


def direct(task):
    q,c,j,v,w,expected = task
    assert q==29 and 0<=j<280
    g = grid(c,v)
    if w is None:
        ks = (2,)
    elif type(w[0]) is int:
        assert len(w)==g.n and all(type(x) is int and 0<=x<=W for x in w)
        ks = (2,)
    else:
        secondary.checkw(g,w)
        ks = (1,2,3)
    a,r,tail = prices(g,j,w,ks)
    out,two = coarse(g,a,coarse16)
    A = (out[:,j]+tail).copy()
    cut = (r*LIMIT)//(120*W)
    pre = int(C.ratio(A,r).max())
    fail = int((A>cut).sum())
    if fail:
        sec = np.zeros((8,140,280),dtype=np.int64)
        inp = [g.mark,g.x,g.y,a,A,two]
        C.ff.improve(g.n,U,V,len(a),*(x.ctypes.data for x in inp),int(j),cut.ctypes.data,0,sec.ctypes.data)
    post = int(C.ratio(A,r).max())
    return c,j,v,expected,pre,fail,post,int(r.min())


def pending(earlyrows):
    L = [json.loads(l) for l in (data/'weights29.jsonl').read_text().splitlines()]
    A = {tuple(a[:3]) for a in earlyrows if a[-1]>LIMIT}
    B = {tuple(l[1:4]) for l in L}
    assert len(B)==len(L)==1900 and len(A)==2112
    assert B.isdisjoint(SPECIAL) and (B|SPECIAL) <= A
    return [[29,c,j,v,None,None] for c,j,v in sorted(A-B-SPECIAL)]+sorted(L,key=lambda a:-a[5])


def verify(earlyrows,hardrows,secrows):
    covered = Counter()
    for c in range(6):
        covered.update(keys(c))
    assert len(covered)==40698 and sum(covered.values())==235200
    assert len(earlyrows)==len(covered) and {tuple(t[:3]) for t in earlyrows}==set(covered)
    targets = pending(earlyrows)
    assert len(hardrows)==len(targets)==2109
    assert {tuple(t[:3]) for t in hardrows}=={tuple(t[1:4]) for t in targets}
    assert min(t[7] for t in hardrows)>=FLOOR
    assert all(t[6]<=LIMIT and t[6]<=t[4] and (t[3] is None or t[6]==t[3]) for t in hardrows)
    secondary.verify(secrows)
    group = {
        'coarse0': [a for a in earlyrows if a[3]==0 and a[-1]<=LIMIT],
        'coarse7': [a for a in earlyrows if a[3]==1 and a[-1]<=LIMIT],
        'middle': [a for a in hardrows if a[3] is None],
        'weighted': [a for a in hardrows if a[3] is not None],
        'secondary': list(SPECIAL),
    }
    total = nkeys = 0
    for name,rows in group.items():
        size = sum(covered[tuple(t[:3])] for t in rows)
        total += size
        nkeys += len(rows)
        args = [] if name=='secondary' else ['max ceil',max(t[-1 if name.startswith('coarse') else 6] for t in rows)]
        print('PASS',name,'reps',len(rows),'raw keys',size,*args)
    assert total==235200 and nkeys==40698
    for c in range(6):
        rows = [r for r in covered if r[0]==c]
        assert sum(covered[r] for r in rows) == 39200
        print('shape',c,'orbits',len(rows),'raw keys',39200)
    worst = max(hardrows,key=lambda r:r[6])
    assert worst[6]==LIMIT and worst[:3] in ((3,187,49),[3,187,49])
    print('PASS all',total,'keys,',nkeys,'orbits. Max ceil',LIMIT,'at shape, xi7, vertex',*worst[:3])
    payload = [sorted(earlyrows),sorted(hardrows),sorted(secrows)]
    encoded = json.dumps(payload,separators=(',',':'))+'\n'
    print('SHA256 of the recomputed summaries',hashlib.sha256(encoded.encode()).hexdigest())
    print('External arithmetic only. This is not a Lean proof of Primary15.')
    return encoded


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--summary',type=Path)
    args = parser.parse_args()
    with Pool(args.jobs) as p:
        earlyrows = sum(p.map(early,[3,4,2,1,5,0],chunksize=1),[])
        hardrows = p.map(direct,pending(earlyrows),chunksize=1)
        secrows = p.map(secondary.compute,list(secondary.tasks()),chunksize=1)
    encoded = verify(earlyrows,hardrows,secrows)
    if args.summary:
        args.summary.write_text(encoded)


if __name__ == '__main__':
    main()
