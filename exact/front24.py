"""Join the three actual ledgers, checking coverage before any comparison."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
from fractions import Fraction
from pathlib import Path
import re,json
import numpy as np
from collections import defaultdict
from primary16 import keys
from relax20 import Grid,signature,fixed,gettail,blending,LIMIT
from count20 import words,LEAN
from audit21 import data
if not __debug__:raise RuntimeError('Assertions required')
def decode(w):
    assert 0<=w<1<<8960
    return np.array([(w>>(64*i))%(1<<64) for i in range(140)],np.int64)
def bank(name,end,count):
    txt=(LEAN/'BankData21.lean').read_text().split('def '+name+' ')[1].split('def '+end+' ')[0]
    v=[decode(int(k,16)) for k in re.findall('0x[0-9a-f]+',txt)]
    assert len(v)==count
    return v
def all_later():
    s=set()
    for letter in 'ABCDEFG':
        ts=(LEAN/('Vector'+letter+'17.lean')).read_text()
        nums=re.findall(r'⟨⟨(\d+),(\d+),(\d+)⟩,\d+,0x[\da-f]+⟩',ts)
        for k,r,l in nums:
            u,v=divmod(int(k),140); c,j=divmod(u,280)
            assert int(r)>=800000 and int(l)<=LIMIT
            assert (c,j,v) not in s
            s.add((c,j,v))
    assert len(s)==2109
    return s
def main():
    plan,amounts,coupled,_,_=data()
    records=json.loads((LEAN.parent/'exact'/'summary16.json').read_text())[0]
    reps={}
    for s in range(6):reps.update(keys(s))
    allkeys=set(tuple(r[:3]) for r in records)
    assert len(records)==len(allkeys)==40698 and sum(reps.values())==235200 and set(reps)==allkeys
    buckets=defaultdict(list)
    for s,j,v,mode,u in records:
        assert mode in (0,1)
        if u<=LIMIT:buckets[s*560+2*j+mode].append(v)
    coarse={(g//560,g//2%280,v) for g,vs in buckets.items() for v in vs}
    rest=all_later()
    special={(2,j,47) for j in (11,151,207)}
    assert len(coarse)==38586 and len(buckets)==504
    assert coarse|rest|special==allkeys and len(coarse)+len(rest)+len(special)==len(allkeys)
    print('PASS 235200 initial keys, 40698 reps, partition',len(coarse),len(rest),len(special))
    H=bank('highWord','lowWord',6)
    L=bank('lowWord','pair0',504)
    cand=defaultdict(list)
    for g,_ in words('Plan18'):cand[signature(g)].append(g)
    assert len(cand)==207
    b=blending()
    assert np.all(b>=0) and np.all(b.sum(axis=0)==75)
    stack=[Grid(s) for s in range(6)]
    tot=0
    peak=Fraction(0)
    for g,lo in zip(sorted(buckets),L,strict=True):
        s=g//560;grid=stack[s]
        j=g//2%280
        assert 0<=lo.min()<=lo.max()<2**37 and 0<=H[s].min()<=H[s].max()<2**32
        fund=grid.mass@np.full(grid.n,1000)-105000
        assert fund.min()>=800000 and fund.max()<2**21
        (origin,)=cand[signature(g)]
        total=lo+H[s]+gettail(grid)
        for r in range(2,41):
            address=560*s if fixed[r] else origin
            grant=amounts[r,address]
            assert grant.min()>=0 and grant.max()<2**32
            total+=grant
        assert total.max()<2**37
        vv=np.array(buckets[g])
        a=(total@b).reshape(140,140)[vv]
        d=(fund@b).reshape(140,140)[vv]
        assert np.all(a*120000<=LIMIT*d)
        tot+=a.size
        for x,y in zip(*np.nonzero(a*120000>999999000*d)):
            z=Fraction(int(a[x,y])*120000,10**9*int(d[x,y]))
            if z>peak:peak=z;who=(s,j,int(vv[x]),int(y))
    assert tot==5402040 and peak==Fraction(434374942643,434375000000) and who==(2,207,11,47)
    print('PASS 504 groups and',tot,'budget blends. Largest relaxed ratio',peak,who)
    print('PASS exact match between groups, complete orbits and later keys')
if __name__=='__main__':main()
