"""Optional strengthening. Rebuild the tight case, then use the ungrouped comparison at every vertex."""
from pathlib import Path
from fractions import Fraction as F
import numpy as np
import later24 as data
import peak24 as peak
if not __debug__:raise RuntimeError()
assert peak.b==9086482562 and peak.B==1094415
data.LEAN=Path(__file__).resolve().parents[1]/'Lean'
front=F(434374942643,434375000000)  # checked against all blends by front24.py
old=F(9120124813,9120125000)
secondary=F(0)
seen=count=0
for name,key,rows in data.all_tasks():
    for row in rows:
        if name=='secondary' and row[2]>data.LIMIT[key[1]]: continue
        a,r=data.decode(row)
        if name=='ordinary' and key[:3]==(3,187,49):
            assert key[6]==peak.word and a[39]==9120124813 and r[39]==peak.B
            a[39]=peak.b
            seen+=1
        count+=len(a)
        for j in np.flatnonzero(a*120000>999999000*r):
            q=F(int(a[j])*120000,int(r[j])*10**9)
            if q>secondary:
                secondary=q
                who=(key[:3],int(j))
assert count==495180 and seen==1
assert secondary==F(625312399,625312500) and who==((2,11,37),46)
assert F(999999000,10**9)<secondary<front<F(999999868,10**9)
assert 1-front>6*(1-old)
print('PASS one replacement, all',count,'ungrouped later comparisons. Peak',secondary,who)
print('PASS global ratio with front24',front,'margin',1-front,'over 6 times the original margin')
