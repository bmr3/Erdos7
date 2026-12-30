"""Check all integer inequalities and maxima without any native arithmetic package."""
import json
from csv import reader
from fractions import Fraction
from math import ceil

if not __debug__: raise RuntimeError("Assertions must be enabled")

def scan(file,n,lim):
    with open(file+'.jsonl') as f:
        data=list(map(json.loads,f))
    assert len(data)==n==len({tuple(row[0]) for row in data})
    best=None
    for key,a,b in data:
        assert len(a)==len(b)==140
        for i,(x,y) in enumerate(zip(a,b)):
            assert type(x)==type(y)==int and 0<=x<2**48 and 0<y<2**32
            assert x*120000<y*10**9
            pair=(Fraction(x*120000,y),key,i,x,y)
            if best is None or pair[0]>best[0]:best=pair
    assert ceil(best[0])==lim,(file,best)
    print(file,n,'max ceil',lim,'key, vertex, cost, reserve',best[1:])
    return best
if __name__=='__main__':
    sizes=[('early',12,999983978),('projection',18,999997184),('ordinary',1900,999999980),('terminal',89,999999610)]
    peak=max(scan(*t)for t in sizes)
    assert peak[1:]==([3,187,49],39,9120124813,1094415)
    cnt=sum(t[1]*140 for t in sizes)
    with open('leaves.csv')as f:cases=[tuple(map(int,l))for l in list(reader(f))[1:]]
    A={(h,-1,-1) for h in range(16) if h!=3}
    B={(3,l,-1) for l in range(16) if l not in [1,11,14]}
    C={(3,l,i) for l in [1,11,14] for i in range(280)}
    assert len(cases)==868 and {k[:3]for k in cases}==A|B|C
    assert sum(k[3] for k in cases)==58
    for k in cases:
        assert k[3] in (0,1) and 0<=k[4]<140 and k[5]>=0 and k[6]>0
        assert k[-1]==ceil(Fraction(k[5]*120000,k[6])) < 10**9
    for part,expected in [(A,999997689),(B,999997483),(C,999999610)]:
        m=max(k[-1]for k in cases if k[:3]in part)
        assert m==expected,(len(part),m)
    print('PASS',cnt,'inequalities,',len(cases),'terminal cases. Worst exact ratio =',peak[0]/10**9)
