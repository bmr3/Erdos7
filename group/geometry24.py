"""Independent finite geometry and reserve checks for Erdos7_rango10.

Usage: python3 geometry24.py /path/to/exact
Uses only the Python standard library. This checks the historical exports,
orbit representatives, reserve formulas, and ratio comparisons. It does
not regenerate the costs or certify the early decision to stop at a key.
"""
from collections import Counter
from csv import reader
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import json
import sys
if not __debug__:
    raise RuntimeError("Assertions required")
folder = Path(sys.argv[1] if len(sys.argv) > 1 else 'exact')
cases = ((0,2,0), (0,2,1), (1,0,0), (1,0,1), (1,2,1), (0,0,1))
rp = [left+right for left,right in product(permutations(range(2)),permutations(range(2,5)))]
cp = list(permutations(range(4)))
allcells = list(product(range(5),range(4)))
def grid(d,r,j):
    return tuple((x,y) for x,y in allcells if ((x>=2),y)!=(d,0) and (x,y)!=(r,j))
def transforms(s):
    return {tuple(sorted((p[x],q[y]) for x,y in s)) for p,q in product(rp,cp)}
shapes = [grid(*t) for t in cases]
orbs = [transforms(s) for s in shapes]
assert len(set.union(*orbs)) == sum(map(len,orbs))
raw = {tuple((x,y) for x,y in allcells if ((x>=2),y)!=(d,t) and (x,y)!=(r,j))
       for d,t in product(range(2),range(4)) for r,j in allcells if ((r>=2),j)!=(d,t)}
assert set.union(*orbs)==raw
def blocklist(s):
    return sorted({(int(x>=2),y) for x,y in s})
def encode(s):
    blocks = blocklist(s)
    assert len(blocks)==7
    return [(x,y,blocks.index((int(x>=2),y))) for x,y in s]
def decode(code):
    return (code//28,code//7%4,code%7)
def actions(s):
    blocks = blocklist(s)
    for p,q in product(rp,cp):
        if {(p[x],q[y]) for x,y in s}!=set(s):
            continue
        index = [blocks.index((b,q[y])) for b,y in blocks]
        action = [28*p[x]+7*q[y]+index[z] for x,y,z in map(decode,range(140))]
        assert sorted(action)==list(range(140))
        yield action+[140+j for j in action]
reps=Counter()
for c,s in enumerate(shapes):
    acts=list(actions(s))
    for i in range(280):
        ii=min(a[i] for a in acts)
        stabilizer=[a for a in acts if a[i]==ii]
        for q in range(140):
            reps[c,ii,min(a[q] for a in stabilizer)]+=1
assert sum(reps.values())==235200
print('PASS',len(raw),'deletion patterns, 6 orbits,',sum(reps.values()),'keys,',len(reps),'representatives')

def lines(name):
    return [json.loads(line) for line in (folder/(name+'.jsonl')).read_text().splitlines()]
def load(name):
    return json.loads((folder/(name+'.json')).read_text())

def weights(w,n):
    if isinstance(w[0],int):
        w=[w]
    assert len(w) in (1,3)
    assert all(len(v)==n and all(type(y) is int and 0<=y<=1000 for y in v) for v in w)
    mass=tuple(map(sum,zip(*w)))
    assert max(mass)<=1000
    return mass
@lru_cache(None)
def vertex(c,v):
    x,y,z=decode(v)
    return [((x==i),(y==j)+(z==t)) for i,j,t in encode(shapes[c])]
@lru_cache(maxsize=32000)
def area(c,q,h=-1,l=-1):
    return [[(6-2*X-x-2*(s==h))*(20-4*Y-y-4*(s==l))
            for s,((X,Y),(x,y)) in enumerate(zip(vertex(c,q),vertex(c,v)))] for v in range(140)]
def reserve(c,q,w,h=-1,l=-1):
    mass=weights(w,len(shapes[c]))
    loss=105000-40000*(h>=0)-24000*(l>=0)
    return [sum(map(int.__mul__,mass,a))-loss for a in area(c,q,h,l)]
def simple(c,q):
    return reserve(c,q,[1000]*len(shapes[c]))
allrows={}
worst=(Fraction(0),)
for name,n in [('early',12),('ordinary',1900),('projection',18),('terminal',89)]:
    records=lines(name)
    tbl={tuple(k):(aa,bb) for k,aa,bb in records}
    assert len(tbl)==len(records)==n
    for key,(aa,bb) in tbl.items():
        assert len(aa)==len(bb)==140
        for v,(a,b) in enumerate(zip(aa,bb)):
            assert type(a) is int and type(b) is int and a>=0 and a*120000<b*10**9
            if a*120000*worst[0].denominator>10**9*b*worst[0].numerator:
                worst=(Fraction(a*120000,10**9*b),name,key,v,a,b)
    allrows[name]=tbl
assert worst[0]==Fraction(9120124813,9120125000)
print('PASS',140*sum(map(len,allrows.values())),'strict comparisons, peak',*worst)
for c in range(6):
    simple_rows=[simple(c,q) for q in range(140)]
    assert allrows['early'][c,0][1]==[simple_rows[v][v] for v in range(140)]
    for v,b in enumerate(allrows['early'][c,1][1]):
        assert any(75*r[v]==b for r in simple_rows)
used=set()
for p,c,i,q,w,ceil in lines('weights29'):
    key=c,i,q
    assert p==29 and key in reps and key not in used
    used.add(key)
    a,b=allrows['ordinary'][key]
    assert reserve(c,q,w)==b
    assert max((x*120000+y-1)//y for x,y in zip(a,b))==ceil
assert used==set(allrows['ordinary'])
projected=set()
for p,c,i,q,opts,mask in load('extra29'):
    key=c,i,q
    assert p==29 and key in reps and key not in used and mask==2
    used.add(key)
    for j,(marker,w) in enumerate(opts):
        assert marker is None or 0<=marker<280
        assert reserve(c,q,w)==allrows['projection'][key+(j,)][1]
        projected.add((*key,j))
assert projected==set(allrows['projection'])
assert (2,207,47) not in used and (2,207,47) in reps
used.add((2,207,47))
assert len(used)==1903
print('PASS 1903 refined keys are distinct representatives, covering',sum(reps[k] for k in used),'original keys')
term=load('finish')
special={(l,i):w for l,i,w in term['special']}
assert len(special)==len(term['special'])
cells=set(range(16))
expected=({(h,-1,-1) for h in cells-{3}} | {(3,l,-1) for l in cells-{1,11,14}} |
          {(3,l,i) for l in [1,11,14] for i in range(280)})
with (folder/'leaves.csv').open() as file:
    it=reader(file)
    next(it)
    leaves=[tuple(map(int,r)) for r in it]
assert len(leaves)==len(expected)==868 and {r[:3] for r in leaves}==expected
terminal=set()
for h,l,i,d,v,a,b,m in leaves:
    assert d in (0,1) and (d==0 or i>=0)
    k=h,l,(i if d else -1)
    terminal.add(k)
    A,B=allrows['terminal'][k]
    assert 0<=v<140 and A[v]>=a and B[v]==b and (a*120000+b-1)//b==m
assert terminal==set(allrows['terminal'])
for h,l,i in terminal:
    w=special.get((l,i),term['first'][h] if l<0 else term['second'][l])
    assert reserve(2,47,w,h,l)==allrows['terminal'][h,l,i][1]
print('PASS 868 leaves,',sum(r[3] for r in leaves),'additional discounts, reserve checks on all 2019 exported rows')
