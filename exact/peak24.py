"""Full NumPy evaluation at the tightest certificate. No spatial libraries,
no early exit, and no layer caches. Prices via the rational light/residual
recurrence rather than verified_prices.grouped. Run after exact/compile.sh.
"""
import os
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[name]='1'
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re
import numpy as np
from book16 import books, offset, TAGS, RESIDUAL, mask
if not __debug__: raise RuntimeError("Assertions required")

root=Path(__file__).resolve().parents[1]/'Lean'
src=''.join((root/('Ordinary%dReserve13.lean'%i)).read_text() for i in range(5))
word,=re.findall(r'⟨3,187,49,17,17,280,(0x[\da-f]+)⟩',src)
word=int(word,16)
# Shape 3 removes the large branch of column zero and (0,1).
cells=[(r,c) for r,c in product(range(5),range(4)) if not(r>=2 and c==0) and (r,c)!=(0,1)]
def label(r,c):
    return (int(r>=2),r,c,c+3*int(r>=2))
n=len(cells)
assert n==16
labels=np.array([label(*z) for z in cells])
ml=np.array(list(product(range(2),range(5),range(4),range(7))))
hit=(ml[:,None,:]==labels[None,:,:]).astype(np.int64)
h=hit[187].sum(1)
x=hit[39,:,1]+2*hit[49,:,1]
y=hit[39,:,2:].sum(1)+4*hit[49,:,2:].sum(1)
weights=np.array([[(word>>(30*z+10*k))%1024 for z in range(n)] for k in range(3)])
assert weights.sum(0).max()<=1000
B=int(((6-x)*(20-y)*weights.sum(0)).sum())-105000
assert B==1094415
tab=np.zeros((41,200,n),np.int64)
L,R=books()
slope=0
def up(a):return -(-a.numerator//a.denominator)
for k in range(1,4):
    if not weights[k-1].any():continue
    norm=10**9/(1-offset(k))
    p=F(6,7*(6-k))
    cf=np.zeros((41,2,16),np.int64)
    for r,s,j in product(range(41),range(2),range(16)):
        if r<=1:
            q=F((6,1)[r],7*(6-k)) if s and j+1==k else F(0)
        elif r<29:
            q=L.get((mask(*TAGS[r-2]),s,j),F(0))*(p if s else 1-p)
        else:
            q=R[s,j]*(p if s else 1-p) if (s,j)==RESIDUAL[r-29] else F(0)
        cf[r,s,j]=up(norm*q)
    slope+=int(cf.sum())
    c=cf@np.maximum(0,np.arange(200)-np.arange(1,17)[:,None])
    den=49*(6-k)-42
    a=den-np.maximum(0,42*h+49*(1-k))
    tab+=((a*c[:,0,:,None]+den*c[:,1,:,None])*weights[k-1]+1000*den-1)//(1000*den)
assert tab.min()>=0 and tab.max()<=400*10**9
tail=up(slope*(F(8*n+239+42*12,8*3**12)+F(8*n+239+76*9,8*5**9)))
q=np.arange(n)
base=1+hit.sum(2)
extras=hit[:140]
def evaluate(r):
    prices=tab[r]
    first=np.zeros(280,np.int64)
    second=np.zeros((280,n),np.int64)
    for u,v in product(range(12),range(9)):
        d=(u+1)*(v+1)
        w=(4-x if u==0 else 2)*(16-y if v==0 else 4)
        den=(6 if u==0 else 3**(u+1))*(20 if v==0 else 5**(v+1))
        inc=u*extras[:,:,1]+v*(extras[:,:,2]+extras[:,:,3])
        z=base+np.tile(inc,(2,1))
        t=prices[z,q]*w
        candidate=t.sum(1)+(prices[z+d,q]*w-t).max(1)
        g=candidate.reshape(2,5,4,7)
        # For each choice of free coordinates take its maximum before summation.
        proj={0:g}
        for axis in range(3):
            for i in range(1<<axis):
                proj[i+(1<<axis)]=proj[i].max(axis=axis+1,keepdims=True)
        a=g+u*proj[1]+v*(proj[2]+proj[4])+u*v*(proj[3]+proj[5])+v*v*(proj[6]+u*proj[7])
        den1=den*d*(v+1)
        first+=(a.ravel()+den1-1)//den1
        # All choices of the extra row, column and block, without repetitions when their coefficient is zero.
        extra=inc if u and v else inc[:28] if v else inc[::28] if u else inc[:1]
        z=base[:,None,:]+extra
        b=prices[z,q]*w
        both=prices[z+d,q]*w-b
        apart=(prices[z+1,q]*w-b)+(prices[z+d-1,q]*w-b).max(axis=2,keepdims=True)
        options=(b.sum(2,keepdims=True)+np.maximum(both,apart)).max(1)
        second+=(options+den-1)//den
    final=np.minimum(first,second.max(1))
    if r==0:return int(first[187]),int(final[187])
    return int(first.max()),int(final.max())
a=b=tail
print('reserve',B,'tail',tail,flush=True)
for r in range(41):
    coarse,refined=evaluate(r)
    a+=coarse
    b+=refined
    print(r,coarse,refined,flush=True)
assert b<=9120124813 and 120000*b<10**9*B
print('PASS exhaustive tight vertex, upper before and after refinement',a,b,'stored',9120124813,'reserve',B,'ratio',F(120000*b,10**9*B))
