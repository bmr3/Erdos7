"""Supply proposed band bounds. All data are rechecked by Lean."""
from pathlib import Path

from itertools import product
def cells(s):
    b,x,y=[(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)][s]
    for i,j in product(range(5),range(4)):
        a=int(i>=2)
        if (a,j)==(b,0) or (i,j)==(x,y):continue
        yield a,i,j,4*a+j-int(4*a+j>4*b)

def track(s,l,p,u,v):
    vals=[]
    vec=0
    for a,i,j,k in cells(s):
        x=2*(l//28==i)+(p//28==i)
        y=4*((l//7%4==j)+(l%7==k))+(p//7%4==j)+(p%7==k)
        z=[4-x,4,2][u]*[16-y,4][v]
        vec+=z<<(8*(4*i+j))
        vals.append(((a,i,j,k),z))
    sums=[[sum(z for t,z in vals if t[c]==q) for q in range(d)] for c,d in enumerate([2,5,4,7])]
    return [vec,*sums[0],*map(max,sums[1:]),max(z for _,z in vals)]

def data(s,l,p):
    m=[track(s,l,p,u,v) for u,v in product(range(3),range(2))]
    def bill(b):
        total=0
        for u,v in product(range(12),range(9)):
            t=m[2*min(2,u)+min(1,v)]
            raw=t[1+b]+t[3]*(u+1)+(t[4]+t[5])*(v+1)+t[6]*(u+1)*(v+1)
            den=(6 if not u else 18 if u==1 else 3**(u+1))*(20 if not v else 5**(v+1))
            total+=(41309500*raw+den-1)//den
        return total
    return max(map(bill,range(2))), '['+', '.join('⟨'+hex(w)+', ⟨'+','.join(map(str,t))+'⟩⟩' for w,*t in m)+']'

head='''import Bands26
namespace OddCoverTail26
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
set_option Elab.async false
'''
