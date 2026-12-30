from fractions import Fraction as F
from itertools import product, permutations
from functools import lru_cache
import ctypes as ct
import numpy as np
import json,sys
from pathlib import Path
if not __debug__: raise RuntimeError('No usar -O')
lib=ct.CDLL(str(Path(__file__).resolve().with_name('calc.so'))).bound
lib.argtypes=[ct.c_int]*4+[ct.c_void_p]*6
lib.restype=None
S=10**9
W=1000
U,V=12,9
cases=((0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1))
def up(x):return -(-x.numerator//x.denominator)
def ceildiv(x,d):return (x+d-1)//d
def prices(profile):
    p8,p9,k8,k9,k17=profile
    P=(7,11,13,17,19,p8,p9)
    K=(2,4,4,k17,8,k8,k9)
    J=max(K)
    def nil():return [F(0)]*(J+1)
    # Strata T7=0 and T7>0 before applying the spatial discount.
    d=F(0)
    pure=[(nil(),nil()) for _ in P]
    rest=[nil(),nil()]
    for a in [0,1]:
        m=nil();m[1]=mean=prob=F(1-a)
        for i,(p,k) in enumerate(zip(P,K)):
            den=p-1-k; c=F(p-1,den)
            r=pure[i][a]; t=rest[a]
            tail=prob-sum(m[:k]);moment=mean-sum(j*m[j] for j in range(1,k))
            assert tail>=0 and moment>=k*tail
            d+=(moment-k*tail)/den
            r[1]+=tail/den
            t[1]+=(moment-tail)/den
            for j in range(1,k):
                b,f=divmod(k,j)
                z=b+int(f>0)
                v=m[j]/den
                r[z]+=v
                t[b]+=(j-f)*v
                if f:t[b+1]+=f*v
                t[z]-=v
            if not i:
                prob=1-c/p if not a else c/p
                mean=prob if not a else c/(p-1)+prob
                m=nil()
                if not a:m[1]=prob
                else:
                    for j in range(2,J):m[j]=c*(p-1)/p**j
            else:
                new=nil()
                for j in range(1,J):
                    for h in range(1,(J-1)//j+1):
                        new[j*h]+=m[j]*(1-c/p if h==1 else c*(p-1)/p**h)
                m=new;mean*=1+c/(p-1)
    assert 0<=d<1
    # column 0 is discounted by rho/(11/14). The 7-current row never is.
    rows=[(nil(),[x*w for x in pure[0][0]]) for w in (F(6,7),F(1,7))]+pure[1:]
    for a in range(2):
        for j in range(1,J+1):
            if rest[a][j]:
                pair=(nil(),nil());pair[a][j]=rest[a][j];rows.append(pair)
    coef=np.array([[[up(x*S/(1-d)) for x in z] for z in r] for r in rows],dtype=np.int64)
    assert coef.min()>=0 and sum(map(int,coef.flat))<2*S and len(rows)<=90
    return coef@np.maximum(0,np.arange(200)-np.arange(J+1)[:,None]),int(coef.sum())
class Grid:
 def __init__(self,case):
    d,r,k=cases[case]
    self.g=g=[(int(j>=2),j,t)for j in range(5)for t in range(4)if (int(j>=2),t)!=(d,0) and(j,t)!=(r,k)]
    self.n=n=len(g)
    def idx(z):return (np.unique(z)[:,None]==z).astype(np.int64)
    b,r,c=np.array(g).T
    B,R,C,T=map(idx,(b,r,c,4*b+c))
    zz=np.array(list(product(range(2),range(5),range(4),range(7))))
    self.mark=np.array([m[zz[:,a]]for a,m in enumerate([B,R,C,T])])
    self.h=self.mark.sum(0)
    self.x=3*R
    self.y=(5*(C[:,None,:]+T)).reshape(28,n)
    self.mass=((6-self.x[:,None,:])*(20-self.y)).reshape(140,n)
    self.aut=[]
    blocks=sorted(set(zip(b,c)))
    for u,v,l in product(permutations(range(2)),permutations(range(2,5)),permutations(range(4))):
        z=u+v
        gp=[(b,z[r],l[c])for b,r,c in g]
        if set(gp)!=set(g):continue
        t=[blocks.index((b,l[c]))for b,c in blocks]
        p=np.array([g.index(i)for i in gp])
        m=np.array([140*b+28*z[r]+7*l[c]+t[h]for b,r,c,h in zz])
        assert len(set(m))==280 and np.array_equal(self.mark[:,m,:][:,:,p],self.mark)
        assert np.array_equal(self.mass[m[:140]][:,p],self.mass)
        self.aut.append((m,p))
    self.rep=np.array([min(m[j]for m,p in self.aut)for j in range(280)])
 def run(self,P,ix=-1,w=None,extra=None,second=False):
    assert isinstance(ix,(int,np.integer)) and -1<=ix<280
    if w is None:w=[W]*self.n
    assert len(w)==self.n and all(0<=i<=W and int(i)==i for i in w)
    w=np.array(w,dtype=np.int64)
    reserve=self.mass@w-105*W
    assert reserve.min()>0
    pr,slope=P
    mult=154-np.maximum(42*self.h[ix]-49,0) if ix>=0 else np.full(self.n,154)
    if extra is not None:
        assert 0<=extra<280 and ix>=0
        mult=154-np.maximum(0,42*self.h[ix]+6*self.h[extra]-49)
    assert mult.min()>=0 and mult.max()<=154
    a=ceildiv((pr[:,0,:,None]*mult+pr[:,1,:,None]*154)*w,154*W)
    assert a.min()>=0 and a.max()<=400*S
    assert 20*64*400*S*U*V**2+3**U*5**V*U*V**2<2**63
    assert (U+2)*(V+1)<200 and 0<self.n<=20
    out=np.empty((140,280),dtype=np.int64)
    two=np.empty_like(out)
    inp=[self.mark,self.x,self.y,a,out,two]
    assert all(x.dtype==np.int64 and x.flags.c_contiguous for x in inp)
    lib(self.n,U,V,len(pr),*(x.ctypes.data for x in inp))
    def lin(t,r):return self.n+12+4*(1+t)+8*(1+r)+(1+t)*(1+r)
    tail=up(slope*(lin(U+F(1,2),F(1,4))/3**U+lin(F(1,2),V+F(1,4))/5**V))
    assert out.min()>=0 and out.max()<100*S
    if second:return out+tail,reserve,two
    return out+tail,reserve
