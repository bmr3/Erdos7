from soporte import *
from verified_prices import grouped

def condition(g,v):
    g.x=(g.x+2*g.x[v//28])//3
    g.y=(g.y+4*g.y[v%28])//5
    g.mass=((6-g.x[:,None,:])*(20-g.y)).reshape(140,g.n)
def blending():
    Z=np.arange(140)
    X,Y,T=Z//28,Z//7%4,Z%7
    I=np.array([((i==X[:,None])*2+(i==X))*((j==Y[:,None])*4+(j==Y))*((k==T[:,None])*4+(k==T))
                for i,j,k in product(range(5),range(4),range(7))],dtype=np.int64)
    assert I.min()>=0 and (I.sum(0)==75).all()
    return I.reshape(140,-1)
def ratio(z,r):
    assert 0<=z.min() and z.max()<=7500*S and 0<r.min() and r.max()<=75*20*120*W
    return ceildiv(z*(120*W),r)

from multiprocessing import Pool
from time import time
ff=ct.CDLL(str(Path(__file__).resolve().with_name('libclipped.so')))
ff.prior.argtypes=lib.argtypes
ff.prior.restype=None
ff.improve.argtypes=lib.argtypes+[ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p]
ff.improve.restype=None
@lru_cache(None)
def tabla(q,k=2):
    m=16 if q<37 else 20
    assert q in (29,31,37) and k in (1,2,3)
    keys=[]
    data=[grouped((23,q,12,m,6),6,1,knew=(t,4,4,6,8,12,m),checkrows=keys)for t in (1,2,3)]
    assert keys[0]==keys[1]==keys[2]
    return data[k-1]
def tight(g,q,j,w=None,klist=(2,),goal=S,special=0,extra=None,full=False):
    assert special in (0,2,6,20,22,150,128) and 0<=j<280
    n=g.n
    if w is None:w=[[W]*n]
    w=np.array(w,dtype=np.int64).reshape(len(klist),n)
    assert (w>=0).all() and (w.sum(0)<=W).all()
    reserve=g.mass@w.sum(0)-getattr(g,"mixed",105)*W
    assert reserve.min()>0
    a=0;slope=0
    for m,k in enumerate(klist):
        pr,sl=tabla(q,k)
        slope+=sl
        # ratio min(1,c(1-alpha)) - c/7 divided by 1-c/7
        d=49*(6-k)-42
        mult=d-np.maximum(0,42*g.h[j]+(0 if extra is None else 6*g.h[extra])+49*(1-k))
        assert mult.min()>=0 and mult.max()<=d
        a=a+ceildiv((pr[:,0,:,None]*mult+pr[:,1,:,None]*d)*w[m],d*W)
    assert a.min()>=0 and a.max()<=400*S
    assert 20*64*400*S*U*V**2+3**U*5**V*U*V**2<2**63
    assert (U+2)*(V+1)<200 and 0<n<=20
    out=np.empty((140,280),dtype=np.int64)
    two=np.empty((len(pr),140,280),dtype=np.int64)
    inp=[g.mark,g.x,g.y,a,out,two]
    assert all(x.dtype==np.int64 and x.flags.c_contiguous for x in inp)
    ff.prior(n,U,V,len(pr),*(x.ctypes.data for x in inp))
    def lin(t,r):return n+12+4*(1+t)+8*(1+r)+(1+t)*(1+r)
    tail=up(slope*(lin(U+F(1,2),F(1,4))/3**U+lin(F(1,2),V+F(1,4))/5**V))
    assert out.min()>=0 and out.max()<100*S
    result=(out[:,j]+tail).copy()
    cut=(reserve*(goal-1))//(120*W)
    if full:cut*=0
    sec=np.zeros((8,140,280),dtype=np.int64)
    inp[4]=result
    ff.improve(n,U,V,len(pr),*(x.ctypes.data for x in inp),int(j),cut.ctypes.data,special,sec.ctypes.data)
    assert result.min()>0 and (result<=out[:,j]+tail).all()
    if special:
        credits={}
        for k,p in [(1,7),(2,11),(4,13),(7,17)]:
            if special&(1<<k):
                credits[p]=((p-1)*(sec[k].max(1,keepdims=True)-sec[k]))//p
        return result,reserve,credits
    return result,reserve
