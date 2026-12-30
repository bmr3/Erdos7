"""Control geométrico adicional para las celdas 135 y 225.
Se calcula cada capa como diferencia de medidas de dos colas truncadas.
Se comparten las tablas de precios y la lista de celdas, no el cálculo de las capas.
Las dos pruebas son controles de concordancia independientes de los certificados.
La primera compara los 280 créditos en cada una de cuatro proyecciones.
"""
import os, sys
from pathlib import Path
for env in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[env]='1'
sys.path.insert(0,str(Path.cwd()))
from fractions import Fraction as F
from itertools import product
from math import prod,ceil
import numpy as np
import clipped as J
if not __debug__: raise RuntimeError("No usar -O")
assert (J.S,J.W,J.U,J.V)==(10**9,1000,12,9)
U,V=J.U,J.V
TESTS=[
(29,2,207,47,47,None,(1,2,4,7),3,11,[
 [858,411,813,142,474,322,732,748,322,979,985,0,0,909,0,0],
 [101,589,0,791,526,678,202,0,678,0,0,935,675,0,935,653],
 [0]*16]),
(29,2,207,47,55,None,(2,4),4,None,[
 [560,257,796,507,866,1,530,652,1,598,931,1,0,931,1,0],
 [365,743,0,493,0,999,469,0,999,0,69,999,657,69,999,657],
 [75,0,0,0,0,0,0,0,0,265,0,0,0,0,0,0]]),
]
sizes=(2,5,4,7)
def geometry(g):
    b,i,j=np.array(g.g).T
    blocks=sorted(set(zip(b,j)))
    t=np.array([blocks.index((a,c)) for a,c in zip(b,j)])
    axes=np.array(list(product(*(range(n)for n in sizes)))).T
    return [(r[None,:]==z[:,None]).astype(np.int64) for r,z in zip((b,i,j,t),axes)]
def prices(q,ks,w,h,j,extra):
    Q=0; slope=0
    for k,weight in zip(ks,w):
        P,sl=J.tabla(q,k)
        slope+=sl
        c=F(6,6-k)
        A=np.empty((*P[:,0].shape,len(weight)),np.int64)
        for s,ws in enumerate(weight):
            alpha=F(1,6)+F(int(h[j,s]),7)
            if extra is not None:alpha+=F(int(h[extra,s]),49)
            disc=(min(1,c*(1-alpha))-c/7)/(1-c/7)
            assert 0<=disc<=1
            a,b=disc.numerator,disc.denominator
            A[:,:,s]=-((-(a*P[:,0]+b*P[:,1])*ws)//(1000*b))
        Q+=A
    return Q,slope
def tail(n,slope):
    # Momentos geométricos truncados, por separado en los dos ejes.
    def remainder(p,r):
        m=F(1,p**r)
        return m,m*(1+r+F(1,p-1))
    def area(a,b):
        return (n+12)*a[0]*b[0]+4*a[1]*b[0]+8*a[0]*b[1]+a[1]*b[1]
    return ceil(slope*(area(remainder(3,U),remainder(5,0))+area(remainder(3,0),remainder(5,V))))
def layer(u,v,x,y):
    # Intersección con las dos colas geométricas a niveles sucesivos.
    def measure(z,p,w,t):
        den = p**(t+1)*w
        size = (w-z)*(den//w)
        return np.minimum(size,den//p**t)-np.minimum(size,den//p**(t+1)), den
    a,m=measure(x,3,6,u)
    b,n=measure(y,5,20,v)
    # Dividir por los factores comunes antes de multiplicar los precios.
    from math import gcd
    g=gcd(m,*map(int,a));h=gcd(n,*map(int,b))
    return (a//g)*(b//h),(m//g)*(n//h)
def prior(Q,L,x,y):
    sites=np.arange(len(x))
    total=np.zeros((len(Q),280),np.int64)
    for u,v in product(range(U),range(V)):
        mass,den=layer(u,v,x,y)
        d=(u+1)*(v+1)
        z=1+L[0]+(1+u)*L[1]+(1+v)*(L[2]+L[3])
        old=Q[:,z,sites]*mass
        score=(old.sum(-1)+(Q[:,z+d,sites]*mass-old).max(-1)).reshape((-1,)+sizes)
        acc=np.zeros_like(score)
        for bits in product((False,True),repeat=3):
            mult=prod(t if b else 1 for b,t in zip(bits,(u,v,v)))
            if mult:
                axes=tuple(i+2 for i,b in enumerate(bits) if b)
                acc+=mult*score.max(axis=axes,keepdims=True)
        total-=(-acc.reshape(total.shape))//(den*d*(1+v))
    return total
def five(Q,L,x,y,kk,bb):
    # Cada par (fila, marca) retiene la misma celda singleton en las 108 capas.
    # La diagonal usa D incidencias y las ubicaciones nuevas se eligen por capa.
    n=len(x)
    B=1+sum(L)[bb,None,:]
    total=np.zeros((len(bb),n),np.int64)
    sites=np.arange(n)
    tab=Q[kk]
    offset=np.arange(len(kk))[:,None,None]
    for u,v in product(range(U),range(V)):
        mass,den=layer(u,v,x,y)
        d=(u+1)*(v+1)
        extra=(u*L[1]+v*(L[2]+L[3]))[:140]
        if not (u and v):extra=extra[:28:1] if v else extra[::28] if u else extra[:1]
        z=B+extra[None,:,:]
        old=tab[offset,z,sites]*mass
        val=old.sum(-1,keepdims=True)
        alone=tab[offset,z+1,sites]*mass-old
        if d>1:
            other=tab[offset,z+d-1,sites]*mass-old
            together=tab[offset,z+d,sites]*mass-old
            alone=np.maximum(together,alone+other.max(-1,keepdims=True))
        total-=(-(val+alone).max(1))//den
    return total.max(-1)
def deep(Q,L,x,y,sc,j,special):
    # Toda marca cuyo coste previo supera al mejor límite disponible debe evaluarse.
    known=np.zeros_like(sc,dtype=bool)
    known[0]=True
    known[0,j]=False
    value=np.zeros_like(sc)
    rows=np.arange(1,len(Q))
    todo=[(0,j)]+[(k,int(sc[k].argmax()))for k in rows if k not in special]
    def evaluate(pairs):
        for start in range(0,len(pairs),96):
            kk,bb=np.array(pairs[start:start+96]).T
            value[kk,bb]=np.minimum(sc[kk,bb],five(Q,L,x,y,kk,bb))
            known[kk,bb]=True
    evaluate(todo)
    for k in special:
        known[k]=False
    sel=(~known)&(sc>value.max(1,keepdims=True))
    sel[list(special)]=True
    evaluate(np.argwhere(sel))
    assert np.all((sc[1:]<=value[1:].max(1,keepdims=True))|known[1:])
    return value
def check(q,c,j,v,r,extra,special,left,right,w):
    g=J.Grid(c);J.condition(g,v)
    L=geometry(g);h=sum(L)
    assert np.array_equal(g.h,h)
    x,y=g.x[r//28],g.y[r%28]
    assert np.array_equal(x,2*L[1][v]+L[1][r])
    assert np.array_equal(y,4*(L[2][v]+L[3][v])+L[2][r]+L[3][r])
    if left is not None:g.x[:,left]+=2
    if right is not None:g.y[:,right]+=4
    g.mass=((6-g.x[:,None,:])*(20-g.y)).reshape(140,g.n)
    assert (x<=5).all() and (y<=14).all()
    ks=(2,)if len(w)==1 else (1,2,3)
    w=np.asarray(w,dtype=np.int64)
    Q,sl=prices(q,ks,w,h,j,extra)
    reserve=int(((6-x)*(20-y))@w.sum(0))-105000
    T=tail(g.n,sl)
    sc=prior(Q,L,x,y)
    deepval=deep(Q,L,x,y,sc,j,special)
    chosen=sum(1<<k for k in special)
    # Un único vértice sin corte anticipado permite revisar incluso filas tardías.
    A=np.empty((140,280),np.int64)
    B=np.empty((len(Q),140,280),np.int64)
    args=[g.mark,g.x,g.y,np.ascontiguousarray(Q),A,B]
    assert all(t.flags.c_contiguous and t.dtype==np.int64 for t in args)
    J.ff.prior(g.n,U,V,len(Q),*(t.ctypes.data for t in args))
    assert np.array_equal(B[:,r],sc)
    assert A[r,j]==sc[0,j]+sc[1:].max(1).sum()
    result=(A[:,j]+T).copy()
    cut=result.copy();cut[r]=0
    out=np.zeros((8,140,280),np.int64)
    args[4]=result
    J.ff.improve(g.n,U,V,len(Q),*(t.ctypes.data for t in args),j,cut.ctypes.data,chosen,out.ctypes.data)
    total=int(deepval.max(1).sum())+T
    assert result[r]==total
    for k in special:assert np.array_equal(out[k,r],deepval[k])
    # La API ordinaria puede detener el refinamiento al bajar de 1.
    Y,R,cred=J.tight(g,q,j,w,ks,special=chosen,extra=extra)
    assert R[r]==reserve
    cost=int(A[r,j])+T
    for k,row in enumerate(deepval):
        active=cost*120000>(J.S-1)*reserve
        if active:cost+=int(row.max()-(sc[k].max()if k else sc[k,j]))
        if k in special:
            p={1:7,2:11,4:13,7:17}[k]
            diff=row.max()-row if active else np.zeros_like(row)
            expected=diff-((diff+p-1)//p)
            assert np.array_equal(cred[p][r],expected)
    assert Y[r]==cost
    assert np.array_equal(g.mass[r],(6-x)*(20-y))
    reserve+=40000*(left is not None)+24000*(right is not None)
    print('PASS',left,right,q,c,j,v,r,'filas',len(Q),'retenidas',special,'cola',T,
          'coste completo',total,'reserva',reserve,'coste con corte',cost,flush=True)
if __name__=='__main__':
    for t in TESTS:check(*t)
