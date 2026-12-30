"""Single-vertex feasibility test for mixed order fees on grouped prices.

Run after compiling the exact directory of the Erdos7 repository. Supply that
directory as argv[1]. A floating LP proposes mixtures. Every upper bound printed
is recomputed with integers, including normalization, active layers, fees,
maximization over a label's low residue, and a Lipschitz tail.
This tests ONE geometry and the external price table, not the universal Lean goal.
"""
import os, sys
if not __debug__:
    raise RuntimeError("Assertions required")
os.environ['OPENBLAS_NUM_THREADS'] = '1'
sys.path.insert(0, sys.argv[1])
from verified_prices import grouped, Grid, S
import json, warnings, math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from fractions import Fraction
from pathlib import Path
warnings.filterwarnings("ignore", message="Unrecognized options detected")
U, V, Q = 4, 3, 1000000
g = Grid(2)
n = g.n
assert n == 16
v0, v1, h, l, A, E = 47, 15, 3, 11, 207, 263
X = (2*g.x[v0//28] + g.x[v1//28]) // 3
Y = (4*g.y[v0%28] + g.y[v1%28]) // 5
X[h] += 2
Y[l] += 4
base = json.loads((Path(sys.argv[1])/'finish.json').read_text())
W = np.array(next((w for ll,e,w in base['special'] if (ll,e) == (l,E)),base['second'][l]))
assert W.min() >= 0 and max(W.sum(0)) <= 1000
reserve = Fraction(int(((6-X)*(20-Y)) @ W.sum(0)) - 41000, 120000)
assert reserve == Fraction(1244194,120000)
def law(x, den, b, m):
    D = den * b**(m-1)
    cap = np.minimum((den-x)[None,:]*(D//den), D//b**np.arange(m)[:,None])
    assert cap.min() >= 0
    w = cap - np.r_[cap[1:], np.zeros((1,n), np.int64)]
    assert w.min() >= 0
    return D,w
dx,wx = law(X,6,3,U)
dy,wy = law(Y,20,5,V)
dw = dx*dy
layer = (wx[:,None,:]*wy[None,:,:]).reshape(U*V,n).T.copy()
def prices():
    # The three normalized tables and the exact discount factors.
    den = [49*(6-k)-42 for k in (1,2,3)]
    lcm = math.lcm(*den)
    slopes = []
    for k,d in enumerate(den,1):
        p,_ = grouped((23,29,12,16,6),6,1,knew=(k,4,4,6,8,12,16))
        m = d-np.maximum(0,42*g.h[A]+6*g.h[E]+49*(1-k))
        assert m.min() >= 0 and m.max() <= d
        # Every grouped entry is a sum of hinges of threshold at most 16.
        dp = np.diff(p,axis=2)
        assert p[:,:,:2].max()==0 and np.all(np.diff(dp,axis=2)>=0)
        assert np.all(dp[:,:,16:] == dp[:,:,16:17])
        assert int(dp.max())*2*lcm*1000*7*3 < 2**63
        slopes.append((dp[:,0,None,:]*m[None,:,None]+dp[:,1,None,:]*d)
            * W[k-1][None,:,None]*(lcm//d))
    t = sum(slopes)
    assert np.all(t>=0)
    # First exponent is fixed, first higher exponent fixed with weight 6/7.
    return 7*S*1000*lcm, np.concatenate([t[:1]*7,t[1:2]*6,t[1:2],t[2:]*7])
dprice, dp = prices()
B,R,C,T = [np.unique(m,axis=0) for m in g.mark]
assert list(map(len,(B,R,C,T))) == [2,5,4,7]
opts = [B] + [R]*U + [C]*V + [T]*V + [np.eye(n,dtype=np.int64)]*(U*V)
D = len(opts)
assert all(np.all(m.sum(0)==1) for m in opts)
off = np.cumsum([0]+[len(m) for m in opts])
ids = np.stack([m.argmax(0)+off[i] for i,m in enumerate(opts)],axis=1)
def active(i,j):
    return ([0]+list(range(1,i+2))+[U+1+t for t in range(j+1)]+
      [U+V+1+t for t in range(j+1)]+[U+V*2+1+x*V+y for x in range(i+1)for y in range(j+1)])
live = np.zeros((U*V,D),np.int32)
for i in range(U):
    for j in range(V):
        live[i*V+j,active(i,j)] = 1
def fix7(mark):
    # Row order in opts need not match the original numbering.
    return [(i,int(np.flatnonzero(np.all(opts[i]==m,axis=1))[0]))
            for i,m in zip([0,1,U+1,U+V+1],g.mark[:,mark])]
def generate(sl, fix):
    # Cutting planes for the LP. No optimum or feasibility statement is trusted.
    w = layer/dw
    pr = sl/dprice
    bounds = [(0.,1.)]*off[-1]+[(None,None)]*n
    for i,j in fix:
        bounds[off[i]+j]=(1.,1.)
    M=np.zeros((D,off[-1]+n))
    for l in range(D):
        M[l,off[l]:off[l+1]]=1.
    rhs=np.ones(D)
    goal=np.r_[np.zeros(off[-1]),-np.ones(n)]
    orders=[]
    x=np.random.default_rng(991).uniform(size=off[-1]+n)
    for t in range(80):
        perm=x[ids].argsort(axis=-1)[:,::-1]
        hits=live[:,perm].transpose(1,0,2)
        pos=hits.cumsum(2)
        inc=pr[np.arange(n)[:,None,None],pos]
        marg=(w[:,:,None]*inc*hits).sum(1)
        row=np.zeros((n,off[-1]+n))
        row[np.arange(n)[:,None],np.take_along_axis(ids,perm,axis=1)]=-marg
        row[:,off[-1]:]=np.eye(n)
        bad=(row@x)>1e-8 if t else np.ones(n,bool)
        if not bad.any():break
        orders.extend((z,perm[z].copy())for z in np.flatnonzero(bad))
        M=np.vstack((M,row[bad]));rhs=np.r_[rhs,np.zeros(bad.sum())]
        res=linprog(goal,A_ub=csr_matrix(M),b_ub=rhs,bounds=bounds,method='highs',
          options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not res.success:raise ValueError(res.message)
        x=res.x
    out=[[]for _ in range(n)]
    for (z,r),weight in zip(orders,-res.ineqlin.marginals[D:]):
        if weight>0:out[z].append((list(map(int,r)),float(weight)))
    for z in range(n):
        total=sum(r[1]for r in out[z])
        assert total>0
        mix=[(r,int(Q*q/total))for r,q in out[z]]
        mix[0]=(mix[0][0],mix[0][1]+Q-sum(w for _,w in mix))
        out[z]=mix
    return out
def verify(sl, fix, cert):
    # Exact, direct implementation of the order inequality. Inactive labels
    # contribute zero. Each fee uses the increments after the constant load 1.
    fees=[[0]*D for _ in range(n)]
    assert len(cert)==n
    for z,mixture in enumerate(cert):
        assert sum(q for _,q in mixture)==Q
        for order,q in mixture:
            assert type(q)is int and q>=0 and sorted(order)==list(range(D))
            for uv in range(U*V):
                coeff=int(layer[z,uv])*q
                if not coeff:continue
                total=1
                for i in order:
                    if live[uv,i]:
                        fees[z][i]+=coeff*int(sl[z,total])
                        total+=1
    assigned=dict(fix)
    bound=0
    for i,m in enumerate(opts):
        choices=[assigned[i]]if i in assigned else range(len(m))
        bound+=max(sum(fees[z][i]for z in range(n)if m[c,z])for c in choices)
    return Fraction(bound, dw*dprice*Q)
def tail(sl):
    # Lipschitz cost of the omitted labels in the infinite clipped law.
    a,b = Fraction(1,2*3**(U-1)),Fraction(1,4*5**(V-1))
    mx = [Fraction(int(s[-1]),dprice)for s in sl]
    h3 = [Fraction(6-int(x),6)for x in X]
    h5 = [Fraction(20-int(y),20)for y in Y]
    def peak(m,s):
        return max(sum(mx[z]*s[z]for z in range(n)if row[z])for row in m)
    return (a*peak(R,h5)+b*(peak(C,h3)+peak(T,h3))
            +max(mx)*(a*Fraction(5,4)+b*Fraction(3,2)-a*b))
def run():

    total=Fraction(0)
    for k,sl in enumerate(dp):
        cases=([fix7((A,E)[k])] if k<2 else
          [[(0,b),(U+1,c)]for b in range(2)for c in range(4)])
        upper=max(verify(sl,fix,generate(sl,fix))for fix in cases)
        extra=tail(sl)
        total+=upper+extra
        print(k,float(upper),float(extra),float(total),flush=True)
    print('integer-verified price bound',total)
    print('funds',reserve,'slack',float(reserve-total))
    assert total*50000000<reserve*49999999
if __name__=='__main__':
    run()
