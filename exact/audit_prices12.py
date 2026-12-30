"""Independent price calculation for the nine-prime case.

Place this file next to rigor.py and its compiled C++ libraries. Only
fractions and integer array comparisons are used. The comparison is on all
function values at loads 0..199, not just their total or a few examples.
This script checks table construction, not validity of the underlying
distortion estimates or the geometry of a particular certificate.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
import numpy as np
import sys
import rigor

if not __debug__:
    raise RuntimeError("Assertions required")
S = 10**9

def independent(q,k7):
    P = [7,11,13,17,19,23,q]
    K = [k7,4,4,6,8,12,16 if q<37 else 20]
    C = [F(p-1,p-1-k) for p,k in zip(P,K)]
    D = F(0)
    # Price polynomial = sum_{s,j} h[s,j] (z-j)_+.
    all_rows = []
    tail = defaultdict(F)
    for i,(p,k) in enumerate(zip(P,K)):
        # Keys are the capped product min(k,m) and mask of previous primes
        # for which at least the first power survives. Store the probability
        # and unnormalized first moment of the *uncapped* product.
        dp = {(1,0):(F(1), F(1))}
        for l in range(i):
            a, c = P[l], C[l]
            assert k>=2
            # Each triple is x = 1+T_a (or >= k), P, E[x*1_bin].
            atoms = [(1,1-c/a,1-c/a)]
            for t in range(2,k):
                f = c*(a-1)/a**t
                atoms.append((t,f,t*f))
            f = c/a**(k-1)
            atoms.append((k,f,f*(k+F(1,a-1))))
            assert sum(t[1] for t in atoms)==1
            assert sum(t[2] for t in atoms)==1+c/(a-1)
            out = defaultdict(lambda:(F(0),F(0)))
            for (v,mask),(r,M) in dp.items():
                for t,f,H in atoms:
                    key = (min(k,v*t), mask | ((1<<l) if t>1 else 0))
                    a0,b0=out[key]
                    out[key]=(a0+r*f,b0+M*H)
            dp = out
        assert sum(prob for prob,_ in dp.values())==1
        rows=[defaultdict(F) for _ in range(i+1)]
        for (v,mask),(prob,mean) in dp.items():
            assert (v==k and mean >= k*prob) or (v<k and mean==v*prob)
            t = mask&1
            slots = [j+1 for j in range(i) if (mask>>j)&1]
            den=p-1-k
            if v==k:
                D += (mean-k*prob)/den
                for j in [0]+slots: rows[j][t,1]+=prob/den
                tail[t,1]+=(mean-(1+len(slots))*prob)/den
            else:
                h,b=divmod(k,v)
                rows[0][t,h]+=prob/den
                if v==1: continue
                assert 1+len(slots)<=v
                for j,u in [(h,v-1-b),(h+1,b)]:
                    if not u: continue
                    piece=prob*u/(v-1)/den
                    for z in slots: rows[z][t,j]+=piece
                    tail[t,j]+=piece*(v-1-len(slots))
        if i:
            all_rows+=rows
        else:
            # 7 is charged before the spatial correction.
            assert rows==[{(0,k7):F(1,6-k7)}]
            all_rows.extend([{(1,k7):z/(6-k7)} for z in (F(6,7),F(1,7))])
    assert 0<=D<1 and len(all_rows)==29
    norm_tail={}
    for (s,j),r in sorted(tail.items()):
        assert r>=0
        if r:
            all_rows.append({(s,j):r})
            norm_tail[s,j]=r/(C[0]/7 if s else 1-C[0]/7)
    vals=np.zeros((len(all_rows),2,200),dtype=np.int64)
    slope=0
    for i,row in enumerate(all_rows):
        for (s,j),r in row.items():
            u=ceil(S*r/(1-D))
            assert 0<=u<2*S
            slope+=u
            for z in range(j+1,200):
                vals[i,s,z]+=u*(z-j)
    assert 0<slope<2*S
    return vals,slope,norm_tail,D

def check_gamma(k):
    c=F(6,6-k)
    n=0
    for h in range(5):
        for g in range(5):
            alpha=F(1,6)+F(h,7)+F(g,49)
            gamma=(min(1,c*(1-alpha))-c/7)/(1-c/7)
            assert F(0)<=gamma<=F(1)
            assert gamma == 1-max(F(0),F(42*h+6*g+49*(1-k),49*(6-k)-42))
            n+=1
    return n

def run(q=29):
    prev=None
    for k in (1,2,3):
        x,slope,tail,D=independent(q,k)
        y,t=rigor.tabla(q,k)
        assert slope==t and np.array_equal(x,y)
        if prev is not None: assert prev==tail
        prev=tail
        print(f"PASS q={q} k7={k} prices={x.size} slope={slope} D={D} gamma={check_gamma(k)}")
    print("PASS residual scaling over both 7-strata across all three cap choices")
if __name__=='__main__':
    for q in (map(int,sys.argv[1:]) if sys.argv[1:] else (29,)): run(q)
