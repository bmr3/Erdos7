"""Finite arithmetic for three simultaneous fourfold cofactor collisions.

Pure Python 3.10+, exact fractions only. The proof linking these comparisons
to the events in a covering is in Triple23.md.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import prod

P = (7, 11, 13, 17, 19, 23, 29)
SUP = {prod(t): t for j in range(1, 8) for t in combinations(P, j)}
SUP[49] = (7,)
K = [(1, 1) + t for t in [
    (2, 2, 3, 4, 6), (1, 2, 3, 4, 6), (1, 1, 2, 2, 3),
    (2, 1, 2, 2, 3), (1, 1, 1, 4, 6), (1, 2, 2, 2, 4),
    (2, 2, 2, 2, 4), (1, 1, 1, 1, 1)]]
# Each triple (a,n,b) denotes the summand n/b * (e-a)_+.
# 0 denotes a tail item, not a cofactor.
PRICE = {
   11: [(1,1,4)], 13: [(3,1,3)], 17: [(3,1,5)],
   19: [(4,1,9),(5,1,9)], 23: [(6,1,6)], 29: [(7,1,7)], 49: [(3,1,9)],
   77: [(3,1,8)], 91: [(3,1,6)], 119: [(4,1,15),(5,1,30)],
   133: [(5,1,9)], 143: [(6,1,12)], 161: [(7,1,9)], 187: [(9,1,12)],
   203: [(7,2,21)], 209: [(9,1,8)], 221: [(11,1,15),(12,1,45)],
   247: [(11,1,9)], 253: [(12,1,12)], 299: [(13,1,378),(14,4,63)],
   319: [(12,1,12)], 323: [(14,1,27)], 377: [(14,13,189),(15,11,567)],
   391: [(18,1,24)], 437: [(21,1,18)], 493: [(22,4,105)], 551: [(21,1,18)],
   0: [(9,1,8)],
}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


@cache
def fee(d, e):
    return sum(F(n,b)*max(0,e-a) for a,n,b in PRICE[d])


@cache
def profile(i, pure, k):
    """Return distortion factors and exact sum of seven endpoint costs."""
    shifts = {p:F(0) for p in P}
    shifts[7] = F(i-3, 7)
    for r,e in pure:
        shifts[SUP[r][0]] += F(e, r)
    mu = F(1)
    mass = [F(1)]+[F(0)]*5
    cost = F(0)
    factors = {}
    for p,t in zip(P,k):
        x = shifts[p]
        c = 1 / max(F(1,5), 1-x-F(3*t,p-1))
        check(1 <= c <= 5, (p,c))
        factors[p] = c
        cost += 1+c*(3*mu/(p-1)+x-1)
        cost += sum(h*max(0, c*(1-x-F(3*j,p-1))-1)
                    for j,h in enumerate(mass,1))
        mu *= 1+c/(p-1)
        mass = [sum(mass[j-1] * (1-c/p if j == n else c*(p-1)/p**(n//j))
                    for j in range(1,n+1) if n%j==0) for n in range(1,7)]
    return factors,cost


@cache
def one_fee(d, j, pure, k):
    c,_ = profile(j,pure,k)
    if d == 0:
        return F(1,50)
    if len(SUP[d]) == 1:
        return F(0)
    return prod(c[p] for p in SUP[d])/d


def exclude(i, entries):
    pure = tuple((d,e) for d,e in entries if d and len(SUP[d])==1)
    for k in K:
        _,u=profile(i,pure,k)
        val=u+sum(one_fee(d,i,pure,k)*e for d,e in entries)
        if val < F(1249,1250):
            return val
    raise ValueError(("unresolved",i,entries,val))


def local():
    # A profile chosen at an upper endpoint also bounds all smaller
    # overages, using its fixed distortions throughout that rectangle.
    peak=F(0)
    count=0
    for i in (2,3,4):
        target=F(5-i,3)
        for d in PRICE:
            check(fee(d,100)>=target,("cutoff",d))
            e=max(a for a in range(100) if fee(d,a)<target)
            peak=max(peak,exclude(i,((d,e),)))
            count+=1
        if i==4:
            continue
        for d,f in list(combinations(PRICE,2))+[(0,0)]:
            # Strictly sub-threshold maximal lattice points.
            t=100
            for e in range(1,100):
                while t and fee(d,e)+fee(f,t)>=target:
                    t-=1
                if not t:
                    break
                if fee(d,e+1)+fee(f,t)<target:
                    continue
                peak=max(peak,exclude(i,((d,e),(f,t))))
                count+=1
    print("local corners",count,"maximum",peak)
    check(count == 5190 and peak<F(1249,1250),"local")


@cache
def H(h):
    return F(15,8)-h+sum((h-a*b)*F(8,3**a*5**b)
                          for a in range(1,h+1) for b in range(1,h//a+1))


def generic_cap(S):
    # At most one other item can increase the basic factors.
    b={p:max(F(p-1,p-1-3*k[j]) for k in K) for j,p in enumerate(P)}
    return prod(b[p] for p in S)*max(5/b[p] for p in S)


def global_bound():
    # Accumulate C(X,Y) = C0 + A*(X-1/2) + B*(Y-3/4).
    C0=A=B=F(0)

    def add(h,t):
        nonlocal C0,A,B
        check(t>=0 and h>=2,(t,h))
        a,b=F(1,4*5**(h-1)),F(1,2*3**(h-1))
        C0 += t*(H(h)-a/2-b/4)
        A += t*a
        B += t*b

    add(2,F(1,3))
    for d in PRICE:
        if d:
            for a,n,b in PRICE[d]:
                add(3+a,F(n,b))
    # Each support S has cofactor family r*g, with g supported on S.
    # For S={7}, start at r=49 and omit 7 itself, already charged.
    for r,S in SUP.items():
        if r==7:
            continue
        t=50*generic_cap(S)/r
        if r not in PRICE:
            add(3+min(60,8//t),t/8)
        # All g>1 are at least min(S).
        gmass=prod(F(p,p-1) for p in S)-1
        add(3+min(60,(8*min(S))//t),t*gmass/8)
    for label,q in [('C0',C0),('A',A),('B',B)]:
        print(label,'ceil at 10^(-9)',-(-q*10**9//1))
    check(C0<F(234938,10**6) and A<F(3,4) and B<F(1,2),'area')


def heights():
    D = prod(1+F(5,p-1) for p in P)
    check(D == F(38709,4096) and H(3) == F(407,1800), "tail constants")
    for hs, target in [
            ((20,13,10,8,7,7,6,6,6), F(3,200)),
            ((16,11,8,6,6,5,5,4,4), F(1,100)),
            ((16,10,7,6,5,5,4,4,4), F(1,1000))]:
        r = F(15,8)*(D-1)*(F(1,3**hs[0])+F(1,5**hs[1]))
        r += H(3)*D*sum(F(5,(p+4)*p**h) for p,h in zip(P,hs[2:]))
        margin = F(15062,10**6)-1250*r
        check(margin > target, (hs, margin))
        print("PASS heights", hs, "lower bound in billionths", int(10**9*margin))


if __name__=='__main__':
    global_bound()
    local()
    heights()
    print("PASS: more than 3/200 of the whole plane has three simultaneous quadruples.")
