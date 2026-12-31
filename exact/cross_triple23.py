"""Separate rational check of the arithmetic in note/Triple23.md.

Input: P, K and PRICE from triple23.py, placed in this same directory.
Compute H by conditioning, the seven loss terms by splitting the
distribution at 6, and maximal pairs in decreasing first-coordinate order.
No reliance on assertions, search output, or the main checker's functions.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import prod

from triple23 import K, P, PRICE


def check(condition, label):
    if not condition:
        raise ValueError(label)


def support(d):
    return tuple(p for p in P if d and d % p == 0)


def validate():
    check(P == (7, 11, 13, 17, 19, 23, 29), "prime list")
    check(len(K) == 8, "trial count")
    for k in K:
        check(len(k) == len(P) and
              all(1 <= t <= 6 and 3*t < p-1 for p, t in zip(P, k)), k)
    check(len(PRICE) == 28 and PRICE[0] == [(9, 1, 8)], "tariff")
    for d, entries in PRICE.items():
        check(d == 0 or d == 49 or (d > 1 and d != 7 and d == prod(support(d))), d)
        check(all(a >= 1 and n > 0 and b > 0 for a, n, b in entries), d)


@cache
def layer(h):
    # Given U+1=u, the first positive contribution has V=floor(h/u).
    # For u>h sum the entire linear tail in one term.
    H = sum(F(2, 3**u * 5**(h//u)) * (u*(h//u + F(5, 4)) - h)
            for u in range(1, h+1))
    H += F(1, 3**h) * (F(5, 4)*(h + F(3, 2)) - h)
    A, B = F(5, 4*5**h), F(3, 2*3**h)
    return H-A/2-B/4, A, B


def support_bound(S):
    # Enumerate all choices of trial and of the possible shifted prime.
    best = F(0)
    factors = {p: F(0) for p in S}
    for k in K:
        regular = {p: F(p-1, p-1-3*t) for p, t in zip(P, k)}
        for p in S:
            factors[p] = max(factors[p], regular[p])
        for shifted in S:
            top = prod(regular[q] if q != shifted else F(5) for q in S)
            best = max(best, top)
    # In this certificate, one trial simultaneously realizes the maxima.
    check(best == prod(factors.values()) * 5 / min(factors.values()), S)
    return best


def total_bound():
    total = [F(0)] * 3

    def add(h, c):
        check(c >= 0 and h >= 2, (h, c))
        for j in range(3):
            total[j] += layer(h)[j]*c

    add(2, F(1, 3))
    for d, fees in PRICE.items():
        if d:
            for a, n, b in fees:
                add(a+3, F(n, b))
    for j in range(1, 8):
        for S in combinations(P, j):
            r = prod(S) if S != (7,) else 49
            t = 50*support_bound(S)/r
            if r not in PRICE:
                add(3+min(60, int(8/t)), t/8)
            geom = prod(F(p, p-1) for p in S)-1
            add(3+min(60, int(8*min(S)/t)), t*geom/8)
    rounded = tuple(-(-x*10**9//1) for x in total)
    check(rounded == (234937538, 17268819, 62957658), rounded)
    check(all(x < y for x, y in zip(total, (F(47, 200), F(3, 4), F(1, 2)))), "area")
    print("PASS global", *rounded)


@cache
def trial(i, pures, k):
    shifts = {p: F(0) for p in P}
    shifts[7] = F(i-3, 7)
    for d, e in pures:
        shifts[support(d)[0]] += F(e, d)
    cs = {}
    low = {1: F(1)}
    mean, loss = F(1), F(0)
    for p, j in zip(P, k):
        x = shifts[p]
        c = cs[p] = F(p-1)/max(F(p-1, 5), (p-1)*(1-x)-3*j)
        check(1 <= c <= 5 and c <= p, (p, c))

        def price(m):
            return 1-c+c*(x+F(3*m, p-1))

        check(price(7) >= 0, "linearity in tail")
        loss += sum(v*max(0, price(m)) for m, v in low.items())
        rest = 1-sum(low.values())
        moment = mean-sum(m*v for m, v in low.items())
        check(rest >= 0 and moment >= 7*rest, "residual distribution")
        loss += rest*(1-c+c*x)+F(3, p-1)*c*moment
        mean *= 1+c/(p-1)
        new = {}
        for m, v in low.items():
            for ell in range(1, 6//m+1):
                y = 1-c/p if ell == 1 else c*(F(1, p**(ell-1))-F(1, p**ell))
                new[m*ell] = new.get(m*ell, F(0))+v*y
        low = new
    return loss, cs


@cache
def fee(d, e):
    return sum(F(n*max(0, e-a), b) for a, n, b in PRICE[d])


def cost(i, items):
    pure = tuple((d, e) for d, e in items if len(support(d)) == 1)
    for k in K:
        loss, c = trial(i, pure, k)
        for d, e in items:
            if d == 0:
                loss += F(e, 50)
            elif len(support(d)) >= 2:
                loss += F(e, d)*prod(c[p] for p in support(d))
        if loss < F(1249,1250):
            return loss
    raise ValueError((i, items))


def corners():
    for i in (2, 3, 4):
        threshold = F(5-i, 3)
        maxima = {d: max(j for j in range(1, 101) if fee(d, j) < threshold)
                  for d in PRICE}
        for d, m in maxima.items():
            check(fee(d, m+1) >= threshold and 1 <= m < 100, (i, d, m))
            yield cost(i, ((d, m),))
        if i == 4:
            continue
        for d, f in list(combinations(PRICE, 2))+[(0, 0)]:
            top = 0
            for e in reversed(range(1, maxima[d]+1)):
                j = max((j for j in range(1, maxima[f]+1)
                         if fee(d, e)+fee(f, j) < threshold), default=0)
                if j > top:
                    yield cost(i, ((d, e), (f, j)))
                top = j


def height_check():
    # Sum directly over supports and which prime exceeded its cutoff.
    h, a, b = layer(3)
    excess = h+a/2+b/4
    for hs,area in [((20,13,10,8,7,7,6,6,6),15000),
                    ((16,11,8,6,6,5,5,4,4),10000),
                    ((16,10,7,6,5,5,4,4,4),1000)]:
        total = F(0)
        for k in range(1,8):
            for s in combinations(P,k):
                w = prod(F(5,q-1) for q in s)
                total += w*sum(F(15,8*q**e) for q,e in zip((3,5),hs))
                total += w*excess*sum(F(1,q**hs[P.index(q)+2]) for q in s)
        check(1250*total < F(15062-area,10**6), hs)
    print("PASS height tails by support")


if __name__ == "__main__":
    validate()
    total_bound()
    height_check()
    values = list(corners())
    peak = max(values)
    check(len(values) == 5190 and peak < F(1249,1250), "local")
    check(peak == F(392083990858447218256789129463233922,
                    392402901585136580294420284940044125), "peak")
    print("PASS local", len(values), peak)
