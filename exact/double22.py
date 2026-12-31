"""Cross-check Double22 with exact fractions, no project data or dependencies.

Run with Python 3.10+ from the root. No geometric search is involved.
"""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb, prod
from functools import cache

P = (7, 11, 13, 17, 19, 23, 29)
SCALE = 10**9


def require(cond, message):
    if not cond:
        raise ValueError(message)


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def minus(a, b):
    return tuple(x for x in a if x not in b)


def bell(xs, copies):
    """Signed partition moments and elementary symmetric functions."""
    moments = [1]
    coefs = [F(1)]
    for n, x in enumerate(xs):
        moments.append(-copies * sum(comb(n, j)*c for j, c in enumerate(moments)))
        coefs = [a+x*b for a, b in zip(coefs+[0], [0]+coefs)]
    return sum(a*c for a, c in zip(coefs, moments))


@cache
def z(a):
    return bell([F(1, p-1) for p in a], 3)


@cache
def excess(h):
    # Condition on i. For fixed n=i+1, sum the tail over j>=floor(h/n).
    # Include all n>h at once using the geometric mean residual life.
    a = sum(F(2, 3**n) * F(1, 5**(h//n)) *
            (n*(h//n+F(5, 4))-h) for n in range(1, h+1))
    return a + F(1, 3**h) * ((h+F(3, 2))*F(5, 4)-h)


def support(d):
    return tuple(p for p in P if d % p == 0)


def smooth(d):
    for p in P:
        while d % p == 0:
            d //= p
    return d == 1


def main():
    ex = bell([F(31, 125), F(8, 49)]+[F(1, p) for p in P[1:]], 2)
    require(ex == F(-129847521, 26957055125), "two-copy obstruction")
    print("two-copy witness", ex)
    comparisons = packed = 0
    for a in subsets(P):
        require(0 < z(a) <= 1, ("positivity", a))
        for s in subsets(a):
            require(z(a)*z(minus(P, s)) >= z(P)*z(minus(a, s)), ("ratio", a, s))
            comparisons += 1
        b = z(a)*prod(p-1 for p in a)
        require(b.denominator == 1 and 0 < b < 2**32, ("integer", a))
        mask = sum(1 << P.index(p) for p in a)
        packed += int(b) << (32*mask)
    require(z(P) == F(1175579, 42577920) and comparisons == 2187, "base")
    print("Z", z(P), "ratios", comparisons)
    print("packed", packed)
    # Since z(P \\ s)<=1, every small d is below 40/z(P).
    total = count = 0
    print("d, required multiplicity, cut, rounded charge")
    for d in range(2, ceil(40/z(P))):
        if not smooth(d):
            continue
        r = d*z(P)/z(minus(P, support(d)))
        if r >= 40:
            continue
        k = 3+ceil(r)
        cost, h = min((excess(l)/(k-l), l) for l in range(k))
        fee = ceil(cost*SCALE)
        total += fee
        count += 1
        print(d, k, h, fee)
    g = sum(z(minus(P, s))/prod(p-1 for p in s) for s in subsets(P) if s)/z(P)
    other = ceil(SCALE*5*excess(35)*g)
    require((count, total, other) == (17, 216204462, 259357), "fees")
    require(60*(total+other) < 13*SCALE, "final bound")
    print("PASS", count, total, other, "lower bound", F(1, 4)-F(total+other, SCALE))


if __name__ == "__main__":
    main()
