"""Compare the 41 exact profiles from the three-state recursion to the
integer tariffs used in the spatial search. Requires compile.sh for the
original module import. No spatial maximum or placement is checked here.
"""
from fractions import Fraction as F
from functools import lru_cache
from verified_prices import grouped, S

if not __debug__:
    raise RuntimeError('Assertions required')

P = (7, 11, 13, 17, 19, 23, 29)
K = (0, 4, 4, 6, 8, 12, 16)
C = (F(7),) + tuple(F(p-1, p-1-k) for p, k in zip(P[1:], K[1:]))


def density(p, c, j):
    return c*(p-1)/p**(j+1) if j else 1-c/p


def collapse(i, e, m, g):
    p, c = P[i], C[i]
    b = 15//m
    a = max(e, b)
    survival = c/p**a if a else F(1)
    return sum(density(p, c, j)*g(m*(j+1)) for j in range(e, b)) + survival*g(16)


def whole(i, m, g, positive=False):
    p, c = P[i], C[i]
    y = collapse(i, int(positive), m, lambda a: g(0, a))
    y += collapse(i, 1, m, lambda a: g(1, a))
    mass = c/(p-1)-c/p
    for j in range(2, 15//m):
        w = (j-1)*density(p, c, j)
        y += w*g(2, m*(j+1))
        mass -= w
    assert mass >= 0
    return y + mass*g(2, 16)


def blend(k, m, s, j):
    if k <= m:
        return F(j == 1)
    a, b = divmod(k, m)
    x = F(b, m-1) if s and m != 1 else F(0)
    return (1-x)*(j == a)+x*(j == a+1)


@lru_cache(None)
def completed(i, m, s, j):
    assert 1 <= m <= 16 and 0 <= s <= 2
    if i == 7:
        return F(0)
    pay = blend(K[i], m, s, j)/(P[i]-1-K[i]) if s == 2 else F(0)
    return pay + whole(i, m, lambda e, a: completed(i+1, a, min(2, s+e), j))


def residual(b, j):
    if not b:
        return completed(1, 1, 0, j)
    return whole(0, 1, lambda e, a: completed(1, a, e, j), True)


def light(last, prev, b, j):
    # The final digit is normalized to one, then the geometric series
    # multiplies its coefficient by p/(p-1).
    @lru_cache(None)
    def cost(i, m):
        if i == last:
            return blend(K[i], m, prev >= 0, j)/(P[i]-1-K[i])
        return collapse(i, int(i == prev), m, lambda a: cost(i+1, a))
    if not b:
        return cost(1, 1) if prev != 0 else F(0)
    return collapse(0, 1, 1, lambda a: cost(1, a))


def offset(k):
    # Retain the distribution below 16 and its full first moment.
    probs, mean, out = {1: F(1)}, F(1), F(0)
    for p, t in zip(P, (k,)+K[1:]):
        c = F(p-1, p-1-t)
        out += (mean-t+sum((t-m)*w for m,w in probs.items() if m < t))/(p-1-t)
        mean *= 1+c/(p-1)
        nxt = {}
        for m,w in probs.items():
            for j in range(15//m):
                a = m*(j+1)
                nxt[a] = nxt.get(a,F(0))+w*density(p,c,j)
        probs = nxt
    assert 0 < out < 1
    return out


def compare():
    base = [[[light(i, u, a, j) for j in range(1,17)] for a in (0,1)]
            for i in range(1,7) for u in range(-1,i)]
    for a in (0,1):
        for j in range(1,7):
            w = residual(a, j)
            assert w > 0
            base.append([[w*int((a,j)==(b,h)) for h in range(1,17)] for b in (0,1)])
    assert len(base) == 39
    for k in (1,2,3):
        out = offset(k)
        pos = F(6,7*(6-k))
        rows = [[[F(0)]*16,[F(int(j==k),6-k)*w for j in range(1,17)]]
                for w in (F(6,7),F(1,7))]
        rows += [[[x*mult for x in z] for z,mult in zip(row,(1-pos,pos))] for row in base]
        actual, slope = grouped((23,29,12,16,6),6,1,knew=(k,)+K[1:])
        assert actual.shape == (41,2,200)
        mass = 0
        for i, row in enumerate(rows):
            for a, coefficients in enumerate(row):
                values = list(map(int, actual[i,a]))
                for j,x in enumerate(coefficients,1):
                    y = x*S/(1-out)
                    assert y >= 0
                    z = -(-y.numerator//y.denominator)
                    assert z == values[j+1]-2*values[j]+values[j-1], (k,i,a,j,z)
                    mass += z
                assert values[:2] == [0,0]
                assert all(values[j+1]+values[j-1] == 2*values[j] for j in range(17,199))
        assert slope == mass
        print('PASS knob', k, 'rows', len(rows), 'coefficients', 41*2*16, 'slope', mass)
    print('PASS 3936 rounded coefficients, 49200 hinge values and three slope sums')
    print('External arithmetic only. The spatial upper inequalities remain open in Lean.')


if __name__ == '__main__':
    compare()
