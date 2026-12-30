"""Independent rational arithmetic for the two boxes and the triple estimate.
This does not search placements or prove Goal13.
"""
from fractions import Fraction as Q
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")
P = [3, 5, 7, 11, 13, 17, 19, 23, 29]
C = [1, 1, 2, Q(5,3), Q(3,2), Q(8,5), Q(9,5), Q(11,5), Q(7,3)]
K = [None, None, None, 4, 4, 6, 8, 12, 16]
short = [6, 4, 3, 2, 2, 2, 2, 2, 2]
fine = [29, 20, 16, 13, 12, 11, 11, 10, 10]

def triple():
    # Compute the expectation of each stage directly, in forward order.
    mean, atom, total = Q(1), Q(1), Q(0)
    for p,c,k in list(zip(P,C,K))[2:]:
        if k is not None:
            t = min(k, 6)
            total += (3*mean - t + (t-3)*atom) / (p-1-k)
        mean *= 1 + Q(c,p-1)
        atom *= 1 - Q(c,p)
    return total

def discarded(H):
    T = [Q(c,p-1) for c,p in zip(C,P)]
    return sum(t / p**h * prod(1+w for j,w in enumerate(T) if j != i)
               for i,(p,h,t) in enumerate(zip(P,H,T)))

def main():
    price = triple()
    assert price == Q(12974942609,15519504000)
    delta = 1 - price
    print('PASS triple', price, 'cutoff', delta)
    for H,bound in [(short,Q(19749,10**6)),(fine,Q(1,5*10**12))]:
        t = discarded(H)
        assert t < bound
        print('PASS',H,'nonzero vectors',prod(e+1 for e in H)-1,
              'area',3**H[0]*5**H[1], 'tail', t, '<', bound)
    x, y = 3**short[0], 5**short[1]
    low = ((x+1)//2)*((3*y+1)//4) - ((x-1)//2)*((y-1)//4)
    assert low == (x*y+x+2*y)//4 == 114401
    high = (x*y*Q(19749,10**6))//delta
    assert high == 54880 and low-high == 59521
    print('PASS free >=',low,'sparse <=',high,'crowded >=',low-high)
    exact_high = (x*y*discarded(short))//delta
    print('Additional rational check with unrounded tail. Crowded >=',low-exact_high)
    print('The published Lean theorem uses 59521. No placement was tested here.')

if __name__ == '__main__':
    main()
