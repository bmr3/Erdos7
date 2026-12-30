"""Evaluate the finite definition of universal from Base13.lean using fractions.
Compare to the three rational constants produced independently in audit_prices12.py.
Run with the path to the execution log tables.log.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")

def expect(p, c, f, m):
    def tail(j):
        return 0 if j > 16 else c/p**j if j else 1
    total = sum((tail(j)-tail(j+1))*f(m*(j+1)) for j in range(17))
    return total + c/(p**16*(p-1))*(f(m*18)-f(m*17))

axes = [(11,4), (13,4), (17,6), (19,8), (23,12), (29,16)]

@lru_cache(None)
def charges(i, m):
    if i == len(axes):
        return F(0)
    if m > 17:
        # Affine above 16 by stable_charges in Base13.lean.
        x, y = charges(i, 16), charges(i, 17)
        return x + (m-16)*(y-x)
    p, k = axes[i]
    return F(max(0,m-k),p-1-k) + expect(p,F(p-1,p-1-k),lambda j: charges(i+1,j),m)

def universal(k):
    return expect(7,F(6,6-k),lambda j: charges(0,j),1)

if __name__ == "__main__":
    log = Path(sys.argv[1]).read_text()
    matches = re.findall(r"PASS q=29 k7=([123]) .*? D=(\d+/\d+)",log)
    assert len(matches) == 3
    expected = {int(k): F(x) for k,x in matches}
    for k in [1,2,3]:
        got = universal(k)
        assert 0 <= got == expected[k] < 1
        print("PASS q=29 k7=%d universal=%s"%(k,got))
