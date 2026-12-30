"""Exact independent checks of the truncation, scales and stored gap.
No spatial assignments are enumerated here."""
from verify_margin import discarded
from math import prod
from fractions import Fraction as Q
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError('Assertions required')
H = [21,14,12,9,9,8,7,7,7]
T = discarded(H)
cap = Q(49999999,50000000)
loss = Q(25,12)
delta = (1-cap)*100/675/loss
assert delta == Q(1,703125000)
assert T + Q(1,5*10**12) < delta
print('PASS compact', H, 'vectors',prod(i+1 for i in H)-1,'area',3**H[0]*5**H[1])
print('PASS tail', T, 'margin',delta,'tail + epsilon < margin')
costs = []
for src in ['early','ordinary','terminal','projection']:
    for line in (Path(__file__).resolve().parents[1]/'exact'/(src+'.jsonl')).read_text().splitlines():
        key, bill, funds = json.loads(line)
        assert len(bill)==len(funds)==140
        for i,(x,y) in enumerate(zip(bill,funds)):
            assert 1000000 <= y <= 125000000 and x>=0
            assert 50000000*3*x <= 49999999*25000*y
            costs.append((25000*y-3*x,src,key,i))
assert len(costs)==282660
gap,src,key,i = min(costs)
assert gap == 3*187
print('PASS',len(costs),'slots, minimum additive gap',Q(gap,3*10**9),src,key,i)
