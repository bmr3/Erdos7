"""Check the selected ratios and recover the exact maximum without floats."""
from fractions import Fraction
from pathlib import Path
import later24 as data
import numpy as np
data.LEAN=Path(__file__).resolve().parents[1]/'Lean'
peak=Fraction(0)
checked=0
for name, key, rows in data.all_tasks():
    for row in rows:
        if name=='secondary' and row[2]>data.LIMIT[key[1]]:
            continue
        a,b=data.decode(row)
        assert b.min()>0 and np.all(a*120000<=999999980*b)
        checked+=len(a)
        for j in np.flatnonzero(a*120000>999999000*b):
            r=Fraction(120000*int(a[j]),10**9*int(b[j]))
            if r>peak:
                peak=r
                loc=(name,key[:3],int(j),int(a[j]),int(b[j]))
assert checked==495180
assert peak==Fraction(9120124813,9120125000) and peak>Fraction(434374942643,434375000000)
assert loc==('ordinary',(3,187,49),39,9120124813,1094415)
print('PASS',checked,'later comparisons before row symmetries. Maximum',peak,loc)
print('PASS exact gap from 1:',1-peak)
