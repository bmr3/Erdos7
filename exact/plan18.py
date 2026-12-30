"""Row maps proposed for Lean. Only the geometric test and the count are
certified here. The price inequalities for using the maps are separate."""
from pathlib import Path
from collections import defaultdict
import re
import sys
from discount18 import signature

def proposed(n):
    s, data = signature(n)
    b, r, c = ((0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1))[s]
    it = iter(data)
    a = [[0 if (int(i>=2),h)==(b,0) or (i,h)==(r,c) else 154-next(it)
          for h in range(4)] for i in range(5)]
    word = 0
    total = 0
    for x in range(5):
        def dominates(q,i):
            return (q != i and q != x and (q >= 2) == (i >= 2) and
                    all(y >= z for y,z in zip(a[q],a[i])) and
                    (i == x or q < i or a[q] != a[i]))
        kept = [i for i in range(5) if not any(dominates(q,i) for q in range(5))]
        total += len(kept)
        for i in range(5):
            q = i if i in kept else next(q for q in kept if dominates(q,i))
            word |= q << (3*(5*x+i))
    return word, total

def data(root):
    mask = int(re.search(r'def groupsMask .*? := (0x\w+)',
                         (root/'Classes17.lean').read_text()).group(1),16)
    reps = {}
    for n in range(3360):
        if (mask >> n) & 1:
            reps.setdefault(signature(n),n)
    maps = [(g,*proposed(g)) for g in sorted(reps.values(),reverse=True)]
    assert len(maps)==207 and sum(c for _,_,c in maps)==2408
    return '[ '+',\n    '.join(f'({g},{w:#x})' for g,w,_ in maps)+' ]'

if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1]/'Lean'
    d = data(root)
    if '--print' in sys.argv:
        print(d)
    else:
        if d not in (root/'Plan18.lean').read_text():
            raise ValueError('Row maps differ')
        print("PASS 207 row maps, 2408 retained options")
