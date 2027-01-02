"""Count the independent fibers externally. No proof relies on these numbers."""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'exact'))
from orbits25 import admissible
import numpy as np
def reps20(g):
    # Independent row and column actions used by the original normalizer.
    actions = [(r,c,b) for r,c,b,_ in admissible(g)
               if r == tuple(range(5)) or c == tuple(range(4))]
    return np.array([28*min(r[j//28] for r,c,b in actions) +
                     min(7*c[j//7%4]+b[j%7] for r,c,b in actions) for j in range(140)])

root = Path(__file__).resolve().parents[1]
with np.load(root/'certificates/columns.npz') as cert:
    groups = cert['keys'][:,0]
    flags = cert['flags']
assert len(groups) == 5661 and (flags != 0).sum() == 3999
reps = {g: reps20(int(g)) for g in set(groups)}
counts = Counter()
for g,mask in zip(groups, flags):
    if g == 0: continue
    p = reps[g][mask == 0]
    counts['positions'] += 2*len(p)
    counts['corners'] += 2*len(set(p))
    counts['column-block pairs'] += 2*len(set(p%28))
    counts['rows'] += 2*len(set(p//28))
print('groups remaining',len(reps)-1)
for key,n in counts.items(): print(key, n)
print('maxima with all layers', counts['corners']+11*counts['column-block pairs']+96*counts['rows'])
