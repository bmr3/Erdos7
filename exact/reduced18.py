"""External reconstruction of the grouped initial budgets.

The C evaluator treats the zeroth price as marked and every later price
as maximized. A zero dummy mark lets us evaluate the two blocks of
continuation prices separately without modifying the evaluator.
"""
from pathlib import Path
from collections import defaultdict
import re
import numpy as np

from blend17 import summaries, packed
from discount18 import signature
from soporte import Grid
from verified_prices import grouped

if not __debug__:
    raise RuntimeError("Enable assertions")

def check():
    lean = Path(__file__).resolve().parents[1] / "Lean"
    words = re.findall(r'0x[\da-f]+', (lean / "BaseData17.lean").read_text())
    keys = sorted({(s, j, b) for s, j, _, b, _ in summaries()})
    assert len(keys) == 504 and len(words) == 510
    expected = dict(zip(keys, map(lambda w: int(w,16), words[6:])))
    price, slope = grouped((23, 29, 12, 16, 6), 6, 1, knew=(2, 4, 4, 6, 8, 12, 16))
    fixed = [t for t in range(2, 41) if not price[t,0].any()]
    variable = [t for t in range(2, 41) if t not in fixed]
    assert len(fixed) == 12 and len(variable) == 27 and slope == 1377820778
    zero = np.zeros_like(price[0:1])
    count = 0
    for s in range(6):
        grid = Grid(s)
        low, funds = grid.run((price[:1],0))
        assert packed(list(map(int, funds))) == int(words[s],16)
        common, _, high = grid.run((np.concatenate((zero,price[[1]+fixed])),slope),second=True)
        assert (common == common[:,0:1]).all()
        text = (lean / f"Tight{chr(65+s)}18.lean").read_text()
        bound = int(re.search(r'codeA := (0x[\da-f]+)',text).group(1),16)
        assert all(int(m) == (bound >> (32*t)) % 2**32 for t,m in enumerate(high.max(-1)))
        groups = defaultdict(list)
        for shape,j,b in keys:
            if s == shape:
                groups[signature(560*s+2*j+b)].append((j,b))
        for group in groups.values():
            j,b = group[0]
            rest, _ = grid.run((np.concatenate((zero,price[variable])),0), j if b else -1)
            assert (rest == rest[:,0:1]).all()
            for j,b in group:
                costs = low[:,j] + common[:,0] + rest[:,0]
                assert packed(list(map(int,costs))) == expected[s,j,b]
                count += len(costs)
        print("shape",s,"discount classes",len(groups),"checked",count,flush=True)
    assert count == 70560
    print("PASS 70560 costs, 840 high bounds and 840 reserves")

if __name__ == "__main__":
    check()
