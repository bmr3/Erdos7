"""Build witnesses for the early reserve values in EarlyRows12. Run from exact/."""
from check_reserve13 import grid
from pathlib import Path
import sys, json

def area(g, v, q):
    return 1000 * sum((6 - 2*(r == q//28) - (r == v//28)) *
                      (20 - 4*(t == (q//7)%4) - 4*(k == q%7)
                       - (t == (v//7)%4) - (k == v%7)) for r, t, k in g)

def witnesses():
    words = [0] * 6
    order = []
    for row in Path('early.jsonl').read_text().splitlines():
        (c, mode), _, b = json.loads(row)
        order.append((c,mode))
        assert len(b) == 140
        g = grid(c)
        for v, x in enumerate(b):
            q = next(i for i in (range(140) if mode else [v])
                     if (area(g,v,i)-105000)*(75 if mode else 1) == x)
            if mode:
                words[c] += q << (8*v)
    assert order == [(c, mode) for c in [4,3,2,5,0,1] for mode in range(2)]
    return words

if __name__ == '__main__':
    bits = sum(1000 << (30*s+10) for s in range(17))
    p = Path('../Lean/EarlyData14.lean')
    text = ('namespace OddCoverReserve\n'
            f'def fullBits : Nat := 0x{bits:x}\n'
            'def firstWords : List Nat := [\n' +
            ',\n'.join(f'  0x{w:x}' for w in witnesses()) +
            '\n]\nend OddCoverReserve\n')
    if '--check' in sys.argv:
        assert p.read_text() == text
    else:
        p.write_text(text)
    print(p.name, 12, 1680)
