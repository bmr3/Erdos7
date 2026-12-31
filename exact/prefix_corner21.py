"""Integer replay of the zero-zero middle contribution before row identification."""
import json
from pathlib import Path
import re
import sys

from prefix_high21 import pre


def verify(root, lean):
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = json.loads((root / 'summary16.json').read_text())[1]
    keys = [(s, q, v) for s, q, v, estimate, *_ in rows if estimate is None]
    words = [(int(k), int(w, 16)) for k, w in
             re.findall(r'\((\d+),(0x[\da-f]+)\)', (lean / 'MiddleCornerData21.lean').read_text())]
    assert len(words) == len(keys) == 209
    charges = []
    for (s, q, v), (key, word) in zip(keys, words, strict=True):
        assert (280*s + q)*140 + v == key
        intercept, row, column, hit, _ = pre(s)
        horizontal = 4 - 2*row[v] - row[:140:28]
        vertical = 16 - 4*column[v] - column[:28]
        factors = (horizontal[:, None, :] * vertical[None, :, :]).reshape(140, -1)
        units = factors @ intercept[q] + (factors * hit[q]).max(1)
        assert units.min() >= 0 and units.max() < 1024
        assert sum(int(t) << (10*i) for i, t in enumerate(units)) == word
        charges.extend((216196296*int(t) + 119)//120 for t in units)
    print('PASS', len(charges), 'middle low corner charges, min', min(charges), 'max', max(charges))


if __name__ == '__main__':
    data = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    target = Path(sys.argv[2]) if len(sys.argv) > 2 else data.parent / 'Lean'
    verify(data, target)
