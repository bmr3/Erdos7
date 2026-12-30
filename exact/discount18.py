"""Regenerate the proposed representatives for Discount18.lean.

Lean validates the count, group membership, active-cell multipliers and
idempotence and separation.  The script chooses the least group with the same signature.
"""
from pathlib import Path
import re
import sys


def signature(n):
    s, q = divmod(n, 560)
    b, r, c = ((0, 2, 0), (0, 2, 1), (1, 0, 0),
               (1, 0, 1), (1, 2, 1), (0, 0, 1))[s]
    j, enabled = divmod(q, 2)
    result = []
    for i in range(5):
        branch = int(i >= 2)
        for h in range(4):
            if (branch, h) == (b, 0) or (i, h) == (r, c):
                continue
            k = 4 * branch + h - int(4 * branch + h >= 4 * b)
            raw = ((j // 140 == branch) + (j // 28 % 5 == i)
                   + (j // 7 % 4 == h) + (j % 7 == k))
            result.append(max(0, 42 * raw * enabled - 49))
    return s, tuple(result)


def words(mask):
    rep = {}
    output = [0] * 6
    for n in range(3360):
        if mask >> n & 1:
            s, j = divmod(n, 560)
            value = rep.setdefault(signature(n), j)
            output[s] |= value << (10 * j)
    if len(rep) != 207:
        raise ValueError(len(rep))
    return output


def order(mask):
    blocks = words(mask)
    keys = sorted({560 * (n // 560) + ((blocks[n // 560] >> (10 * (n % 560))) % 1024)
                   for n in range(3360) if mask >> n & 1},
                  key=lambda n: (n // 560, signature(n)[1][::-1]))
    return '[ ' + ',\n    '.join(','.join(map(str, keys[j:j+16]))
                                for j in range(0, len(keys), 16)) + ' ]'


def main():
    lean = Path(__file__).resolve().parent.parent / 'Lean'
    if len(sys.argv) > 1:
        lean = Path(sys.argv[1])
    mask = int(re.search(r'def groupsMask .*? := (0x\w+)',
                         (lean / 'Classes17.lean').read_text()).group(1), 16)
    expected = '\n'.join(f'  | {i} => {a:#x}' for i, a in enumerate(words(mask)))
    p = lean / 'Discount18.lean'
    if len(sys.argv) > 2 and sys.argv[2] == '--print':
        print(expected)
        print(order(mask))
    elif expected not in p.read_text() or order(mask) not in p.read_text():
        raise ValueError('Incorrect representatives in Discount18.lean')
    else:
        print('PASS Discount18.lean, 504 groups, 207 representatives')


if __name__ == '__main__':
    main()
