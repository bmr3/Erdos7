"""Check grouping of the central second hinge in Bands17.

Run after exact/compile.sh. The comparison is an external audit. It does
not replace a proof of the kernel inequalities. No floats are used.
"""
from itertools import combinations, product

import numpy as np

from check_class17 import project, summary24
from soporte import Grid

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Labels have index 12*b+6*d+2*h+e. The complement is the last group.
PARTS = [
    [], [[19]], [[23]], [[4], [5], [21], [23]],
    [[4], [5], [23]], [[22, 23]],
]
MASKS = [
    [], [[0, 1, 6, 7, 12, 13, 18, 19]], [[23], list(range(17, 23))],
    [[4, 10, 22], [5, 11], [21], [23]],
    [[4, 16, 22], [5, 11], [17], [23]],
    [[4, 5, 10, 11, 16, 17, 22, 23]],
]
# Every pair of labels in each clique fails at least one vertex
# when grouped. Thus the two indicated partition sizes are minimal
# for their respective rules and for this fixed target.
PART_CLIQUES = [[23], [19, 23], [4, 23], [0, 4, 5, 21, 23], [2, 4, 5, 23], [21, 23]]
MASK_CLIQUES = [[23], [19, 23], [5, 17, 23], [0, 4, 5, 21, 23], [2, 4, 5, 17, 23], [21, 23]]


def groups(subsets):
    used = [q for g in subsets for q in g]
    assert len(set(used)) == len(used)
    return subsets + [sorted(set(range(24)) - set(used))]


def saturate(families):
    labels = list(product(range(2), range(2), range(3), range(2)))
    def allows(x, y, mask):
        return (x[0] == y[0] and
                all((mask & (1 << j)) or x[j+1] == y[j+1] for j in range(3)))
    return np.array([[[any(allows(labels[q], y, mask) for q in g)
                       for y in labels] for g in families] for mask in range(8)])


def high(s, rate=36032716):
    g = Grid(s)
    base = np.array([0, rate])[:, None] * np.maximum(0, np.arange(200)-2)[None, :]
    _, _, raw = g.run((np.stack([np.zeros_like(base), base], 1), 0), second=True)
    target = raw.max(-1).reshape(5, 28)
    bands = {(x, y): summary24(g, s, 2*x, y) for x, y in product(range(2), repeat=2)}
    part = np.zeros((4, 5, 28, 24), dtype=np.int64)
    subset = groups(MASKS[s])
    assert len(MASK_CLIQUES[s]) == len(subset)
    triples = subset + list(combinations(MASK_CLIQUES[s], 2))
    sat = saturate(triples)
    upper = np.zeros((5, 28, len(triples)), dtype=np.int64)
    cache = {}
    for u, v in product(range(12), range(9)):
        x, t = int(u > 0), int(v > 0)
        i, r, c, k, h, m = bands[x, t]
        assert (h <= k).all()
        width = (u+1)*(v+1)
        den = (3**(u+1) if u else 6)*(5**(v+1) if v else 20)*width*(v+1)
        score = i + u*r + v*c + np.maximum((v+1)*h, m+v*k) + width*m
        shift = (u+1)*(v+1)**2
        assert int(score.max())*shift*rate + den < 2**63
        part[2*x+t] += (rate*project(score, u, v)+den-1)//den

        # For v>=t and h<=k, the slope is at most c+k.
        # Split the intercept by row side d since the row weight
        # depends only on d. All maxima then use one of four caches.
        if (x, t) not in cache:
            def pool(a):
                return (a[:, :, None, None, :] * sat).max(-1)
            side = np.arange(24)//6 % 2
            const = i + t*c + np.maximum((1+t)*h, m+t*k)
            lines = [(pool(const*(side == d)), pool(r*(side == d))) for d in (0, 1)]
            cache[x, t] = (lines, pool(c+k))
        lines, slope = cache[x, t]
        val = np.maximum(*(a+u*b for a, b in lines))
        val += (v-t)*slope + width*m[:, :, :, None]
        coeff = np.array([(u if mask & 1 else 1) * (v if mask & 2 else 1) *
                          (v if mask & 4 else 1) for mask in range(8)])
        assert int(val.max())*shift*rate + den < 2**63
        upper += (rate*np.einsum('ijkt,k->ijt', val, coeff)+den-1)//den
    assert np.array_equal(part.sum(0).max(-1), target)
    assert np.array_equal(upper[:, :, :len(subset)].max(-1), target)
    assert all((z > target).any() for z in upper[:, :, len(subset):].transpose(2, 0, 1))
    def joint(qs):
        return part[:, :, :, list(qs)].max(-1).sum(0)
    assert len(PART_CLIQUES[s]) == len(PARTS[s])+1
    assert all((joint(qs) <= target).all() for qs in groups(PARTS[s]))
    assert all((joint(qs) > target).any() for qs in combinations(PART_CLIQUES[s], 2))
    gap = part.max(-1).sum(0) - target
    print(s, 'parts', len(PARTS[s])+1, 'masks', len(subset), 'tight ungrouped',
          int((gap == 0).sum()), 'maximum excess', int(gap.max()))
    return int((gap == 0).sum())


if __name__ == '__main__':
    assert sum(high(s) for s in range(6)) == 592
    print('PASS all 840 high-price bounds and both minimal group counts')
