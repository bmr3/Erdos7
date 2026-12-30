"""External check of a mass filter for the first hinge, including discounts.

The grid and the full evaluator are unchanged. This script only tests
which initial marks and which projected marks need to be retained.
"""
from fractions import Fraction as F
from itertools import product

import numpy as np

from blend17 import summaries
from soporte import Grid
from verified_prices import grouped

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

DIMS = (2, 5, 4, 7)
AXES = [np.arange(280)[q] for q in (slice(None, None, 140), slice(0, 140, 28),
                                           slice(0, 28, 7), slice(0, 7))]


def error_estimates(alpha):
    # For each marked cell replace ceil(alpha*mu*load/22) by its
    # argument. The sum contributes at most n*max(w), and the gain
    # is the difference of two ceilings with error less than one.
    # Taking maxima and weighted averages preserves this bound.
    pre = 18*64
    assert F(alpha, 22) > pre
    # One further outer rounding per layer, plus sum 1/(dx*dy) < 1/30.
    post = 12*9 + F(pre, 30)
    # Change one coordinate of a mark while keeping the other three.
    # The four weights for the unrounded slope combine to
    # (6-X)*(20-Y)/120 in the infinite series. The omitted part in
    # one coordinate, expressed in units of mass, is nonnegative and
    # bounded by the two one-dimensional tails.
    tail = 17*22*120*(F(1, 3**11) + F(1, 5**8))
    assert tail < F(37, 100)
    assert (1-tail)*F(alpha, 22*120) > post


def peak_filter(g, mu):
    scores = (g.mass*mu) @ g.h.T
    return scores == scores.max(-1, keepdims=True)


def count_needed(g, mu, keep):
    # Union over all eight masks. A masked row can take any of its
    # layer winners only for u>0. Likewise for column/block when v>0.
    counts = []
    for u, v in product((0, 1), repeat=2):
        x = 4-g.x if not u else np.full((1, g.n), 2)
        y = 16-g.y if not v else np.full((1, g.n), 4)
        w = x[:, None, :]*y*mu
        used = keep.reshape((5, 28)+DIMS)
        if u:
            used = used.any(0, keepdims=True)
        if v:
            used = used.any(1, keepdims=True)
        for j in range(1, 4):
            if not (u if j == 1 else v):
                continue
            vals = w @ g.mark[j, AXES[j]].T
            shape = w.shape[:2] + tuple(DIMS[i] if i == j else 1 for i in range(4))
            winners = (vals == vals.max(-1, keepdims=True)).reshape(shape)
            used = used | (winners & used.any(2+j, keepdims=True))
        counts.append(int(used.sum())*(11 if u else 1)*(8 if v else 1))
    return sum(counts)


def verify(k, alpha, price):
    assert not price[int(k == 29)].any()
    assert np.array_equal(price[int(k == 35)], alpha*np.maximum(0, np.arange(200)-1))
    error_estimates(alpha)
    # Switches are 29=discounted component, 35=undiscounted.
    pr = (np.stack([np.zeros_like(price), price]), 0)
    total = np.zeros(4, dtype=np.int64)
    for s in range(6):
        g = Grid(s)
        ix = {tuple([22]*g.n): -1}
        if k == 29:
            for ss, j, _, enabled, _ in summaries():
                if ss == s and enabled:
                    mu = 22 - np.maximum(6*g.h[j]-7, 0)
                    ix[tuple(mu)] = j
        counts = np.zeros(4, dtype=np.int64)
        for mult, j in ix.items():
            mu = np.array(mult)
            keep = peak_filter(g, mu)
            _, _, raw = g.run(pr, j, second=True)
            winners = raw == raw.max(-1, keepdims=True)
            assert not (winners & ~keep).any()
            counts += [1, keep.size, int(keep.sum()), count_needed(g, mu, keep)]
        print(k, 'shape', s, *counts, flush=True)
        total += counts
    print(k, 'discount tables, original marks, retained marks, retained layer evaluations', *total)
    return tuple(map(int, total))


if __name__ == '__main__':
    prices, _ = grouped((23, 29, 12, 16, 6), 6, 1, knew=(2, 4, 4, 6, 8, 12, 16))
    a = verify(29, 6851266, prices[29])
    b = verify(35, 41309500, prices[35])
    assert a[:3] == (207, 8114400, 75175)
    print('PASS all first-hinge winners')
