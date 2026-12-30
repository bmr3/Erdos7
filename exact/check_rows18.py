"""External row dominance audit for the 41 initial prices.

Use only replacements in the same branch, containing the old cells,
with weakly larger multiplier per column and avoiding the residual row.
For paired cells the base load L before selecting a row is the same.
The new weight is equal to the old weight or four times greater.
No convexity assumption on rounded prices is required.
"""
from collections import Counter
import numpy as np
from blend17 import summaries
from soporte import Grid
from verified_prices import grouped

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def verify_prices():
    z, _ = grouped((23, 29, 12, 16, 6), 6, 1, knew=(2, 4, 4, 6, 8, 12, 16))
    assert z.shape == (41, 2, 200)
    f = [(z[:, 0]*q+21)//22+z[:, 1] for q in (5, 11, 17, 22)]
    u, v, b, k = np.indices((12, 9, 2, 3)).reshape(4, -1)
    U, V = u+1, v+1
    D, L = U*V, 1+b+V*k
    assert (L+U+D < 200).all()
    def row(a, t):
        return a[:, t+U]-a[:, t]
    def extra(a, t):
        return a[:, t+D]-a[:, t]
    count = 0
    for i, x in enumerate(f):
        assert (np.diff(x) >= 0).all()
        for high in f[i:]:
            for ratio in (1, 4):
                y = high*ratio
                # No extra move in this pair, or the old extra move
                # follows the selected row from x to y.
                assert (row(y, L) >= row(x, L)).all()
                assert (extra(y, L+U) >= extra(x, L+U)).all()
                # An extra move previously in y can move to the
                # unselected x or stay in y, preserving the total.
                assert ((extra(y, L) <= extra(x, L)) |
                        (row(y, L+D) >= row(x, L))).all()
                count += len(L)*len(z)
    return count


def undominated(g, mu, residual):
    a = np.full((5, 4), -1, dtype=np.int64)
    for i, (_, r, c) in enumerate(g.g):
        a[r, c] = mu[i]
    def dominates(q, r):
        return (q != r and q != residual and (q >= 2) == (r >= 2) and
                (a[q] >= a[r]).all() and
                (r == residual or q < r or (a[q] > a[r]).any()))
    best = [q for q in range(5) if not any(dominates(t, q) for t in range(5))]
    assert all(r in best or any(dominates(q, r) for q in best) for r in range(5))
    return best


def count_remaining():
    hist = Counter()
    for s in range(6):
        g = Grid(s)
        ms = {tuple([22]*g.n)}
        ms.update(tuple(22-np.maximum(6*g.h[j]-7, 0))
                  for ss, j, _, enabled, _ in summaries() if s == ss and enabled)
        hist.update(len(undominated(g, mu, i)) for mu in ms for i in range(5))
    return hist


if __name__ == '__main__':
    assert verify_prices() == 531360
    hist = count_remaining()
    assert hist == {2: 726, 3: 280, 4: 29}
    print('PASS 531360 cell-pair tests, retained rows',
          sum(n*k for n, k in hist.items()), 'of', 5*sum(hist.values()))
