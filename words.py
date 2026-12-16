"""Reduced words, up to permutations fixing the anchors."""

from itertools import permutations


def words(m):
    # All reduced words of length <=4, up to renaming the free indices.
    def go(a, b, t):
        if t >= m:
            for c in permutations(range(1, t + 1), m):
                d = dict(zip(c, range(1, m + 1)))
                yield tuple(
                    (1 if j > 0 else -1) * d.setdefault(abs(j), 1 + len(d))
                    for j in a + b
                )
        if len(a) + len(b) == 4:
            return
        for j in range(1, t + 2):
            if not b and (not a or a[-1] != j):
                yield from go(a + (j,), b, max(t, j))
            if not b or b[-1] != -j:
                yield from go(a, b + (-j,), max(t, j))

    return list(go((), (), 0))
