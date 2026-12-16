"""Separate degrees two and three for 17 through 70 keys."""

import sys, json
from pathlib import Path
from math import perm

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import pd, require, expand
from words import words

root = Path(__file__).with_name("degrees")


def lower(k, d):
    mu = {tuple(w): x for w, x in json.loads((root / f"m{k}.json").read_text())}
    den = mu[()]
    gain = k * (2 * mu[(-1,)] + mu[(1, -1)] - den)
    require(den > 0 and gain > 0 and gain**2 > 4 * k * den**2, "wrong objective")
    require((2**d - 1) * d < k - 2 * d + 1, "insufficient group bound")
    for m in range(d + 1):
        W = [w for w in words(m) if len(w) <= d]
        triangle = []
        for i, u in enumerate(W):
            row = []
            for v in W[: i + 1]:
                a = sum(t * perm(k - j, b) * mu[w] for w, j, b, t in expand(m, u, v))
                row.append((a, 0))
            triangle.append(row)
        pd(triangle, k)
    print(f"K={k}: degree {d} excluded by strict separation.", flush=True)


if __name__ == "__main__":
    for k in range(17, 71):
        lower(k, 2 if k <= 40 else 3)
