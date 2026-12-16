"""Check lower bounds on the degree of an SOS (after degrees.py)."""

from pathlib import Path
import json
from math import perm
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import words as ob
from verify import pd, require, expand


def check(k, name):
    mu = {
        tuple(w): a for w, a in json.loads(Path(__file__).with_name(name).read_text())
    }
    den = mu[()]
    gain = k * (2 * mu[(-1,)] + mu[(1, -1)] - den)
    require(den > 0 and gain > 0 and gain**2 > 4 * k * den**2, "wrong objective")
    for m in range(5):
        W = ob.words(m)
        triangle = []
        for i, u in enumerate(W):
            row = []
            for v in W[: i + 1]:
                a = sum(t * perm(k - j, b) * mu[w] for w, j, b, t in expand(m, u, v))
                row.append((a, 0))
            triangle.append(row)
        pd(triangle, k)
    print(f"K={k}: degree 4 excluded by strict separation.", flush=True)


for k, path in enumerate(
    [
        "functional.json",
        "functional72.json",
        "functional73.json",
        "union74.json",
        "quartic75.json",
        "mixed76.json",
    ],
    71,
):
    check(k, path)
