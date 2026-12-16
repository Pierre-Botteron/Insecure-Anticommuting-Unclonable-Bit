#!/usr/bin/env python3
"""Check exact SOS certificates for the anticommuting scheme. Standard library only.
Run python3 -I -S verify.py [K ...] in the extracted directory.
Coefficients of a square are stored once per unordered pair, with the
off-diagonal factor of two already included.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import perm, isqrt, gcd
from pathlib import Path
import json
import sys


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def normalize(word):
    b, c, sign = [], [], 1
    for i in word:
        if i > 0:
            for j in c:
                if i != -j:
                    sign = -sign
            stack = b
        else:
            stack = c
        if stack and stack[-1] == i:
            stack.pop()
        else:
            stack.append(i)
    return rename(b + c), sign


def rename(w):
    d = {}
    return tuple((1 if j > 0 else -1) * d.setdefault(abs(j), len(d) + 1) for j in w)


@lru_cache(None)
def orbit(w):
    opts = set()
    for v in (w, w[::-1]):
        opts.add(normalize(v))
        opts.add(normalize(tuple(-i for i in v)))
    u, s = min(opts)
    return u, (0 if (u, -s) in opts else s)


def apply(w, t):
    return tuple(t[i - 1] if i > 0 else -t[-i - 1] for i in w)


@lru_cache(None)
def match(m, l, r):
    # Partial bijections of the left and right alphabets.
    # An anchor-anchor match is allowed only on the diagonal.
    out = []
    left = tuple(range(1, l + 1))
    for bits in product((0, 1), repeat=m):
        right = tuple(i + bit * m for i, bit in enumerate(bits, 1))
        start = m + sum(bits)

        def visit(L, R, seen):
            if len(L) == l and len(R) == r:
                out.append((L, R, start, len(seen) - start, (-1) ** sum(bits)))
                return
            x = len(L) < l
            for j in seen + (2 * m + 1 + len(seen),):
                if j in (L if x else R):
                    continue
                new = seen if j in seen else seen + (j,)
                if x:
                    visit(L + (j,), R, new)
                else:
                    visit(L, R + (j,), new)

        visit(left[:m], right, tuple(sorted(set(left[:m] + right))))
    return out


@lru_cache(None)
def expand(m, u, v):
    counts = defaultdict(int)
    for L, R, start, extra, phase in match(
        m, max(map(abs, u), default=0), max(map(abs, v), default=0)
    ):
        word = apply(u, L)[::-1] + apply(v, R)
        w, s = orbit(rename(word))
        if s:
            counts[w, start, extra] += phase * s
    return tuple((w, j, d, t) for (w, j, d), t in counts.items() if t)


def pd(triangle, k):
    # Conservative integer lower bounds, in the Loewner order.
    n = len(triangle)
    a = []
    for row in triangle:
        b = []
        for x, y in row:
            t = isqrt(k * y * y)
            b.append(x + (t if y >= 0 else -t - 1))
        b[-1] -= n
        a.append(b)
    for i in range(n):
        p = a[i][i]
        require(p > 0, "nonpositive lower pivot")
        for j in range(i + 1, n):
            for h in range(i + 1, j + 1):
                a[j][h] -= a[j][i] * a[h][i] // p
            a[j][j] -= n


def verify(data, expected):
    k, den, num, blocks = data
    require(k == expected and den > 0 and 0 < num <= den, "invalid parameters")
    common = 1
    for m, cols, tri, h in blocks:
        require(h > 0, "nonpositive denominator")
        common = common * h // gcd(common, h)
    accum = defaultdict(lambda: [0, 0])
    count = 0
    degree = 0
    for m, cols, tri, h in blocks:
        require(0 <= 2 * m <= k and len(tri) == len(cols) > 0, "bad block")
        F = []
        for col in cols:
            f = []
            for w, x, y in col:
                labels = set(map(abs, w))
                require(
                    labels == set(range(1, 1 + max([m] + list(labels)))), "bad labels"
                )
                require(max(labels, default=0) <= k, "excess labels")
                degree = max(degree, len(w))
                f.append((tuple(w), x, y))
            F.append(f)
        lower = []
        for i, row in enumerate(tri):
            require(len(row) == i + 1, "bad triangle")
            g = [(a, 0) if isinstance(a, int) else tuple(a) for a in row]
            # Twice the Gram matrix. Only diagonal entries need doubling.
            g[-1] = (2 * g[-1][0], 2 * g[-1][1])
            lower.append(g)
            for j, (a, b) in enumerate(g):
                for u, x, y in F[i]:
                    c = a * x + k * b * y
                    d = a * y + b * x
                    for v, s, t in F[j]:
                        key = (m, u, v) if u <= v else (m, v, u)
                        e = accum[key]
                        e[0] += (
                            (c * s + k * d * t) * (common // h) * (1 if i == j else 2)
                        )
                        e[1] += (c * t + d * s) * (common // h) * (1 if i == j else 2)
        pd(lower, k)
        count += len(cols)
    # Twice the identity throughout. Group before evaluating falling factorials.
    total = defaultdict(lambda: [0, 0])
    for (m, u, v), (a, b) in accum.items():
        if not (a or b):
            continue
        for w, j, d, t in expand(m, u, v):
            val = total[w]
            mult = t * perm(k - j, d)
            val[0] += mult * a
            val[1] += mult * b
    total[()][0] = k * (total[()][0] - 2 * num * common)
    total[()][1] = k * total[()][1] - 4 * den * common
    total[(-1,)][0] += 4 * den * common
    total[(1, -1)][0] += 2 * num * common
    r = isqrt(k)
    for w, (x, y) in total.items():
        require(
            (x + r * y == 0 if r * r == k else x == y == 0), f"nonzero residual at {w}"
        )
    require(
        degree == (2 if k <= 16 else 3 if k <= 40 else 4 if k <= 70 else 5),
        "unexpected SOS degree",
    )
    minimum = (k * num * num + den * den - 1) // (den * den)
    g = gcd(num, den)
    print(
        f"K={k}: beta={num//g}/{den//g}, degree {degree}, {len(blocks)} PD blocks, "
        f"{count} positive pivots, exact identity. Covers {minimum}..{k}.",
        flush=True,
    )
    return set(range(minimum, k + 1))


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent / "certs"
    keys = list(map(int, sys.argv[1:])) or sorted(
        int(p.stem) for p in folder.glob("*.json")
    )
    covered = set()
    for k in keys:
        covered.update(verify(json.loads((folder / f"{k}.json").read_text()), k))
    if len(sys.argv) == 1:
        require(
            not (set(range(8, 77)) - covered),
            "gap in certificate intervals",
        )
        print("Certified continuously from 8 through 76")
