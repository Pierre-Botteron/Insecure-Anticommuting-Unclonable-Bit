"""Exact upper certificate for the anticommuting cloning and MoE games.
Run: python3 verify_limit.py [certificate.json]
No SDP solver, floating point, or third-party dependency is needed.
"""

from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
import json
import sys


def relabel(x, y):
    # Assign 1,2,... in order of first appearance, first b then c.
    labels = {}
    return tuple(
        tuple(labels.setdefault(i, len(labels) + 1) for i in seq) for seq in (x, y)
    )


def cross(x, y):
    return -1 if sum(i != j for i in x for j in y) % 2 else 1


def reduce_word(x):
    out = []
    for i in x:
        if out and out[-1] == i:
            out.pop()
        else:
            out.append(i)
    return tuple(out)


@lru_cache(None)
def symmetric(word):
    # The real averaged state is invariant under adjoint, party exchange,
    # and simultaneous permutations. The first two may contribute signs.
    x, y = word
    s = cross(x, y)
    orbit = [
        (word, 1),
        (relabel(y, x), s),
        (relabel(x[::-1], y[::-1]), s),
        (relabel(y[::-1], x[::-1]), 1),
    ]
    if (word, -1) in orbit:
        return word, 0
    return min(orbit)


def entry(left, right):
    x, y = left
    z, t = right
    # (b_x c_y)^* b_z c_t = c_rev(y) b_rev(x) b_z c_t
    u = reduce_word(x[::-1] + z)
    v = reduce_word(y[::-1] + t)
    label, s = symmetric(relabel(u, v))
    return label, s * cross(y, u)


def check(path):
    data = json.loads(Path(path).read_text())
    scale = data["scale"]
    if type(scale) != int or scale <= 0:
        raise ValueError("bad denominator")
    total = defaultdict(int)
    finite = defaultdict(int)
    for r, words, F in data["blocks"]:
        if type(r) != int or not 0 <= r <= 4 or not F or len(F) != len(words):
            raise ValueError("bad block")
        if any(len(row) != len(F[0]) or any(type(x) != int for x in row) for row in F):
            raise ValueError("bad Gram factor")
        L = []
        for x, y in words:
            if not all(type(i) == int and 1 <= i <= 4 for i in x + y):
                raise ValueError("bad word")
            if len(x + y) > 4 or not set(range(1, r + 1)) <= set(x + y):
                raise ValueError("bad length or missing pin")
            L.append((tuple(x), tuple(y)))
        # Different copies have disjoint free indices. A pinned index is
        # shared precisely when its bit is set in the matching mask.
        for j, (x, y) in enumerate(L):
            weights = [
                (1 if i == j else 2) * sum(a * b for a, b in zip(F[i], F[j]))
                for i in range(j + 1)
            ]
            for mask in range(1 << r):
                parity = (-1) ** (r - bin(mask).count("1"))
                # M_r: free labels disjoint. N_r: equal free labels shared.
                for shared, coeffs, mult in [(False, total, 1), (True, finite, 4 - r)]:
                    if not mult:
                        continue

                    def mapped(seq):
                        return tuple(
                            i if (shared if i > r else (mask >> (i - 1)) & 1) else -i
                            for i in seq
                        )

                    right = (mapped(x), mapped(y))
                    for i, w in enumerate(weights):
                        if w:
                            key, sg = entry(L[i], right)
                            coeffs[key] += sg * parity * w * mult
        print("Checked pins:", r, "rows:", len(L), "columns:", len(F[0]), flush=True)
    # In the limit: 0 <= constant - den*(2<c> + <bc>) + residual.
    den = scale**2
    constant = total.pop(((), ()), 0)
    total[((), (1,))] += 2 * den
    total[((1,), (1,))] += den
    error = sum(abs(v) for v in total.values())
    bound = Fraction(den + constant + error, 4 * den)
    print("Constant numerator:", constant)
    print("Residual l1 numerator:", error)
    print("Common denominator:", den)
    print("Certified upper bound:", bound)
    print(
        "Rounded UP to 10 decimals: 0.%010d"
        % (-(-bound.numerator * 10**10 // bound.denominator))
    )
    penalty = Fraction(sum(abs(v) for v in finite.values()), 4 * den)
    print("Coefficient of 1/(K-8), K>8:", penalty)
    if penalty > 121:
        raise ValueError("incorrect finite-K correction")
    if bound > Fraction(5437938734, 10**10):
        raise ValueError("certificate does not prove the claimed upper bound")
    return bound


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("level4.json"))
