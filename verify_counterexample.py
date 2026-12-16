#!/usr/bin/env python3
"""Check the constant-size identities in the counterexample to Conjecture 1.

Run: python3 verify_counterexample.py
Standard library, no numerical approximations. The large-K step is an
algebraic identity proved in the accompanying note; we also check its sign
formulas exhaustively on small bit strings. No exponentially large state
has to be allocated.
"""

from itertools import product
from fractions import Fraction as F

# a+b sqrt(6)+i(c+d sqrt(6)); all matrix entries are scaled by 4.
O = (0, 0, 0, 0)


def scalar(a):
    return (a, 0, 0, 0)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def conj(x):
    a, b, c, d = x
    return (a, b, -c, -d)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e + 6 * b * f - c * g - 6 * d * h,
        a * f + b * e - c * h - d * g,
        a * g + 6 * b * h + c * e + 6 * d * f,
        a * h + b * g + c * f + d * e,
    )


def total(xs):
    r = O
    for x in xs:
        r = add(r, x)
    return r


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


# Order for the pair (qutrit label, flag). Within each half of a 12 by 12
# matrix the bit carried by the four-dimensional register is fixed.
order = [(0, 0), (0, 1), (1, 0), (2, 0), (1, 1), (2, 1)]


def reflection(s):
    t = (0, 1, 0, 0)
    st = (0, s, 0, 0)
    A = [[O] * 12 for _ in range(12)]
    U = [
        [(0, 0, 4, 0), O, O, O, O, O],
        [O, scalar(2 * s), t, mul(scalar(-1), st), O, O],
        [O, mul(scalar(-1), st), scalar(3), scalar(s), O, O],
        [O, mul(scalar(-1), t), scalar(-s), scalar(-3), O, O],
        [O, O, O, O, O, scalar(4 * s)],
        [O, O, O, O, scalar(4), O],
    ]
    for i, j in product(range(6), repeat=2):
        A[i][j + 6] = U[i][j]
        A[j + 6][i] = conj(U[i][j])
    for i, j in product(range(12), repeat=2):
        require(A[i][j] == conj(A[j][i]), "not self-adjoint")
        val = total(mul(A[i][h], A[h][j]) for h in range(12))
        require(val == scalar(16 * (i == j)), "reflection squared is not identity")
    return A


def idx(d, bit, flag):
    return 6 * bit + order.index((d, flag))


def check_local():
    M, N = reflection(1), reflection(-1)

    # Work in the X basis on the shared qubit and the Z basis on the
    # setting qubit. The 16 labels below all have amplitude 1/4.
    def ket(a, b, u, v):
        return (a, b, idx(u * (a + 1), b, v), idx(v * (b + 1), a, u))

    states = [ket(*bits) for bits in product(range(2), repeat=4)]
    require(len(set(states)) == 16, "normalization")
    # Evaluate all 16 x 16 pairs independently. For the product
    # of the two tests, first flip a, then apply the X phase.
    sums = [O, O, O]
    for a, b in product(range(2), repeat=2):
        vals = [O, O, O]
        for u, v in product(range(2), repeat=2):
            _, _, j, k = ket(a, b, u, v)
            for ap, bp, jp, kp in states:
                mm, nn = M[jp][j], N[kp][k]
                if ap == a and bp != b and kp == k:
                    vals[0] = add(vals[0], mm)
                if ap != a and bp == b and jp == j:
                    vals[1] = add(vals[1], nn)
                if ap != a and bp != b:
                    vals[2] = add(vals[2], mul(mm, nn))
        signs = [(-1) ** a, (-1) ** b, (-1) ** (a + b + 1)]
        wanted = [
            (3 * signs[0], 0, -4 * signs[1], 0),
            (3 * signs[1], 0, -4 * signs[0], 0),
            scalar(48 * signs[2]),
        ]
        require(vals == wanted, f"local table differs in row {a,b}: {vals}")
        for h in range(3):
            sums[h] = add(sums[h], mul(scalar(signs[h]), vals[h]))
    require(all(v[1:] == (0, 0, 0) for v in sums), "nonrational sum")
    vals = [F(v[0], 16 * scale) for v, scale in zip(sums, (4, 4, 16))]
    require(vals == [F(3, 16), F(3, 16), F(3, 4)], "incorrect correlations")
    print("Exact local expectations:", *(str(t) for t in vals))
    value = sum(vals)
    print("Operator expectation per key:", value)
    print("Success probability for either sign:", (1 + value) / 4)
    require((1 + value) / 4 == F(17, 32), "incorrect probability")
    require(256 * (value - 1) ** 2 == 4 and 257 * (value - 1) ** 2 > 4, "threshold")


def check_signs():
    # A Clifford word is a sign and a sorted list of distinct indices.
    def normal(word):
        sign = 1
        stack = []
        for j in word:
            sign *= (-1) ** sum(x > j for x in stack)
            if j in stack:
                stack.remove(j)
            else:
                stack.append(j)
                stack.sort()
        return sign, stack

    for K in range(1, 9):
        for z in product(range(2), repeat=K):
            w = [j for j in range(K) if z[j]]
            for i in range(K):
                left = normal([i] + w)
                right = normal(w + [i])
                phase = (-1) ** sum(z[j] for j in range(K) if j != i)
                require(left == (phase * right[0], right[1]), "Bob phase")
                t = [j for j in range(K) if z[j] ^ (j == i)]
                require(right == ((-1) ** sum(z[i + 1 :]), t), "Charlie phase")
    print("Additional sign checks: K = 1,...,8 passed.")


if __name__ == "__main__":
    check_local()
    check_signs()
