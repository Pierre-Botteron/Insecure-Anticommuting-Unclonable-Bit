"""Rigorous integer check of the collective strategy. Run without -O."""

import ctypes as ct
import sys
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parent
prod = ct.CDLL(sys.argv[1]).product
prod.argtypes = [ct.c_int] * 3 + [ct.c_void_p] * 3
prod.restype = ct.c_int
sqnorm = ct.CDLL(sys.argv[1]).sqnorm
sqnorm.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p]
sqnorm.restype = None
D = 1 << 48
d, r = 8, 5
m = d * r
n = 2 * m


def ceildiv(x, y):
    return -(-x // y)


def sqrtup(x):
    x = F(x)
    return F(isqrt((x.numerator * D**2) // x.denominator) + 1, D)


def mm(a, b):
    # Both operands have passed Ball's entry checks. Even for a full
    # scalar product the accumulator uses fewer than 127 magnitude bits.
    M, K, _ = a.shape
    K2, P, _ = b.shape
    assert K == K2 and 0 < K <= 2**19 and 0 < M <= 2**20 and 0 < P <= 2**20
    a = np.require(a, requirements=["C", "A"])
    bt = np.require(b.transpose(1, 0, 2), requirements=["C", "A"])
    out = np.empty((M, P, 2), np.int64)
    if prod(M, P, K, a.ctypes.data, bt.ctypes.data, out.ctypes.data):
        raise OverflowError
    return out


class Ball:
    """A Frobenius ball. Center coordinates and radius in units of 1/D."""

    def __init__(self, v, e=0):
        assert (
            v.dtype == np.int64
            and v.shape[-1] == 2
            and abs(int(v.min())) <= 2**53
            and abs(int(v.max())) <= 2**53
        )
        assert type(e) == int and e >= 0
        self.v, self.e = v, e
        self.shape = v.shape[:-1]

    def view(self, *s):
        return Ball(self.v.reshape(*s, 2), self.e)

    def tr(self, *p):
        return Ball(self.v.transpose(*p, len(p)), self.e)

    def __getitem__(self, key):
        return Ball(self.v[key], self.e)

    def conj(self):
        return Ball(self.v * np.array([1, -1], np.int64), self.e)

    def star(self):
        return self.conj().tr(1, 0)

    def __neg__(self):
        return Ball(-self.v, self.e)

    def __add__(self, y):
        assert self.shape == y.shape
        return Ball(self.v + y.v, self.e + y.e)

    def __sub__(self, y):
        return self + (-y)

    def scale(self, a, b=1):
        assert type(a) == type(b) == int and abs(a) <= 32 and 1 <= b <= k
        return Ball(
            (self.v * a + b // 2) // b,
            ceildiv(abs(a) * self.e, b) + isqrt(self.v.size // 2) + 1,
        )

    def rad(self):  # Upper bound on norm of center, in fixed point units
        v = np.require(self.v, requirements=["C", "A"])
        assert v.size <= 2**20
        a = (ct.c_uint64 * 2)()
        sqnorm(v.size // 2, v.ctypes.data, a)
        return isqrt(a[0] + (a[1] << 64)) + 1

    def norm(self):
        return F(self.rad() + self.e, D)

    def __matmul__(self, y):
        z = mm(self.v, y.v)
        err = self.e * y.e
        if self.e:
            err += self.e * y.rad()
        if y.e:
            err += y.e * self.rad()
        return Ball(z, ceildiv(err, D) + isqrt(z.size // 2) + 1)


def eye(n):
    v = np.zeros((n, n, 2), np.int64)
    v[np.arange(n), np.arange(n), 0] = D
    return Ball(v)


def dot(a, b, sgn=-1):
    assert a.shape == b.shape and sgn in [-1, 1]
    x = a.view(-1, 1).star() @ b.view(-1, 1)
    return F(int(x.v[0, 0, 0]) + sgn * x.e, D)


def outer(a, b):
    return (a.view(-1, 1) @ b.view(1, -1)).view(*a.shape, *b.shape)


def unit(x):
    s = dot(x, x)
    t = dot(x, x, 1)
    assert 0 < s <= t
    err = max(abs(1 - s), abs(1 - t)) * D
    return Ball(x.v, ceildiv(err.numerator, err.denominator))


def polar(x):
    err = x.star() @ x - eye(m)
    assert err.norm() < 1
    return Ball(x.v, err.rad() + err.e)


def add(xs):
    a, *bs = xs
    for b in bs:
        a = a + b
    return a


def pd(C):
    # Lower Schur bound. Each rounded entry costs <1, so subtract
    # the remaining dimension on the diagonal at each step.
    C = C.astype(object)
    while len(C):
        pivot = C[0, 0]
        assert type(pivot) == int and pivot > 0
        v = C[1:, 0]
        C = C[1:, 1:] - (v[:, None] * v[None, :]) // pivot
        C[np.diag_indices(len(C))] -= len(C)


def check_op(W, b):
    X, Y = W.v[..., 0], W.v[..., 1]
    C = np.block([[X, -Y], [Y, X]])
    pd(2 * (int(b * b * D) - W.e) * np.eye(2 * m, dtype=np.int64) - C - C.T)


data = np.load(root / "inputs.npz", allow_pickle=False)
p, q, U, V, R, H, L = [Ball(data[t]) for t in "pqUVRHL"]
assert [x.shape for x in [p, q, U, V, R, H, L]] == [
    (n,),
    (n,),
    (m, m),
    (m, m),
    (n, n),
    (2, m * r, m * r),
    (m * d, m * d),
]
p, q = unit(p), unit(q)
U, V = polar(U), polar(V)
leak = R @ q.conj().view(n, 1)
R = Ball(R.v, leak.rad() + leak.e)
bs = np.arange(n).reshape(2, d, r).transpose(0, 2, 1)
cs = bs.transpose(2, 0, 1).reshape(1, d, 2 * r)
u0 = F(735, 1000)
a0 = F(4)


def center(ids, blocks):
    def mean(ix, A):
        t = len(ix)
        rho = q[ix] @ q[ix].star()
        arr = A.view(m, t, m, t).tr(0, 2, 1, 3).view(m * m, t * t)
        return (arr @ rho.tr(1, 0).view(-1, 1)).view(m, m)

    mu = add(mean(ix, G) for ix, G in zip(ids, blocks, strict=True))
    ops = []
    Ws = []
    for ix, G in zip(ids, blocks, strict=True):
        assert np.array_equal(G.v, (-G.star()).v)
        G = Ball(G.v, len(ix) * (mu.rad() + mu.e))
        ops.append(G)
        T = G.star() @ G
        print("norm estimates", float(mu.norm()), float(sqrtup(T.norm())))
        assert T.norm() <= a0**2
        Ws.append(mean(ix, T))
    check_op(add(Ws), u0)
    return ops


HB = center(bs, [H[0], H[1]])
LC = center(cs, [L])


def split(x):
    A = x.view(-1, 2, d, r, 2, d, r).tr(1, 4, 0, 2, 6, 5, 3).view(4, -1, m, m)

    def left(B):
        return (U.star() @ B.tr(1, 0, 2).view(m, -1)).view(m, -1, m).tr(1, 0, 2)

    def right(B):
        return (B.view(-1, m) @ V.star()).view(-1, m, m)

    return [right(left(A[0])), right(A[1]), left(A[2]), -A[3]]


Y = split(outer(R.tr(1, 0), q))


def act(z, side):
    ids, ops = (cs, LC) if side else (bs, HB)
    out = np.zeros_like(z.v)
    err = 0
    for ix, G in zip(ids, ops, strict=True):
        a = z[ix]
        if side:
            a = a.tr(0, 1, 3, 2)
        b = (
            (G @ a.tr(2, 0, 3, 1).view(m * len(ix), -1))
            .view(m, len(ix), m, -1)
            .tr(1, 3, 0, 2)
        )
        if side:
            b = b.tr(0, 1, 3, 2)
        out[ix] = b.v
        err += b.e
    return Ball(out, err)


def actions(z):
    return [act(z, 0), act(z, 1)]


sy = [actions(y) for y in Y]
for k in range(205, 257):
    print("K =", k)
    N = k - 1
    X = [z.view(m, m) for z in split(outer(p, q) + R.scale(1, k))]
    sx = [actions(outer(q, x)) for x in X]
    den = 1 + dot(R, R, 1) / k
    f = F(N, k * k)
    base = dot(add(X), add(X)) + f * dot(add(Y), add(Y))
    gain = penalty = third = 0
    for i, j in combinations(range(4), 2):
        signs = (j % 2 - i % 2, j // 2 - i // 2)
        mult = F(19, 25) * sum(map(abs, signs))
        u, a = mult * u0, mult * a0

        def apply(terms):
            return add(b if s == 1 else -b for s, b in zip(signs, terms) if s).scale(
                19, 25
            )

        def bounds(t):
            ax, ay = apply(sx[t]), apply(sy[t])
            z = (q.view(n, 1).star() @ ay.view(n, -1)).view(m, m)
            l = ax + (ay - outer(q, z)).scale(1, k)
            d0 = f * z.norm()
            d1 = sqrtup(N) * l.norm() / k
            d2 = sqrtup(2 * N * (N - 1)) * u * Y[t].norm() / k**2
            e = [
                sqrtup(N) * u * d1,
                sqrtup(N) * u * d0 + a * d1 + sqrtup(2 * (N - 1)) * u * d2,
                sqrtup(2 * (N - 1)) * u * d1 + 2 * a * d2,
                sqrtup(3 * (N - 2)) * u * d2,
            ]
            return (
                z,
                l,
                d2,
                sqrtup(d0**2 + d1**2 + d2**2),
                sqrtup(sum(w * w for w in e)) / k,
            )

        zi, li, di, ui, vi = bounds(i)
        zj, lj, dj, uj, vj = bounds(j)
        gain += (
            2 * f * (dot(X[i], zj) + dot(Y[i], lj))
            - f * f * dot(zi, zj, 1)
            - f * dot(li, lj, 1)
        )
        penalty += di * dj
        third += min(ui * vj, uj * vi) / 3
    lower = base + gain - penalty - third
    assert lower > 0
    prob = lower / (4 * den)
    gap = k * (4 * prob - 2) - 2 * sqrtup(k)
    print("base, gain, two-site cost, Taylor cost in W units")
    print(
        *map(
            float,
            [
                k * (base / den - 2) - 2 * sqrtup(k),
                k * gain / den,
                k * penalty / den,
                k * third / den,
            ],
        )
    )
    print("p lower, W excess lower (rounded for display)", float(prob), float(gap))
    assert gap > F(9, 1000)
    if k == 205:
        assert prob > F(5349326, 10000000)
    print("PASS")
