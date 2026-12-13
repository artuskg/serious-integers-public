#!/usr/bin/env python3
"""Round 12. Line spectra, prime tests and tube controls. Requires python-flint.
Run with --selftest for a fresh replay. Supply --checkpoint DIR to write
one JSON receipt per stage. --resume trusts completed stages in that own
directory after binding to script bytes, interpreter and library version.
No project imports. The final observation array is a pinned Round 11 input.
"""

import argparse
import itertools
import json
import sys
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, gcd, isqrt
from pathlib import Path

import flint
from flint import acb as C
from flint import arb as A
from flint import arb_mat, ctx, fmpz

if not __debug__:
    raise SystemExit("assertions required")
ctx.prec = 280
P = 41959


def integer(z):
    t = z.floor().unique_fmpz()
    assert t is not None
    return int(t)


SHIFTS = (0, 2, 4, 6, 8, 10, 12, 16, 20, 25)


TIMES = [(2, 0.5), (2, 1.5), (2, 2.75)]
WLIST = [(2.5, t) for t in SHIFTS] + [(1.5, t) for t in range(7, 12)] + TIMES
WLIST += [(1.5, 12), (2.5, 0.375), (1.5, 13)]


def parameters(typ):
    D, f = (10, 3) if typ == 0 else (2, 1)
    pi = A.pi()
    return A(D) / (2 * pi), (f * A(P).log() - A(D) / 2 * (2 * pi).log()) / pi


def karc(n, params, places):
    # Unit pairs on inverse quantiles of the continuous density beyond L.
    a, b = params
    L = A(48)
    p = b + a * L.log()
    T = L * (p - a)

    def F0(x):
        return x * (b + a * (x.log() - 1))

    m = integer(F0(A(1100)) - T)
    R = [A(0)] * n
    saved = ctx.cap
    ctx.cap = 14
    assert p > 3 and p < 14
    for k in range(m):
        t = T + k + A(".5")
        x = A(float(t) / 12)
        if n == 25:
            x = A(float(t) / 4)
        for _ in range(6):
            x = (x + (t - F0(x)) / (b + a * x.log())).mid()
        assert abs(t - F0(x)) < A("1e-35") and x > L
        y = x + A(0, "1e-35")
        base = 2 * ((y / 4).sin() / (y / 4)) ** 8
        # cos(j*y/2) by doubling/recurrence
        r = (y / 2).cos()
        u, v = A(1), r
        for j in range(n):
            R[j] += u * base
            u, v = v, 2 * r * v - u
    err = (
        2
        * (4**8)
        * ((b + a * A(1000).log() + a / 7) / 7 / A(1000) ** 7 + 2 / A(1000) ** 8)
    )
    assert err < A("5e-16") and T + m > F0(A(1000))
    R = [x + A(0, err) for x in R]
    # y=L+x, derivatives with respect to quantile count t.
    from flint import acb_series

    Y = acb_series([C(48), C(1)], prec=14)
    den = b + a * Y.log()
    for c, h in places:
        w = C(c, h)
        s = C(0)
        for j in range(65):
            m = 2 * j + 1
            s += (-1) ** j * (w / 48) ** m * (p / m + a / m**2)
        assert abs(w) < 26
        r = A(26) / 48
        err = r**131 * (p + a) / (1 - r**2)
        g = w / (w * w + Y * Y)
        for k in range(1, 12):
            g = g.derivative() / den
            if k % 2 == 1:
                s -= (A(2) ** (-k) - 1) * A.bernoulli(k + 1) * g[0] / factorial(k + 1)
        # 200/y^2 uniform Cauchy majorant
        err += (
            4 / (2 * A.pi()) ** 12 * 200 * factorial(12) * 4**12 / p**11 / (13 * L**13)
        )
        assert err < A("1e-19")
        R.append(2 * (s.real + A(0, err)))
    ctx.cap = saved
    return R


def local_cap(typ, T):
    D, f = (10, 3) if typ == 0 else (2, 1)
    return (
        A(5)
        / 2
        * (
            f * A(P).log()
            + D * A(".6")
            + A(D) / 2 * ((3 + T) / (2 * A.pi())).log()
            + A(D) / 2
        )
    )


def remainders(n, B, moving, points, radii, extra=()):
    from flint import acb_series as Ser

    keep = ctx.cap
    ctx.cap = 10
    mats = []
    weights = []
    major = []
    for l, ix, iy in moving:
        z, k = points[l]
        r = ((radii[ix] ** 2 if ix is not None else 0) + radii[iy] ** 2).sqrt().upper()
        assert 4 * r < A(".1")
        Z = Ser([z, 1], prec=10)
        a = Z / 4
        h = ((a.exp() - (-a).exp()) / (2 * a)) ** 8
        t = (Z / 2).exp()
        b = (t + 1 / t) / 2
        v, u = h, h * b
        V = [v, u]
        for _ in range(2, n):
            v, u = u, 2 * b * u - v
            V.append(u)
        for c, s in WLIST + list(extra):
            w = C(c, s)
            V.append(
                (w / (w * w - Z * Z) + w.conjugate() / (w.conjugate() ** 2 - Z * Z)) / 2
            )
        for j in range(2, 10):
            mats.append([x[j] for x in V])
            weights.append(k * r**j)
        major.append(
            k
            * (4 * r) ** 10
            / (1 - 4 * r)
            * ((z.real + A(".25")) * (2 + A(n - 1) / 2)).exp()
            * 2
        )
    ctx.cap = keep
    # Compute both real and imaginary projections BEFORE absolute values.
    br = B * arb_mat([[x.real for x in u] for u in mats]).transpose()
    bi = B * arb_mat([[x.imag for x in u] for u in mats]).transpose()
    out = []
    for j in range(B.nrows()):
        out.append(
            sum(
                (abs(br[j, k]).upper() + abs(bi[j, k]).upper()) * w
                for k, w in enumerate(weights)
            )
            + sum(major) * sum(abs(B[j, k]).upper() for k in range(B.ncols()))
        )
    return out


def col(z, n, deriv, places=WLIST):
    # Holomorphic column before taking real parts.
    if z == 0:
        assert not deriv
        L = [C(1)] * n
    else:
        a = z / 4
        h = (a.sinh() / a) ** 8
        if deriv:
            u = 2 * (a.cosh() / a.sinh() - 1 / a)
        L = []
        for j in range(n):
            d = A(j) / 2
            c = (d * z).cosh()
            if deriv == 0:
                L.append(h * c)
            else:
                assert deriv == 1
                L.append(h * (u * c + d * (d * z).sinh()))
    for c0, t in places:

        def term(w):
            a = w * w - z * z
            if deriv == 0:
                return w / a
            assert deriv == 1
            return 2 * w * z / a**2

        L.append((term(C(c0, t)) + term(C(c0, -t))) / 2)
    return L


def ksum(points, w):
    return sum(
        k
        * (w / (w * w - z * z) + w.conjugate() / (w.conjugate() ** 2 - z * z)).real
        / 2
        for z, k in points
    )


def certify(i, s, obs, Hrad="1e-12"):
    n = 39 if not i else 25
    F = {1, 2, 3, 4} if not i else set()
    v = [A(t) for t in s.split()]
    assert len(v) == (567 if i == 0 else 178)
    assert len(obs) == n + 21
    assert all(0 < x < 48 for x in v)
    assert all(x < y for x, y in itertools.pairwise(v))
    if not i:
        assert all(
            v[j].overlaps(A(y))
            for j, y in enumerate(
                (".27981644", ".40669760", ".51884976", ".87935736"), 1
            )
        )
    defect = [
        a - x.real + A(0, "1e-28") for a, x in zip(obs, col(C(0), n, 0), strict=True)
    ]
    J = []
    M = []
    dots = []
    pos = []
    for j, y in enumerate(v):
        z = C(0, y)
        defect = [a - 2 * b.real for a, b in zip(defect, col(z, n, 0), strict=True)]
        d = [-2 * b.imag for b in col(z, n, 1)]
        dots.append((z, 2))
        if j in F:
            pos.append(d)
        else:
            M.append((j, None, len(J)))
            J.append(d)
    mat = arb_mat(J)
    B = mat * (mat.transpose() * mat).inv()
    assert all(x.is_finite() for x in B.entries())
    b = B * arb_mat([[x] for x in defect])
    if F:
        corr = B * arb_mat(pos).transpose()
        for l in range(len(J)):
            b[l, 0] += A(0, sum(abs(corr[l, r]).upper() for r in range(4)) * A(Hrad))
    rad = [(2 * abs(x).upper() + A("1e-9")).upper() for x in b.entries()]
    E = M + [(j, None, len(J) + r) for r, j in enumerate(sorted(F))]
    dx = rad + [A(Hrad)] * len(F)
    boxes = v[:]
    for j, _, l in E:
        boxes[j] += A(0, dx[l])
    print(
        "boxes",
        i,
        "radius",
        max(rad),
        "min gap",
        min((y - x).lower() for x, y in itertools.pairwise(boxes)),
        boxes[0],
        flush=True,
    )
    err = remainders(n, B, E, dots, dx)
    ratio = max((x / r).upper() for x, r in zip(err, rad, strict=True))
    print("nonlinear ratio", ratio, flush=True)
    assert ratio < A(".074") and max(rad) < A(".0032")
    return boxes, B, E, dots, dx, defect, M


def band(vals):
    assert len(vals) == 12
    sup = A(0)
    # t=(43+x)/128, x in [0,11]. Direct interval Lagrange.
    for j in range(11 * 128):
        x = A(2 * j + 1, 1) / 256
        v = A(0)
        for i, y in enumerate(vals):
            for k in range(12):
                if i != k:
                    y = y * (x - k) / (i - k)
            v += y
        sup = max(sup, abs(v).upper())
    tail = A(10000) * factorial(11) / 96**12
    return sup + tail


GRID = [(1.5, j / 128) for j in range(43, 55)]


def continuous(i, n, result, hold):
    _boxes, B, E, dots, dx, defect, M = result
    grad = []
    for j, _, l in E:
        z, k = dots[j]
        grad.append([-k * t.imag for t in col(z, n, 1, GRID)[n:]])
    lam = arb_mat(grad[: len(M)]).transpose() * B
    base = lam * arb_mat([[x] for x in defect])
    R = arb_mat(
        [
            [-lam[j, l] for l in range(lam.ncols())] + [int(j == k) for k in range(12)]
            for j in range(12)
        ]
    )
    if len(E) > len(M):
        t = (
            arb_mat(grad[len(M) :]).transpose()
            - lam
            * arb_mat(
                [
                    [-2 * h.imag for h in col(dots[j][0], n, 1)]
                    for j, _, _ in E[len(M) :]
                ]
            ).transpose()
        )
        for k in range(12):
            base[k, 0] += A(
                0, sum(abs(t[k, l]).upper() for l in range(t.ncols())) * dx[-1]
            )
    err = remainders(n, R, E, dots, dx, GRID)
    vals = [
        ksum(dots + [(C(0), 1)], C(c, t)) - v + base[k, 0] + A(0, err[k] + A("1e-27"))
        for k, ((c, t), v) in enumerate(zip(GRID, hold, strict=True))
    ]
    b = band(vals)
    print("low interpolation", b, "rem", max(err), flush=True)
    assert b < (10 if not i else 2) * A("1.224") / 86000000
    assert b < A(["4.8e-9", "4.7e-10", "9.2e-10"][i])
    return b


def windows(i, b):
    # Include any possible ordering or overlap by endpoint sweep.
    a, c = parameters(i)
    f = lambda x: x * (c + a * (x.log() - 1))
    pos = b[:]
    for j in range(integer(f(A(51)) - f(A(48))) + 1):
        t = f(A(48)) + j + A(".5")
        x = A(48)
        for _ in range(5):
            x = (x + (t - f(x)) / (c + a * x.log())).mid()
        assert abs(t - f(x)) < A("1e-30")
        pos.append(x + A(0, "1e-29"))
    v = [A(0)] + pos + [-x for x in pos]
    e = []
    for x in v:
        u = (x - 1).lower()
        w = (x + 1).upper()
        if w < 0 or u > 49:
            continue
        l = F(str(float(u))) - F(1, 10**10)
        r = F(str(float(w))) + F(1, 10**10)
        assert A(l.numerator) / l.denominator < u and A(r.numerator) / r.denominator > w
        e.extend([(max(l, F(0)), 0), (r, 1)])
    high = cnt = 0
    slack = A(10000)
    for y, k in sorted(e):
        cnt += 1 - 2 * k
        if not k:
            high = max(high, cnt)
            slack = min(slack, local_cap(i, A(y.numerator) / y.denominator) - cnt)
    print("local count", high, slack, flush=True)
    assert cnt == 0 and slack > 0
    assert all(0 < x < 48 for x in b)
    if i:
        assert all(x < A(".26") or x > A(".31") for x in b)
    if not i:
        assert A(".1389") < b[0] < A(".1391") and all(t > A(".93") for t in b[5:])
        s = sum(3 / (A("2.25") + x * x) for x in b) + A(2) / 3
        assert 22 < s and s + 3 * ((c + a * A(48).log() + a) / 48 + A(1) / 48**2) < 33
    assert high == [29, 10, 9][i]
    assert slack > 21
    assert 2 * (c + a * A(50).log()) + 5 < local_cap(i, A(49))
    assert 2 * a * 52 < A(5) / 4 * (10 if i == 0 else 2) * 50
    return high


def fejer():
    """A direct projective Frobenius census and one two-width Weil test."""
    from flint import fmpz_poly, nmod_poly

    h = [3, 13, -15, -18, -1, 1]
    f = fmpz_poly(h)
    assert f.resultant(f.derivative()) == P**2
    top = integer(A(14).exp())
    assert top == 1202604
    prime = bytearray([1]) * (top + 1)
    trace = {1: (5, 6, 10), 2: (1, -2, -2), 3: (-1, 0, 1), 5: (0, 1, 0), 0: (1, 2, 4)}
    boxes = [(14, 14, 25), (14, 8, 10), (8, 8, 1)]

    def w(t):
        s = A(0)
        for l, r, b in boxes:
            a = t - ((l - r) // 2)
            d = t - ((l + r) // 2)
            if d >= 0:
                continue
            assert d < 0
            if a < 0:
                s += A(b) / l
            else:
                assert a > 0
                s -= b * d / (l * r)
        return s / 36

    def F2(t):
        if not t:
            return A(2).zeta(A(1) / 4) / 4
        v = [A(2 * j) + A(1) / 2 for j in range(45)]
        return sum((-t * x).exp() / x**2 for x in v) + A(0, "1e-110")

    W0 = sum(A(b) / l for l, r, b in boxes) / 36
    I = (
        sum(b * (F2((l - r) // 2) - F2((l + r) // 2)) / (l * r) for l, r, b in boxes)
        / 36
    )
    A0 = (A(1) / 4).digamma() - A.pi().log()
    mass = [
        (2 * fr * A(P).log() + d * A0) * W0 + 2 * d * I
        for d, fr in [(5, 2), (6, 2), (10, 3)]
    ]
    pop = [0] * 6
    nprime = nterms = 0
    for p in range(2, top + 1):
        if not prime[p]:
            continue
        if p * p <= top:
            prime[p * p :: p] = bytes(1 + (top - p * p) // p)
        nprime += 1
        if p == P:
            r = 0
        else:
            x = nmod_poly([0, 1], p)
            poly = nmod_poly(h, p)
            r = {5: 1, 2: 3, 1: 2, 0: 5}[(pow(x, p, poly) - x).gcd(poly).degree()]
        pop[r] += 1
        u = A(p).log()
        n = p
        k = 1
        while n <= top:
            nterms += 1
            d = r // gcd(k, r)
            value = 2 * u * w(k * u) / A(n).sqrt()
            for j, b in enumerate(trace[d]):
                mass[j] -= value * b
            n *= p
            k += 1

    def sinc(t):
        return t.sin() / t

    pair = 2 * ((5 * sinc(A(7) / 4) + sinc(A(1))) / 6) ** 2
    print(
        "ordinary counts", pop, nprime, nterms, "masses", mass, "pair", pair, flush=True
    )
    assert pair > A(".7412")
    assert all(
        A(str(t)) - A(".000001") < x < A(str(t)) + A(".000001")
        for t, x in zip((0.725685, 0.149123, 0.218616), mass, strict=True)
    )
    assert (pop, nprime, nterms) == ([1, 1494, 23425, 30851, 0, 37346], 93117, 93371)
    return pop, nprime, nterms


from collections import Counter
from itertools import permutations, product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cone5(v):
    m, x, y, z, w = v
    return (
        all(isinstance(t, int) for t in v)
        and min(m, m + z, x + y, x + y + z, w, x + z + w, y + z + w) >= 0
    )


def spin(a, b, c, h):
    return (c + h, h, a + c + h, b + c + h, a + b + h)


def goodspin(v, central=False):
    g, h, u, v, t = spin(*v)
    return (
        min(g, h, u, v, t) >= 0
        and u + v + h == t + 2 * g
        and (not central or (g == h == 1 and u % 2 == v % 2 == 0 and t % 2 == 1))
    )


R = ((0, 1, 1, 2, 1), (0, 1, 1, 4, 3), (0, 2, 2, 4, 3))
W1 = (1, 1, 1, -1, 0)
W2 = (2, 1, 1, -2, 1)


def census():
    g = [
        s
        for s in permutations(range(5))
        if sum(a > b for j, a in enumerate(s) for b in s[j + 1 :]) % 2 == 0
    ]
    assert len(g) == 60
    tab = [[g.index(tuple(a[i] for i in b)) for b in g] for a in g]

    def span(h):
        if len(h) == 60:
            return frozenset(h)
        out = {0}
        work = [0]
        while work:
            a = work.pop()
            for b in h:
                x = tab[a][b]
                if x not in out:
                    out.add(x)
                    work.append(x)
        return frozenset(out)

    trivial = frozenset({0})
    subs = {trivial}
    todo = [trivial]
    while todo:
        h = todo.pop()
        for a in range(1, 60):
            if a in h:
                continue
            k = span(h | {a})
            if k not in subs:
                subs.add(k)
                todo.append(k)
    assert Counter(map(len, subs)) == {
        1: 1,
        2: 15,
        3: 10,
        4: 5,
        5: 6,
        6: 10,
        10: 6,
        12: 5,
        60: 1,
    }
    rows = {
        1: (2, 6, 6, 8, 10),
        2: (2, -2, -2, 0, 2),
        3: (2, 0, 0, 2, -2),
        5: (2, 1, 1, -2, 0),
    }
    letters = [rows[len(span({i}))] for i in range(60)]
    vals = {}
    for h in subs:
        v = [sum(letters[i][j] for i in h) for j in range(5)]
        assert all(x % (2 * len(h)) == 0 for x in v)
        vals[h] = tuple(x // (2 * len(h)) for x in v)
    counter = Counter()
    kinds = Counter()
    for h, k in product(subs, repeat=2):
        both = span(h | k)
        v = tuple(
            x + y - z - w
            for x, y, z, w in zip(
                vals[h & k], vals[both], vals[h], vals[k], strict=True
            )
        )
        assert v[0] == 0 and v[1] == v[2] and min(v) >= 0
        counter[v] += 1
        if v in R:
            kinds[(R.index(v), *sorted([len(h), len(k)]))] += 1
        else:
            # C supplied by J or by X+Y. Remaining P0 and T are whole.
            a, b, c = v[1], v[3], v[4]
            l = max(0, b - a)
            assert min(b - 2 * l, a - b + l, c - 2 * l) >= 0
    assert len(subs) == 59 and len(counter) == 28 and sum(counter.values()) == 3481
    print("census", kinds, [counter[v] for v in R], flush=True)
    assert sum(counter[v] for v in R) == 240
    return [counter[v] for v in R]


def matrices(v):
    # Exhaustive real table over Q(sqrt(5)), computed in balls isolating integers.
    r = (1 + A(5).sqrt()) / 2
    s = 1 - r
    a = list(map(A, [2, 0, -1])) + [-r, -s]
    b = list(map(A, [2, 0, -1])) + [-s, -r]
    D = [
        [A(1)] * 5,
        [t * t - 1 for t in a],
        [t * t - 1 for t in b],
        [x * y for x, y in zip(a, b)],
        [t**4 - 3 * t**2 + 1 for t in a],
    ]
    S = [a, b, [t**3 - 2 * t for t in a], [t**5 - 4 * t**3 + 3 * t for t in a]]
    theta = [dot(v, w) for w in zip(*D)]

    def mul(chars):
        def ip(x, y, u):
            t = (
                sum(
                    k * a * b * c
                    for k, a, b, c in zip([1, 15, 20, 12, 12], x, y, u, strict=True)
                )
                / 60
            )
            assert t.rad() < A("1e-65") and t.unique_fmpz() is not None
            return int(t.unique_fmpz())

        assert all(
            ip(x, y, D[0]) == (i == j)
            for i, x in enumerate(chars)
            for j, y in enumerate(chars)
        )
        return [[ip(x, y, theta) for y in chars] for x in chars]

    return mul(D), mul(S), theta


def copositive(H):
    edges = []
    for i, h in enumerate(H):
        if h[i] < 0:
            return False
        for j in range(i):
            if h[j] < 0:
                if h[j] ** 2 > h[i] * H[j][j]:
                    return False
                edges.extend((i, j))
    return len(edges) == len(set(edges))


def limits(m):
    return (m // 2, 2 * m, m // 2)


def envelopes():
    for m in range(25):
        for l in range(m + 1):
            for w in range(2 * m + 2):
                p = max(l, 2 * l - 2 * w)
                v = (m, p // 2, p - p // 2, -l, w)
                assert cone5(v)
                assert all(dot(r, v) >= -n for r, n in zip(R, limits(m)))
        for idx, v in enumerate(
            [
                tuple(m * a for a in W1),
                tuple((m % 2) * a + (m // 2) * b for a, b in zip(W1, W2)),
            ]
        ):
            assert cone5(v)
            if idx == 0:
                assert dot(R[1], v) == -2 * m
            else:
                assert dot(R[0], v) == dot(R[2], v) == -(m // 2)
    for v in (W1, W2):
        x, y, t = matrices(v)
        assert copositive(x) and copositive(y)
        assert [int(a.unique_fmpz()) for a in t] == (
            [3, -1, 0, 3, 3] if v == W1 else [5, 1, -1, 5, 5]
        )
    assert cone5((0, -1, 1, 1, 0)) and cone5((0, -1, 1, 0, 1))
    assert all(goodspin(v, True) for v in ((1, 1, 0, 1), (-1, 1, 0, 1), (1, -1, 0, 1)))
    assert all(
        goodspin(v)
        for v in ((-1, 1, 1, 0), (1, -1, 1, 0), (-1, 0, 0, 1), (0, 0, -1, 1))
    )
    print("local envelopes and projective self-squares OK", flush=True)


def peaks(D):
    for i, n in enumerate((39, 25, 25)):
        m = [A(t) for t in D[0][:n]]
        if i:
            m = [a + A(t) for a, t in zip(m, D[i][:n])]
        T = arb_mat([[m[abs(k - l)] for k in range(n)] for l in range(n)])
        v = arb_mat([[A(1)]] * n)
        b = T.inv() * v
        assert all(t.is_finite() for t in b.entries())
        # The estimated bound uses one explicit polynomial. No positivity of
        # an interval inverse is needed. Normalize again after rounding.
        w = arb_mat([[(t * 2**64).floor().mid() / 2**64] for t in b.entries()])
        value = (w.transpose() * T * w)[0, 0] / sum(w.entries()) ** 2
        assert (
            A(["2.21391", "5.98436", "5.07929"][i])
            < value
            < A(["2.21392", "5.98437", "5.07930"][i])
        )
        print("central square", i, value)


def selector():
    # At depth 14 modulo powers of 3, two independent numerator factors.
    p, t, k = 3, 2, 14
    q = p**k
    us = [1, 10, 73, 730]
    assert all((p ** (k - t) - 1) % u == 0 and u % 9 == 1 for u in us)
    assert all((u - 1) % 27 for u in us[1:3])
    assert len({x % (q // p) for x in us}) == 4
    n = p ** (k - 2)
    # Discrete logs to the p-adic generator of 1+9 Z.
    logs = {1: 0}
    y = 1
    for j in range(1, n):
        y = 10 * y % q
        if y in us:
            logs[y] = j
    assert (
        y * 10 % q == 1
        and len(logs) == 4
        and (logs[730] - logs[10] - logs[73]) % n == 0
    )
    a, b = logs[10], logs[73]
    assert a % 3 and b % 3
    prime = next(n * j + 1 for j in range(2, 300, 2) if fmpz(n * j + 1).is_prime())
    w = next(
        x
        for x in [pow(z, (prime - 1) // n, prime) for z in range(2, 25)]
        if pow(x, n // 3, prime) != 1
    )
    assert pow(w, n, prime) == 1

    # Fourier rows at all four corners. Check independence after coalescing.
    def rank(labels):
        M = [[pow(w, e * logs[u], prime) for e in labels] for u in us]
        r = 0
        for j in range(len(labels)):
            y = next((i for i in range(r, len(M)) if M[i][j]), None)
            if y is None:
                continue
            M[r], M[y] = M[y], M[r]
            M[r] = [x * pow(M[r][j], -1, prime) % prime for x in M[r]]
            for i in range(r + 1, len(M)):
                M[i] = [(l - M[i][j] * z) % prime for l, z in zip(M[i], M[r])]
            r += 1
        return r

    for labels in ((0, 1, 2), (1, 2, 4), (1, 1 + n // 3, 1 + 2 * n // 3)):
        assert rank(labels) == 3
    print("selector", q, prime, a, b)
    return rank, n


def gamma_test():
    # Check the phase and constants of the dual Mellin kernel independently.
    def GR(x):
        return C(A.pi()) ** (-x / 2) * (x / 2).gamma()

    for e, T in product((0, 1), (90, 240, 1200)):
        s = C(".87", ".63")
        w = C("-.125", T)
        g = GR(1 - w + e) ** 2 / GR(w + e) ** 2 * (w - s).gamma()
        f = (s - w) * C(0, A.pi() / 2)
        left = g * (2 * A.pi()) ** (s - w) * f.exp()
        z = 1 - w - s
        right = (
            (-1) ** e * z.gamma() * (2 * A.pi()) ** (-z) * (z * C(0, A.pi() / 2)).exp()
        )
        err = abs(left / right - 1)
        assert err < 3 / A(T)
        yield e, T, left / right


def green():
    # Exact circle at the center. A pole and a zero contribute opposite charges.
    r = A(4) / 5
    p = A(1) / 10
    z = A(2) / 5
    pg = (r / p).log()
    zg = (r / z).log()
    assert abs((z / p).log() - pg + zg) < A("1e-75")
    assert pg > 0 and zg > 0
    # Unit-disk mean of one simple pole and zero for independent Blaschke check.
    assert abs(((r**256 - z**256) / (r**256 - p**256)).log() / 256) < A("1e-73")
    # Single-modulus versus prime-family exponents and the exact minimax point.
    for d in (F(1, 6), F(1, 5), F(1, 4), F(9, 20)):
        B = 1 / (1 + 2 * d)
        H = 4 * d * B
        assert 1 - (1 - 2 * d) * B == H and 2 * d < H < 1
        for i in range(1, 1001):
            t = F(i, 1000)
            m = -(-B // t)
            assert B <= m * t <= 2 * B
            assert max(1 - (1 - 2 * d) * m * t, 2 * d * m * t) <= H
    return pg, zg


def lattice_test():
    # Periodized sinc-square mass, including omitted tails, at translated
    # locations. The two Hurwitz inputs cover disjoint half tails.
    pi = A.pi()
    rejected = 0
    for a, b in ((1, 2), (1, 7), (7, 13), (999, 1000)):
        u = A(a) / b
        v = (pi * u).sin() ** 2 / pi**2
        L = 12
        body = sum(v / (j - u) ** 2 for j in range(-L, L + 1))
        tails = [v * A(2).zeta(L + 1 + s * u) for s in (-1, 1)]
        assert abs(body + sum(tails) - 1) < A("1e-60")
        for wrong in [body, body + tails[0], body + tails[1], 2 * (body + sum(tails))]:
            assert abs(wrong - 1) > A("1e-10")
            rejected += 1
    # At the SC-20 example even T puts the three ordinates exactly on nodes.
    for T in (16, 64, 1024):
        for nu in (-1, 1, 9):
            orders = {0: 1, T // 2: -1, -T // 2: -1}
            grid = {j: -x - (F(nu, 2) if not j else 0) for j, x in orders.items()}

            def excess(delta, T=T, grid=grid):
                return sum(
                    max(
                        A(0),
                        A(y.numerator) / y.denominator
                        + (A(delta) / 2 if not j else 0)
                        - 1 / A(T).sqrt(),
                    )
                    / (1 + (2 * pi * j / T) ** 2)
                    for j, y in grid.items()
                )

            assert abs(excess(nu) - 2 * (1 - 1 / A(T).sqrt()) / (1 + pi * pi)) < A(
                "1e-70"
            )
        # Removing or reversing the square correction changes a unit central pole
        # in a quaternionic channel to an incorrect limiting depth.
        raw = F(3, 2) - F(1, isqrt(T))
        correct = 1 - F(1, isqrt(T))
        assert raw - F(1, 2) == correct
        for incorrect in (raw, raw + F(1, 2)):
            assert incorrect != correct
            rejected += 1
    print("Nyquist mass controls", rejected, "rejected", flush=True)
    return rejected


def verify_algebra(D, roots, selftest):
    seen = []

    def reject(name, accepted):
        assert not accepted, name
        assert name not in seen
        seen.append(name)

    assert census() == [150, 30, 60]
    envelopes()
    rank, n = selector()
    charge, zero = green()
    ratios = list(gamma_test())
    if not selftest:
        return 0
    for j, v in enumerate((W1, W2)):
        negs = [sum(a * b for a, b in zip(r, v)) for r in R]
        expected = [[0, -2, 0], [-1, -3, -1]][j]
        assert negs == expected
        for i in range(3):
            bad = list(R[i])
            bad[3] -= 1
            reject(f"drop a four {i} {j}", dot(bad, v) == expected[i])
        t, u, _ = matrices(v)
        for k, A0 in enumerate((t, u)):
            h = [l[:] for l in A0]
            h[0][0] = 0
            reject(f"erase block diagonal {j} {k}", copositive(h))
    for j, v in enumerate(
        (
            (-1, 0, 0, 1, 0),
            (0, 0, 1, -1, 1),
            (0, -1, 0, 1, 0),
            (1, 0, 0, -1, 1),
            (0, 1, 1, 1, -1),
            (0, -1, 1, 0, 0),
            (0, 1, -1, 0, 0),
        )
    ):
        reject("Heilbronn inequality " + str(j), cone5(v))
    for j, v in enumerate(
        (
            (-1, -1, 0, 1),
            (-2, 2, 0, 1),
            (-1, 0, 0, 0),
            (0, -1, 0, 0),
            (2, 2, -2, 1),
            (2, 2, 3, -1),
        )
    ):
        reject("spin cone " + str(j), goodspin(v))
    for j, v in enumerate(((0, 0, 0, 1), (1, 0, 0, 1), (1, 1, 2, 1), (1, 1, 0, 3))):
        reject("central restriction " + str(j), goodspin(v, True))
    for i in range(3):
        reject(
            "imprimitive packet collision " + str(i), rank([0, i + 1, i + 1 + n]) == 3
        )
        reject("constant column retained " + str(i), rank([0, 0, i + 1]) == 3)
        z = roots[i].split()
        for j in (0, len(z) // 2, len(z) - 1):
            w = list(z)
            w[j] = str(A(z[j]) + A(".013"))
            reject(f"altered orbit {i} {j}", root_ok(i, "\n".join(w) + "\n"))
        for j in (0, len(D[i]) - 13, len(D[i]) - 1):
            v = [row[:] for row in D]
            v[i][j] = str(A(v[i][j]) + A(".01"))
            reject(f"altered observation {i} {j}", data_ok(v))
    for e, T, x in ratios:
        reject(f"opposite phase {e} {T}", abs(x + 1) < 3 / A(T))
        reject(f"lost archimedean factor {e} {T}", abs(2 * x - 1) < 3 / A(T))
    for i, x in enumerate((charge + zero, zero - charge, -charge - zero, charge, zero)):
        reject("Green sign or omission " + str(i), abs(x - A(4).log()) < A("1e-65"))
    for k in (1, 2, 4, 12):
        signed = F(1) - F(2, k)
        absolute = F(1) + F(2, k)
        assert absolute - signed == F(4, k)
        reject("replace absolute by signed " + str(k), absolute == signed)
    assert len(seen) == 72
    print("mutations", len(seen), "rejected", seen, flush=True)
    return len(seen) + lattice_test()


def digest(text):
    return sha256(text.encode()).hexdigest()


def data_ok(values):
    return (
        digest(repr(values))
        == "c598424106f91aa4e0ff84f4c95a62de8a8c870db53e715c2b0adbd6bc6f6da1"
    )


def root_ok(i, text):
    return digest(text) == ROOT_SEALS[i]


def measure(i):
    n = 39 if not i else 25
    T = karc(n, parameters(i), WLIST + GRID)
    o = [A(x) - y for x, y in zip(OBS[i], T, strict=True)]
    result = certify(i, ROOTS[i], o[:-12])
    window = windows(i, result[0])
    gap = continuous(
        i,
        n,
        result,
        [
            A(x).mid() - y + A(0, "1e-20")
            for x, y in zip(OBS[i][-12:], T[-12:], strict=True)
        ],
    )
    # The analytic perturbations cost less than the per-equation reserve.
    assert 4 * 21 * A("1e-34") + 8 * A("1e-33") < A("1e-28")
    return {
        "equations": n + 21,
        "pairs": len(result[0]),
        "unit_window": window,
        "low_bound": str(gap),
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--selftest", action="store_true")
    cli.add_argument("--checkpoint", type=Path)
    cli.add_argument("--resume", action="store_true")
    args = cli.parse_args()
    assert not args.resume or args.checkpoint
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    key = digest(
        repr(
            [
                sha256(Path(__file__).read_bytes()).hexdigest(),
                sys.version,
                flint.__version__,
                args.selftest,
            ]
        )
    )

    def stage(name, fn):
        path = (
            args.checkpoint / (name + "-" + key + ".json") if args.checkpoint else None
        )
        if path and args.resume and path.exists():
            record = json.loads(path.read_text())
            assert (
                record[:2] == [key, name]
                and digest(json.dumps(record[:3])) == record[3]
            )
            print("resumed", name, flush=True)
            return record[2]
        value = fn()
        if path:
            out = [key, name, value]
            out.append(digest(json.dumps(out)))
            with path.open("x") as stream:
                json.dump(out, stream)
        return value

    print("run", key, flint.__version__, flush=True)
    assert data_ok(OBS) and all(root_ok(i, r) for i, r in enumerate(ROOTS))
    peaks(OBS)
    k = stage("algebra", lambda: verify_algebra(OBS, ROOTS, args.selftest))
    stage("projective", fejer)
    rows = [
        stage(name, lambda i=i: measure(i))
        for i, name in enumerate(("ten", "first", "second"))
    ]
    assert sum(x["equations"] for x in rows) == 152
    print("PASS", k, "rejections", rows, flush=True)


ROOT_SEALS = [
    "bebb5a82914444ee9d452990e755a6e21541993e3042180043197d271324f23e",
    "83b2f19a59cde1b6b2d993b760bdaf9d04b62ea60ea73b91a658e51e8f70ef1d",
    "5eceb7d1cb5268ee24e32af7457492dfc4a6731dccafc906caed6bcd1697068d",
]

# Exact decimal orbit centers in the order G, a, b.
ROOTS = (
    """0.13899458956897064108192529388265434408
0.27981644000000000000000000000000000000
0.40669760000000000000000000000000000000
0.51884976000000000000000000000000000000
0.87935736000000000000000000000000000000
0.98424049910377748212792386211586741461
1.0406584679075392639148110426550191763
1.2010862447295101345050452310286863151
1.3145358471610354422043015520857703588
1.3983812784808904943575588593351418521
1.4647459159125952377548335560868011696
1.5636416482503179236057696167186929464
1.7750732659244921825893670792755700838
2.0165019137066140372224536090573731878
2.1448770399168690352285199556234845032
2.1730785962410710566984213218961251187
2.3116315830573956299742814762858327157
2.3487801257620630531137624650806499169
2.5580851930867380338190238516407088937
2.6726986159424338880804962663904935787
2.7144236444419838226856667925063187100
2.7895355607824315645155544466566769615
2.8979727292061844849422180901928661123
2.9837855282977038605210128476240384124
3.0243729785347665816248831234558372807
3.2305163385633149925381647478716553591
3.4813933800455447615798609574445223607
3.5613360790863293724536842069479555695
3.6288607989571014521010104809235981887
3.7219685934932029637632505269697307304
3.7555624228912270156920542142288104647
3.9432706723782352514659941989123554973
4.0652550607548954623709960113323329321
4.1081970791520027961925373473737075873
4.1343681124413665053432302091848673450
4.3801301228280671360951399767580134385
4.4662267868611652256819307343624906128
4.5067902274839256671129953319601657865
4.6956105050195039628863501943120297767
4.7947407837499616382832886063957270282
4.8487766490559379758195629583051890897
4.9049866925646963877905008220254677950
5.0514082571433899036326296102525205312
5.1443027865257278061310449500471464689
5.2253185644917778867871815612388018227
5.3638599577915267505144304181623269031
5.4064232116620664979702727003985122385
5.5200780896553010395513748871230894079
5.6804377859597522781726686701255455981
5.7683380034453239954321148791452720142
5.7873963407656985742727840440269718148
6.0865549468782011554151442750057589306
6.1692400199677074487924927863343539780
6.1902695835637790168633466054081667471
6.3446320012706096432776515248338397815
6.3711567658947612623591589157434512380
6.5106866343157177981965782801374118407
6.5311901262232901415198106201010214672
6.8078477211727156811962930132466414024
6.8327074039959962395240960450015847940
6.8682194691973117142362931989093803776
6.9726776728825727480457062008393719043
6.9728582781319190224500445097019567712
7.1164451242589276049508311454995724245
7.1166121963082778787655617534021601650
7.1533651601082285885993257653691866621
7.7083174122263179517771491384871825371
7.7226186665585899336236712777362641298
7.7226922817801167900610069580098480185
7.7379875717338201011808234583477807224
7.8294415230313740548638496217301347517
7.8368654148987408342641589644615854928
7.8369325283619958892531663073296976642
8.0961800767958723842401516225490767659
8.1610808680290729519993719881350922074
8.2388078157834486190412184866337126350
8.4613221181935757272305782679275438628
8.5538426034839426517898773644591326585
8.6297360116109053589963354485000096114
8.7124389240783741704749471619205485867
8.8011670690522852704646421159362856045
8.8551130683572382451521128758005008732
8.9025554411020195534370134209250022184
8.9508583293564005574552376001664411172
9.0139823498309462887118273012752576016
9.1126483389955776876140498819495879066
9.2698800429373168775980596328814026380
9.4731208035644983320916949966082577966
9.6310167828752694190538437026840353005
9.7262633241931737074641733121025755845
9.7812536583486852308409124009289815815
9.8198484986803917615039079269205397659
9.8558545240194532791626449513276030206
9.9014700481601763654322772295449038920
9.9438212167500919860339621440901533193
10.001381973462641573650946484343959138
10.098072714234930740556435792442097249
10.218888328721644456106229110535851417
10.445347169565218655605159732457501657
10.598619287792905564877139049917467207
10.716773760903401301709965472625406171
10.768210943629536714573508725106555186
10.818767547545247179639861365820658723
10.850170424254758323835721046289613017
10.886764076135981752099727288579221083
10.933331838505353980325614315390010999
10.981853056429085831982185088276026283
11.093551212465339452804544207327716116
11.329088452213910554444729820580592770
11.638517240040999993585303119104945859
11.808940577429858253168283740213363809
11.867423334775466598155855030412524455
11.900355203238539416012316701292798910
11.918662848646584679571206576329218799
11.934456399694869842764636098425045772
11.948295821960526203293113430974793496
11.964770944795244280379347189241360748
11.982319170319687748402692802380135217
12.006540232986546684368680436578253301
12.033179493215777468247926477079208252
12.074089782497324883574528448597519821
12.138866543674803018533958259438693799
12.320183108399690744359376739435984142
12.744107921084309118176365777497580897
13.034028255265141348800883113853076199
13.156129558585212344903035042471000617
13.238239377589003459461860231690633215
13.310285870730520053589578012848589980
13.370094471898090656919284146879191801
13.429208168347765582770758840162811476
13.491667516438364914754528826197078978
13.555874332970251133806394384237729862
13.601573962095914666673674753068587226
13.649966010431863316335923698869167258
13.680454708602375244410280635139055027
13.704985932375504905642078189978998395
13.722909353049054531339272944407778794
13.742177178630689235888626685509293068
13.796540766432073461121065080373174599
13.846229924531074533544214508791724876
13.913720833764831007617635483243481879
13.999152508824122316661297568800268161
14.099501555362372523891611779837912818
14.209720408845268753390442617096746308
14.324943253352655100371128106039137018
14.441919822813630036860852159586939768
14.559016929228963408179845150144479641
14.675603737910656410581548357773615175
14.791578920225954640499570891318284884
14.907154950283634824109813815850097891
15.022715482586572143850865766451098156
15.138611646383400876887403130621441887
15.254887725363041666389665655107660388
15.371026807533392148810353207215111079
15.485846049338182812718314374000860308
15.597637673207384336061126172492687570
15.704521376688448904900522283036961891
15.804830278314556094439996160815548053
15.897357602659004967337295098027070289
15.981421787413780121903668600245860912
16.056841057045696619861446004671670301
16.123921278063514205593915220926768810
16.183481789694776997461343009962008269
16.236874466591557185192270936769249431
16.285934104778617271582325072281357993
16.332830098290753561065520770357151319
16.379841302501668578998422276886283916
16.429112006496114256533922703491234362
16.482449821258466067438423712481414223
16.541201429333213642263374498371060484
16.606208537712099943345154949632525715
16.677821987288344045867573923586171410
16.755946026513889189164011402911098236
16.840095305821717253746295373472469652
16.929464269013973752534392376897198055
17.023020856481074820412025788023231937
17.119630363218930349918878716663222376
17.218189448304281051128583736988906981
17.317738373708230808524083078001031310
17.417536476663569210518373048049239873
17.517093104230594824335552831283966216
17.616150168784998273153743999178403160
17.714638117563982899529442448494285707
17.812622163088274262574061916649992811
17.910240134014212830154063405014101861
18.007661779604659580317562929757644821
18.105071310571566821347127266214858263
18.202621301275021659408484591816137193
18.300389181131201919165248332297179001
18.398392354119843672634783451991721407
18.496587280318483856996875022167325519
18.594838284111979250195995547294859045
18.692956072124353422629460103270215033
18.790742039900836718438976241333161943
18.887943209075717478469452133422481192
18.984224459518764284118170145985523082
19.079217532669098759548754456362308814
19.172561414038362281419529873853805632
19.263909318671272664646050203302367501
19.352931177543941580497159793573173254
19.439318968026900772376965144474876186
19.522812460017171044134951421661472071
19.603247110286691769490103077679729239
19.680588472921279761158302751664233362
19.754938947968620492274340570933567771
19.826537836867076182429342617390128507
19.895763314635144263985104286637650603
19.963121993932675476723806341025256223
20.029217000847893588502408026474739796
20.094700951710146132599648515027800919
20.160224031130047479127387451898856700
20.226384198434944722832857895998512655
20.293685638560704704363501432911263136
20.362511313387168165467164366895542273
20.433112483151540458620636118489328968
20.505614128571292228784729931837702472
20.580032788247646418929608348566512174
20.656302157426332386179696797770108890
20.734301117897993644936229704405535988
20.813879851535068926485173967092968124
20.894881744569205690177774966780774547
20.977159567236175642412679185046837694
21.060584522982738395776186420493971805
21.145048413850937389280815154493416086
21.230460880401571944201358458079946170
21.316743112081015273102478816524500525
21.403818751295570084443539851203438187
21.491603775962552077443859891206807462
21.579997790619500129931087321029748929
21.668878137162803686783593138077506247
21.758097871845947902713444862211011815
21.847488594115273279626510165604165624
21.936868015875222923424606766653303421
22.026050937824070568185477152806973998
22.114861818642970326226963303917754543
22.203146731062611230838908459563126821
22.290782468482778004771088324207642675
22.377681473690371854716475055407746030
22.463792390558617042727733939070605872
22.549096821881509251495327368403004956
22.633603510579041208301047456656562667
22.717341460007739395784768978562200196
22.800353410327567266234681782822455622
22.882690635972481921170186053703955094
22.964409678946985103398768562208491713
23.045571122214063344641740086530949646
23.126240100983113128919212776320602379
23.206487959262845027817766244300026467
23.286394362704103319344234184582751574
23.366049153540159339079078074080963882
23.445553339724541154603133381953237001
23.525018800211640259748377004692037012
23.604566539818765283551915545418069313
23.684323504967294981147778032715470143
23.764418181248220980135518337585689290
23.844975385893030189111908114686141890
23.926110763300451347678276662834419788
24.007925565536633705064508453556895288
24.090502240071614925783318651184173815
24.173901240412969398166372231563466372
24.258159240334177949593336967009547513
24.343288656293816956447549469444772845
24.429278175697674603235119424097196576
24.516093787999638527194965366959351451
24.603679835544446198906328143049104151
24.691959752438422102218674003730036646
24.780836507092412203303110045798652442
24.870193045025244275063278691263945970
24.959893284652451279512655358197478537
25.049784249900404512579790494072088996
25.139699743899712750972346889847118449
25.229465595267021918468773924844590777
25.318906070959037900010575697982615473
25.407850748138271775852219947328637116
25.496141012504887689044104954694798781
25.583635503086918166451618044979822980
25.670214082563880088897020190647055773
25.755780271328367723051232654950356742
25.840262315262582791999630848679972776
25.923613204060316212890047591015030840
26.005809956769679173883291507777539165
26.086852424057188309649790037666754156
26.166761734941798078444836050675716469
26.245578416663197421985153081674731118
26.323360164237441241621911968213109946
26.400179245412249653807056920474827462
26.476119539817980732113308874408874704
26.551273266830450630850174068617705515
26.625737517054585540929662936116523712
26.699610745193795035445929618018045240
26.772989419691999994169909688116352252
26.845965027406512986007856934448922911
26.918621626396311657183065074317393000
26.991034094350853179359410074789847283
27.063267162064010021049212395859966017
27.135375242972246264762982612001518786
27.207402984238749053937613677821507539
27.279386388955483182217780560787720121
27.351354286735299751716282774526830356
27.423329897748012617618672466956901793
27.495332262858860489671222961289391570
27.567377327258072535388779853012664507
27.639478570452533603913414124807613016
27.711647166321919966557772802256111447
27.783891755036934266088083664532014157
27.856217996960045032477496250645974765
27.928628108983782156270185456202117888
28.001120594822169565770940519106413945
28.073690330641577153859632783344797482
28.146329088316540181166000821989683918
28.219026478065542333018391559450481867
28.291771208327424147029324833175758514
28.364552491915711434707898174957939569
28.437361407826485884824009055822770827
28.510192012346871604162813831786429797
28.583042060424759682106597209248137887
28.655913261761570396900446224418567016
28.728811065653686490199953078226855133
28.801744028867982081458535596740386501
28.874722873796621454071562952259694800
28.947759381799545734717934822018724242
29.020865264132506223760385305006243224
29.094051129385183406385943711514491752
29.167325641674407937583476768187667081
29.240694953304213330925114244463423436
29.314162451433838794522691584866182814
29.387728781257107831298299684303472767
29.461392086938401634510433319241151185
29.535148439192936748851367786034504867
29.608992421603611333318557587678344422
29.682917782227612679041876188512770333
29.756918037205708453465682537837905827
29.830986979454610687422798865369547913
29.905119102817860057875542703512513119
29.979309919555263678501255823134166801
30.053556128101804960929884452916671332
30.127855631381338267862684750357644165
30.202207453662432384326697469649875675
30.276611571688612607228689462147469873
30.351068670185949176347613504903714063
30.425579938035987720022399433104182523
30.500146983976723090513744765309692925
30.574771714928769260894482934827813036
30.649455917342417551552773708346119790
30.724200688552203876278318965160020613
30.799006298687526345927078014998788729
30.873872738562044931356517828227930370
30.948800328721589101692635345450975460
31.023789568746500756673813759227882794
31.098840364114716609906885824153673537
31.173951643758774173719616695983316326
31.249121917697643981513461779865525404
31.324350117913713876604235076571777133
31.399635759597733362363822369884821362
31.474978405287073678676523565040544679
31.550377217825524201783454131638046492
31.625831081081321913171590680874901123
31.701338987160786391195668529630148245
31.776900245422792808155706731027366241
31.852514462949090951930117161414496998
31.928181456096284113754249798164347448
32.003901132478890589334906145826055517
32.079673320524965868951135719769064113
32.155497659148384785399333562068276328
32.231373628449674417971324217321660970
32.307300603483901064635901790454731450
32.383277774926265802501646833312918846
32.459303966876601530812263316107440809
32.535377517953342806952710848254230622
32.611496286846155413667479375559197161
32.687657706565341333571118682184648375
32.763858841277195411991705366461260683
32.840096469767153561041199603056846151
32.916367220003731082891816359868332292
32.992667729827347970720841506795761985
33.068994816963508933272737820156454021
33.145345653293978629179085402911016092
33.221717925073732828978639825817527639
33.298109942147857630719180580799010346
33.374520692199021753779539837192822895
33.450949846458967979197846975210551196
33.527397710365064781866454181342898548
33.603865095603342607155943566452623545
33.680353124363462150641098029361065803
33.756862997346932872988586345799792759
33.833395758607742551722996526860503264
33.909952064680042645462425155188017025
33.986531983237667003932919663156609119
34.063134852992377716252970011169631436
34.139759227778928281050398933301224041
34.216402909487791398120475422607165072
34.293063062295737984183280152270192706
34.369736400029485130175057944071216781
34.446419420556832981792914022135424738
34.523108653562621043387030309839349015
34.599800887267626679537607638753553558
35.046187296277152376136257950609540545
35.123408027820546872167780943699966605
35.200607248511713867248475696197897164
35.277785468210980849126782605043901493
35.354943277485811100854762872544115747
35.432081327261860303474910448793278329
35.509200318295025317965555818871860253
35.586300999870058556105219989958711797
35.663384172924319095083853182245137083
35.740450690933846239667445933026570807
35.817501452579769799121244608811871078
35.894537381340944037844400965594210182
35.971559390099768323090355286727558727
36.048568332616075519301586621988253822
36.125564947437367249116559598319404647
36.202549802542501388225785839693772708
36.279523248706460321039210558950393067
36.356485389894257962674731335571718215
36.433436075983909519750771465392912284
36.510374919847351260447107882008465079
36.587301336837225629461928972373156711
36.664214601499461424406982875267742396
36.741113913776304805050082459575416160
36.817998466057055630929622762834667207
36.894867502664715479292796660625593987
36.971720365739660456775066655600597247
37.048556523585672846187286960110565990
37.125375580548711700116648279862226025
37.202177270352747582255294295530385123
37.278961437462439649569204966981106877
37.355728011790372339614697472273883496
37.432476982089253733793032239354515697
37.509208372217532351404887297097112430
37.585922223258544172550869838697997364
37.662618582493907845794687597031006981
37.739297498148036198920017056378004851
37.815959017954062159801566930554849755
37.892603188481471595774710278441823480
37.969230052734429620016629565201357991
38.045839644359920474373749459186867078
38.122431977962569731494836742839460515
38.199007036658600602762100486277278712
38.275564759386814857397719252648346507
38.352105031007837588431555759314760750
38.428627678352583366096030167645133630
38.505132474610748096373700551858598655
38.581619153512882350463238260065627036
38.658087432923056503921645546333138617
38.734537045587526380495290376201381574
38.810967773052400997549465393975039676
38.887379478502054097417599054460208302
38.963772133494731805758513876121711229
39.040145835104912070347271435933836205
39.116500810234272351260445730882730072
39.192837406691329870209390520889671183
39.269156072097286895678541352165305693
39.345457323705057277910477831244382573
39.421741713258819104869060087887421415
39.498009791762721440175282128763980880
39.574262078512444429770058807727628345
39.650499037497581801727104777111128560
39.726721063030443427217782535925155378
39.802928474626451829764663589938833417
39.879121519556321066856959173245883986
39.955300380104117975562369514699316652
40.044329871194665982701121865436670732
40.120584613856571944124903695453942838
40.196821773104291674906614964997824637
40.273041394409590917414057943718831122
40.349243523027510181180377130346168670
40.425428203997908004504400533293724463
40.501595482146866978981433094829230268
40.577745402088252465299278936370978860
40.653878008225138300859842405334780314
40.729993344751263288835039445894546501
40.806091455652613541159983922192188575
40.882172384708789485634190458088964638
40.958236175494562931393170579941293683
41.034282871381263233367258013570417514
41.110312515538242417653399493487289506
41.186325150934249911293986556589124829
41.262320820338787700569254598422895726
41.338299566323390856660587980538469044
41.414261431263026250477335119760219675
41.490206457337253706058269196088452668
41.566134686531524449354878645911918476
41.642046160638421486165053914802006910
41.717940921258905893341188948925044317
41.793819009803548096079783053303118047
41.869680467493753863779921863884248844
41.945525335363051219595464039018906321
42.021353654258277350513243268737553343
42.097165464840877971584895771080423283
42.172960807588117910832703562534144834
42.248739722794381044296792672713600960
42.324502250572305839560372391195068658
42.400248430854089489964354311885921777
42.475978303392654937644046246182228268
42.551691907762851074528592517172791607
42.627389283362613212696758298321806565
42.703070469414168267581794114133206460
42.778735504965080321196046110087773885
42.854384428889481469798594903322132927
42.930017279889114351107259819752885414
43.005634096494456540077656427012621784
43.081234917065800024454672359268809454
43.156819779794350580225101698917346308
43.232388722703261116445955783562213112
43.307941783648725847778407525523333581
43.383479000321023656356796130152491894
43.459000410245585341236718325619310052
43.534506050784020676670457732622598464
43.609995959135134049914129702740143635
43.685470172336008099244402162801185296
43.760928727262993482258247545246207431
43.836371660632749313204039685064687391
43.911799009003214545212235152328450017
43.987210808774644909445517193360854818
44.062607096190582089124820467115105039
44.137987907338847420948833233160977804
44.213353278152500843653225283310885094
44.288703244410834131286400015609710321
44.364037841740243265510286423361194044
44.439357105615330495465159908622427173
44.514661071359685626230769310939920213
44.589949774146948280142124439418320984
44.665223249001655017498576062008924468
44.740481530800205203031930767487543931
44.815724654271708772908675798483694697
44.890952653998932253218288140880746877
44.966165564419194391359012264907279425
45.041363419825210154987086237806502985
45.116546254366011744303380400432185737
45.191714102047759466206459400286890783
45.266866996734685561120199084561490648
45.342004972149866883117524059039482473
45.417128061876155626283150806592036681
45.492236299356976828342009207760965180
45.567329717897210202775695287809824265
45.642408350664037704441424578869366096
45.717472230687718694984746698174982720
45.792521390862510406346829564366908564
45.867555863947438785834861318493456646
45.942575682567142642319646516462435005
46.017580879212688267680752838469115885
46.092571486242325780278615507099108311
46.167547535882372353284364820275292040
46.242509060227907695943865464898132235
46.317456091243561634533805681873785256
46.392388660764330034434867646601897013
46.467306800496248575861129120523090945
46.542210542017198251252821807294446521
46.617099916777574854263423537796029170
46.691974956101098944228890765048400932
46.766835691185448746210069059564142176
46.841682153103062298371458112875042619
46.916514372801848887510968001340066640
46.991332381105879339984443759483251184
47.066136208716147111854369067431534729
47.140925886211297507015845921348709821
47.215701444048343835092468905109772265
47.290462912563364932101923337440179244
47.365210321972288287790862649210467308
47.439943702371545147982697458896815409
47.514663083738763377641769516662880613
47.589368495933506475696748349164543470
47.664059968697875812741720146315980194
47.738737531657267806042813703289439440
47.813401214320944218023697608298709001
47.888051046082731950593677558649684653
47.962687056221698579088177393911083745
""",
    """0.14215985117875442730416864709673056811
0.73621727118177921567085311136193049130
1.0809611428033198512523461392008428244
1.4594775593287913418628012024077239769
1.5460082844410975593874947806965919746
1.7853713637640866051687167627954333563
2.2485453572873870998975239297295132336
2.7705881882175175513658447911835707621
3.2383977007248968432962935551574515071
3.4740426284103344276394361219723095037
3.8842744925512395904415536782102617442
3.9920703420855683844265235895851261087
4.2906412762041539582776071561360429384
4.6847654326185632169895993525978680618
4.9970037766070189536792150860019048725
5.3607921889286333289388501324297464130
5.4872515428024211067164897469887252182
5.5872286480301185053111376828083682041
5.9958956473188669497932157511334218660
6.4565796439066799793735674928991171429
6.8611746394744109460581583656229641707
7.1800728132591580512680770120539773368
7.1800728147154832293030469227542229110
7.6158867515925271448172846018692136180
8.0200610444152060392141770203716990645
8.2874491660331194935502006945790580343
8.2925484165618080073827618236453596253
8.7784805034381041401353888265667477961
8.9815377480021810161883534224596577903
9.1260310536939239947020617904330628782
9.6384568503409639630295547029544975952
9.9881364647840957295958442034950593770
10.049239139768024027649517825121539815
10.688758868556400363467297201711891789
10.832980272022688564042445900872743861
10.858098475997341555024598055009317148
11.226544132064360582517575632398816500
11.829340067190768275804497165324952303
11.832146305127402682985448242302599797
11.892790874931120036553157868086443595
11.915122338468745653897444845192665250
12.523168828591707053701584300982636683
13.328643117731785851474573364829760949
13.370325204038506120845393536281328630
13.418817365186859330980026694614086006
13.567662545602796525045814389656139361
14.069827465913980939717567816351775972
14.373560271802486384089893006918899605
14.599576442136368959953549191962669931
14.874453151147701297399792746438530647
14.924790801424181429917318958297138985
15.593429478783927847921457887822732240
16.018560420968864366716931559752286689
16.040909840127945417510010276519606412
16.346706920382198247427864925497583217
16.458368480074360975508358953067657884
16.736401994453699703386834356715257930
16.992031063270159068010108241110201006
17.296897645086393929300190514226123597
17.593047019043211385775177047370619232
17.894867348940636061724656390820165923
18.166286559962143236239263382489085534
18.432377825708793853179429739104708702
18.670514976665648368453968017552906838
18.913653951586076508991124174727652825
19.140948013813576191071461401945046635
19.399850222281896293318552745277613511
19.642108000897947153330262471492410444
19.885754268609275753751750166349287744
20.139447520508396185221907638975004782
20.413734232429575035637559937869351684
20.707155868820262084017434671144458244
21.008458533241041627925079386240690953
21.306623349208214080148867130972401252
21.618950452879149925518518628620747695
21.916716212756865767001686038032214090
22.186578353430314010807133635164554200
22.484539683455297593225429776310045520
22.726678508533110275568753593396626464
22.962886928271841117485287075519626475
23.193265698231730676924004206289725800
23.456163312692104375085710692794595891
23.719684604191031214826421344929794381
23.991880324903640026333381818803504029
24.274079613416301072050566349123493184
24.564338863414070728908416587865814540
24.860406124643487578821525455316762008
25.159530159464542561729830397577217539
25.456489393516508948870446110464069566
25.744909199372626376427987787316158235
26.019974837588048667707397694243801503
26.279927855302437483321323377413556539
26.526148050014410943534202979569508414
26.762132596543841754457031182219212951
26.991662773658884480967760255622429584
27.218566010086739614889402148499931382
27.444398852353612331033853396116737134
27.666293140515636997215245377840429721
27.895905267726301185606294890980527098
28.133079760047575959973079149996652790
28.364339819721043575762795830278731529
28.603622563708016799760793854470699187
28.841351860305464986705705573439819212
29.080453820757091883634265299984010028
29.319782467599323943551429843102406275
29.560054124699446264351666215246456213
29.800193525259100217028767222078946433
30.039927343001965572331298956344526592
30.279069935850848566525066378662198330
30.517594636588453351079682763595759296
30.755684998490933033063673592249552981
30.993829650400706381508058868108371447
31.231836581170233643722383379626948457
31.471043618641406189961853888219800320
31.711121688368992755144830767620887247
31.952984492933524505411627327099815216
32.196393668140250544510780837473958701
32.441329750986274730367191913913726310
32.687617705051808870824294888225676840
32.935078799649778934982347347988127200
33.183146092145494927467806668842645963
33.431892146584170973153774231067558053
33.680251477861836047220319684204098903
33.929469556880944562957696814847272358
34.176992636700387844400800378481133669
34.426081959335202630106913649215927563
35.064312038117694459918375878965176499
35.314629580232801350507049661599676836
35.564790104086566680989571463604288799
35.815103458591416003218134103504892761
36.065477821916945958061528094967950013
36.316066933557000506778450837645859043
36.566884523551323243874496001036501167
36.817851135665797182812621229274432847
37.068856551968053550387733497302820259
37.319832467777596086149542135038598851
37.570756460862926929472334328295244039
37.821625250620177125737785031171127178
38.072437945426433140885045042410477350
38.323188957843665078561614791674583540
38.573856214958246590525063440241837200
38.824399212476740254768509968609049572
39.074789888593706900286904728189192973
39.325045819298309875208037267137905501
39.575237531498649378180014188010293526
39.825432418107815590369982560394945480
40.140420860900901738223802052470889221
40.391706484285620102175818166126473515
40.642867156912076360737293669046182354
40.893903835280625517720479238220953472
41.144817462321710979531333344865026177
41.395608967519857690575742770748762105
41.646279267279720612030988871934760007
41.896829265228713728914233311383501841
42.147259852269977091266321897491909792
42.397571907059133712068419436730190333
42.647766296000646092020139829532691191
42.897843873734730161450457460252456732
43.147805483249301418701619575655602964
43.397651956178719753473882989162095211
43.647384112973908816199983897533736714
43.897002763150273356802946172956566187
44.146508705374391347834759002134681197
44.395902727939119450742081194098623455
44.645185608668080559632326057678620278
44.894358115426274632093644525914751279
45.143421006076115290994988256691843632
45.392375028761079263261835324726628265
45.641220922039851338690452561403510702
45.889959415080224064750734831259432098
46.138591227837745638656496430234410785
46.387117071262912746691207951028962380
46.635537647403199276257596709401694066
46.883853649614235479861503514724907889
47.132065762663001729846623546332663463
47.380174662890755573646003574507767488
47.628181018428970959829233155635877934
47.876085489231067413448319232445618654
""",
    """0.24393637448206098008323317639159387921
0.89488474827996953675188768593806511123
1.1627211394624914549164347279447597838
1.4939807932161629397508232065218045808
1.9215725546270595691215088064651328675
2.2033348751641668846207433797241918242
2.5286217751249592868689627745280884296
2.9555891115847754221558860622677966148
3.0871141876518020641823305914031541259
3.2019376221431838708050427587240584615
3.7426308513271346959797897809426145504
4.1600290731453738652154115131806673142
4.3062700096055670367915459513233953567
4.8823128581631741278520235814295214963
5.1112341821829825159225003880974266358
5.2647937477630659614509992898926631062
5.5584188041497787263806890782009450201
5.7104958704864767768257696094643070412
5.8470101806156569219135527383864262100
6.4452213647963327254701001994805269765
6.4461575862558755652199808256352426705
6.7948860070067878376933681267067144569
6.9519972728888471730479461530855406180
7.3977043206861677305424568436290251708
7.8277944432321834303453725187293007407
8.1125136456272708767596356284160155365
8.3851111533924873676982874878917520095
8.7534417346257108352016835328542464860
9.2446425614495847023676213084983227135
9.3386070731010991610785092979634579750
9.6594798085993745869547343430369707398
10.093369334830156949604062408836126606
10.101965048429472082265191484359518466
10.784872853434845497974277840987473312
10.790590409747078697517492413318216398
11.049989447475569303815534872473426249
11.062168203331414564099521818351498155
11.699602993861791071100271647669457769
12.131154760470009615285708013959030024
12.180652080217050343152912875550850707
12.266322667860780158898253638582775241
12.797263632616161022472324033470475575
13.154917957064644578548061011700677851
13.285663977894323907686265375964706936
13.464726877933153868204251728259253763
13.719406710392970859852122502854896935
13.894521015033058802847847707203879715
14.174345991130979101554188868755016270
14.439954893546345020506288774594111140
14.621970957146375147741867689642435750
15.155160977541859871775443212676234083
15.658969434863108908197939688087996011
15.920660784156113957625493265991737379
16.046251289277965447275413476180636711
16.107764724506386083466441390771012108
16.245552853205715085777896574381291134
16.415829580085110470243104006401776541
16.716679000378782703294401519437146434
17.264153629696269060085900269543078494
17.635624612025196226093423286169761770
18.007672151115451315269686418992171821
18.292546084327237865461836681108140379
18.524484849258340972110045757889552442
18.726963999999228798516681401271133525
18.939423716292725897999253985039121092
19.163747181333829080320939518396406851
19.412562961597273654591514872136216033
19.671335132185431653475960825557403436
19.943884089742944628902247106462965837
20.217608712007186477296105711682774212
20.532144317454020353280124910874578595
20.841593965904922568934533378603833091
21.131553155320025700531569648799724134
21.416417394563768620783515888707939495
21.690834149562245955249193698596601254
21.962208251265933528620343506101568407
22.223469549780509568206140311072230861
22.475215423685716712154419563401095421
22.713067763162280751230742932475590266
22.952362485262687923831533202723867816
23.187481823817695154418659073015868133
23.427942049044916077840758439637286719
23.683077027828488169443142805612469892
23.949777318253035336917225919676824518
24.233399644238062115783229902716394368
24.529890670073737783869896585848715560
24.834068482236979287769082654360021133
25.140768335385563511729407261996442491
25.443944797996977708750301828236883989
25.737078918254771115708881627083461240
26.015201479542201020859981019591604425
26.276346074785155608564639261273174661
26.521077515857365550478249197910738691
26.754621180710253387199839017132966074
26.981057792801719309382625456510933938
27.203111581557415724811418865585922411
27.427079157692657110217844071121768284
27.652099139879168404510856618599383063
27.879476582216758969999881761010754092
28.110619721881234208226089281748745422
28.344053657878530186922415135502260299
28.579662134160074755193078117111047049
28.816359630053296363765369725971983283
29.055294506684798861591906283577286992
29.295023241434041128857592610569337233
29.536848541069544532200697166853489515
29.778888035215273104603164351349582281
30.018520085012825491138050681275639195
30.257683973864764274996001711972256109
30.495385719111138454195467655197498128
30.732180001065038740832225103671005191
30.968689073327627652473217933971170306
31.205546334043138702272198968788690083
31.443697230012634242771857834321981179
31.683434728407559306537095964060895914
31.925265010080513946725607103300722933
32.169150153172079752015330347339255143
32.414901358464252178688587229550009464
32.662095100531610644954821531405407166
32.910068819283131044209271096581105104
33.159064776794416333916280083166439873
33.407627166182228071111929354264537749
33.655900897719673019910105208885679637
33.903879674617486764319611726046809175
34.151796568289789805965447133124310827
34.399695466688639437590268333572482667
35.090609527643986206084974758805795044
35.342009620243432477874275469402182840
35.593445776667483456500008998692359737
35.844658547523998858608894103737181207
36.096131992837550374642348963459389826
36.347771880721809050500147913808953784
36.599552641809409359874942131238725528
36.851463409541844641211059110056464017
37.103355604325819346759020704951585758
37.355172034599123484227033001279960756
37.606890822924947796955672562467981904
37.858510431654516213671401637318002776
38.110031425524249609780632762924811517
38.361449995797648853543621010350711297
38.612746796239659818939901888348560358
38.863886573657759624145814002192214424
39.114815602153171206921874087374056914
39.365620844413420408537495854821889827
39.616257061575604926510549339019994852
39.866832599017749444994249093376449256
40.140422660373439477468495056317564752
40.391708504142166525539188327308515758
40.642869216173343755684502212377163328
40.893905905370544838727507693836562095
41.144819498793421422978411277759642517
41.395610954229534126473149548202040765
41.646281163971748110020266249569376413
41.896831090016267880628828002966985717
42.147261584676068011788019699562181335
42.397573571697561082636712925455929914
42.647767940505778728041544644360336334
42.897845519670463705850644296877812159
43.147807168110789511160842349320167858
43.397653709407437270671418111560699203
43.647385955826040744053802049869774481
43.897004705876080429401617795029215491
44.146510741047243781782531825899683105
44.395904843782656416337897347671874943
44.645187779991142993452396349692328418
44.894360317630059845654604923120491804
45.143423217021953743147721424873187597
45.392377231199467435396116537344075732
45.641223113355581780413132936318237665
45.889961577748646199318000543871668742
46.138593377313707466912648963426376200
46.387119221722016013125546013064985727
46.635539805091028499161596044941325068
46.883855836502291798605151623637551166
47.132067985347954017864763001415840644
47.380176933468223748661492073077555857
47.628183347078766475713803790843715180
47.876087906922411308933725040211767135
""",
)

# Interval observations in the same order.
OBS = [
    [
        "[48.3541494839071895295740498562848477132213736345082872130911 +/- 1.44e-14]",
        "[20.6372124503319220200303512339794605153950484762450837163510 +/- 1.67e-14]",
        "[-1.48452015064573113058636460056976601400195676612619012883011 +/- 1.78e-14]",
        "[-1.88045915692171937638514495981503557958994371308852437213978 +/- 2.13e-14]",
        "[-0.685141811039784118574511259280848429548868297675000780808943 +/- 2.82e-14]",
        "[0.179903115496202622869982237606393583531666816603115469194609 +/- 3.63e-14]",
        "[-0.620591575434523714962784452648711490076869534296137682030707 +/- 5.34e-14]",
        "[-1.37851942421103243372691460809776927833876735375505013005148 +/- 1.05e-13]",
        "[0.566008829418659715508606264502589670388107723049507654246889 +/- 2.27e-13]",
        "[5.28345964336916228395852134472712615425177207297122594743695 +/- 2.75e-13]",
        "[7.18370031415260640037051663330865105367656629432339129492954 +/- 3.01e-13]",
        "[3.36004924936080853165275352264765260663843678249988051128030 +/- 3.25e-13]",
        "[0.843409359028904965209465458963307885384854014417439245424528 +/- 5.49e-13]",
        "[0.597875271283473070500407599250824920725992587155697583579095 +/- 1.01e-12]",
        "[-2.63138988443575307141767883020444524508523628259619036834634 +/- 1.48e-12]",
        "[-6.15376610490839704985296342080622267557072308590018568892068 +/- 2.11e-12]",
        "[-3.04801230254178723646265576625283074749676415633124918613088 +/- 3.17e-12]",
        "[1.83769668510946764908904635122705781711052131776739119054409 +/- 4.90e-12]",
        "[1.87557591004385653941513351363419558615674858248266735610221 +/- 7.87e-12]",
        "[-4.94746934040356959364535981240026436024056177468945237555146 +/- 1.29e-11]",
        "[-7.16630456045227299891574726376338380194812092378763289172113 +/- 2.05e-11]",
        "[-3.99683428991926450033527106994091732818179258153206529360105 +/- 3.19e-11]",
        "[-1.42354039706354058777410678963753508408539915242066932735317 +/- 4.96e-11]",
        "[0.227644123650854567265028864288704519123049202635485127809448 +/- 7.76e-11]",
        "[3.66809347315120104494810923009002671270454708527031757677695 +/- 1.23e-10]",
        "[3.69174570719012870146980303115202287565540277618535851242476 +/- 1.96e-10]",
        "[2.43028273409389048101959647399002446258247314369459388207820 +/- 3.15e-10]",
        "[4.98286375492154971326728417121403308679180212681091210452696 +/- 5.04e-10]",
        "[8.21022472986849700932199722262693649994790902849042371372864 +/- 8.07e-10]",
        "[2.43575501343552876559573381535707493776557505087492447548711 +/- 1.29e-9]",
        "[-2.08214672514074007904317877726064129033060603616035151440361 +/- 2.06e-9]",
        "[-1.47178073290343471468218872801610533135290697369604502536872 +/- 3.28e-9]",
        "[-4.68850103655081362601967635160426547124936667761430909395549 +/- 5.24e-9]",
        "[-2.09760619395345666970406503496971758106198573781099142933285 +/- 8.38e-9]",
        "[1.13126477286589883297275858005139433575304752142354543457488 +/- 1.35e-8]",
        "[-2.16096049306356249766073040284718514723112158961960783580346 +/- 2.15e-8]",
        "[-1.65542539584924305074541182504105463579276652916971476931842 +/- 3.45e-8]",
        "[2.88616853361163590986785192514815221469701459828953442783262 +/- 5.53e-8]",
        "[-0.778194262125176740842033616069652145259193153690704040053021 +/- 8.89e-8]",
        "[28.2825393749413161831995014742523847408380175982487618997995 +/- 9.11e-16]",
        "[29.2076005418202147002917862085393902658389619615036136315373 +/- 1.88e-11]",
        "[30.7957095403560509830295703527826071971734430064682292637427 +/- 1.88e-11]",
        "[32.2082857084081019269038453689585624488266777226227748869932 +/- 1.88e-11]",
        "[33.4934923462215869704645627532024312077863667554670279985810 +/- 1.88e-11]",
        "[34.4685460272757251990163266180516662601787638704216066993073 +/- 1.88e-11]",
        "[35.2822021975489085890120154137401336067227590436149098144258 +/- 1.88e-11]",
        "[36.6785629189192307967182962594819940821329070690596762040522 +/- 1.88e-11]",
        "[37.8164372960978066154658408580007234133877914910434188811391 +/- 1.88e-11]",
        "[38.9009094316148092202261607351629042496744312268001331641548 +/- 1.88e-11]",
        "[32.6626538175445548019976848989332451709729907580301056558048 +/- 1.43e-7]",
        "[33.3723050516466715628055496059467162898548818298783357581407 +/- 1.43e-7]",
        "[33.9419126776941266007264586171593696659337062707107974099683 +/- 1.43e-7]",
        "[34.3688489856472263738793092823635139201656124987678882566151 +/- 1.43e-7]",
        "[34.6867476724656092044291364361649666946566288376330161747689 +/- 1.43e-7]",
        "[27.4725613581133822426637360451411115685822091805826719390252 +/- 1.09e-11]",
        "[28.1490571552895327059919293925511339859400689729893543280742 +/- 1.09e-11]",
        "[29.3761741253557021420196837653282365643251561359363278584824 +/- 1.09e-11]",
        "[35.1322043732501816037167357778619316524705211927119591362797 +/- 1.43e-7]",
        "[28.3212769248442105426967978693930425147627036695044224833663 +/- 9.11e-16]",
        "[35.6493639312522838056214294209156034451220265136170264810553 +/- 1.43e-7]",
        "[26.3339025803830813262076591632124683277716016442163832306764 +/- 1.08e-31]",
        "[26.3368573253288208537845678332782662148427866851604657423795 +/- 1.08e-31]",
        "[26.3398812496721139572891063392005152202001193303540633626022 +/- 1.08e-31]",
        "[26.3429743787807389589666022767569535978159377634410896045523 +/- 1.08e-31]",
        "[26.3461367323809672799603834388339344319322321203997304323968 +/- 1.08e-31]",
        "[26.3493683242279268870490512227121533295346824323038266291824 +/- 1.08e-31]",
        "[26.3526691617778105847434918851735165314234398373249695598014 +/- 1.08e-31]",
        "[26.3560392458624749219415226918651647209420190734681966420760 +/- 1.08e-31]",
        "[26.3594785703669792517716809232446705376606702195922270791011 +/- 1.09e-31]",
        "[26.3629871219106174238581053426960325412364072187728358809575 +/- 1.10e-31]",
        "[26.3665648795319966680065144563486868388179049433040391577502 +/- 1.12e-31]",
        "[26.3702118143787194166198049867280428981185849164022351992569 +/- 1.17e-31]",
    ],
    [
        "[18.0189768568277653630612634796175972153302429226221423800321 +/- 1.01e-14]",
        "[8.74174039846818437701048646401437826804765260318848042028778 +/- 1.01e-14]",
        "[1.45667954916318860521482470422387788966226942096609648893910 +/- 1.01e-14]",
        "[0.305292828766240774348834892037473847017850353491004821972490 +/- 1.01e-14]",
        "[-1.40582096444760154299595343519974015008178705176938976035811 +/- 1.01e-14]",
        "[-1.74550636497186500048849764284030956874168953495421463410429 +/- 1.01e-14]",
        "[0.410578911959564788017866593953657522587677707524726845444644 +/- 1.01e-14]",
        "[3.02154992112467972120150657964331189290103229993820301253392 +/- 1.01e-14]",
        "[3.04620825123073346277198260982396935508878282353071229645023 +/- 1.01e-14]",
        "[3.31152721509784495825357365723834309102768416196937928644033 +/- 1.01e-14]",
        "[2.02763025644389528112219712275100318457220826274445300435016 +/- 1.01e-14]",
        "[0.941027284526186663916905071260417718266695933454866311421261 +/- 1.01e-14]",
        "[0.906491241015977507509530142463520822032098248145922347336094 +/- 1.01e-14]",
        "[1.17621877204712046248900141811881262279185430567163397431144 +/- 1.01e-14]",
        "[2.39091721678726988307789763722328718627986702632771817455321 +/- 1.01e-14]",
        "[4.51422907165276977299915126248041275040660733821619666527890 +/- 1.01e-14]",
        "[5.49014343646582121048149658145893110356733883229149959880910 +/- 1.01e-14]",
        "[3.36807238975351199618335076171647543831400112991723249921409 +/- 1.01e-14]",
        "[3.20252276688215351127156702666782977256667721694635904120824 +/- 1.01e-14]",
        "[1.31815141120749672671286980273510805284689450995953180450016 +/- 1.01e-14]",
        "[-2.00502763426228734382727692481188945255222713573846659685405 +/- 1.01e-14]",
        "[-0.866355487488877153744031139239125157973541670310765222988133 +/- 1.01e-14]",
        "[3.13083079567323174915947373200173411449226859737644344976522 +/- 1.01e-14]",
        "[4.26343514776960486541141375609451081961877012263876871181117 +/- 1.01e-14]",
        "[-0.203292289089437498539217581570045135975837721181199665600933 +/- 1.01e-14]",
        "[10.0301989308001710355622525931171103614844644237578324672902 +/- 1.83e-16]",
        "[10.0628650578471657483289317837323154849801445220681446305972 +/- 3.76e-12]",
        "[10.3733741481838391973657607937942753785865679538570373581384 +/- 3.76e-12]",
        "[10.6971795874255914953503262784997452337951893676316333150875 +/- 3.76e-12]",
        "[10.9760151071359811080601491177681734315739976478216590578428 +/- 3.76e-12]",
        "[11.1811702284842628312696059082107831750483997454390454297710 +/- 3.76e-12]",
        "[11.3273249111237970407171194588041785660469882973292694555846 +/- 3.76e-12]",
        "[11.5931365886153759260246455286338868491408738816956879880922 +/- 3.76e-12]",
        "[11.7781923700080515991657602749214774471025747060997027839607 +/- 3.76e-12]",
        "[11.9841572186198383836520660304620492103685505281529860549715 +/- 3.76e-12]",
        "[10.7371664211470413368672173618561592979801776704351583472984 +/- 2.85e-8]",
        "[11.0014174885496972045545017496969843582371986024761572152307 +/- 2.85e-8]",
        "[11.0747243695573821807352647970771153438459991424906683216328 +/- 2.85e-8]",
        "[11.1202599905550887118978511632514511932685848988719837867254 +/- 2.85e-8]",
        "[11.3796257863092488850486247603498911036127897035829851913100 +/- 2.85e-8]",
        "[9.91678059357955284432159566080706291950552911102638287520542 +/- 2.17e-12]",
        "[9.92351699134562515811634577354738878059499659877078531348395 +/- 2.17e-12]",
        "[9.96713885533121604877058753531218227552677388461249094330624 +/- 2.17e-12]",
        "[11.3586138061437751042467067195974381854313751315138609519583 +/- 2.85e-8]",
        "[10.0315382344303350897202651053674018154690640592989204689613 +/- 1.83e-16]",
        "[11.2128267420380697213810077891294910631506234411062786066297 +/- 2.85e-8]",
        "[9.79205000617097780207955448471743274296816282791283685477450 +/- 2.08e-31]",
        "[9.79205668848591908278313846145078861171889613571905305755376 +/- 1.89e-31]",
        "[9.79206811767125182020251005030900808594871388986084113131714 +/- 1.89e-31]",
        "[9.79208452620545911745345873342130956946145398182917193659118 +/- 1.89e-31]",
        "[9.79210614373058317243258898695149596508193707180375089294164 +/- 1.87e-31]",
        "[9.79213319665794659981263075401181404995502857090636484717399 +/- 1.87e-31]",
        "[9.79216590777847223366033710064864106965820180109490342225314 +/- 1.88e-31]",
        "[9.79220449587813721621870380606405265048909393190084532522035 +/- 1.87e-31]",
        "[9.79224917535908123601153325231206085742374201519474070046337 +/- 1.88e-31]",
        "[9.79230015586687208443195318535481737846357828365856962181695 +/- 1.90e-31]",
        "[9.79235764192441431349663620562526853907098021642228541765828 +/- 1.95e-31]",
        "[9.79242183257296875864380050287588003667017656953246994596180 +/- 2.08e-31]",
    ],
    [
        "[17.4888475649572633848912625470113816751106901835471174764194 +/- 1.01e-14]",
        "[7.67518194872640668049417542037123873899188171290026916509101 +/- 1.01e-14]",
        "[-0.246261028876470851796944358054543615888360540622221384011755 +/- 1.01e-14]",
        "[-0.813646129965200917399800884375143943024235468514403994015254 +/- 1.01e-14]",
        "[0.460973104193192518814913534039389119807928063848361566621816 +/- 1.01e-14]",
        "[0.557278469980638457935199629925606271164852462304593174111070 +/- 1.01e-14]",
        "[-0.440504787560373358658144555477950495809442867459397425472555 +/- 1.01e-14]",
        "[0.478961162427631771381657714146012103947476943277519218946161 +/- 1.01e-14]",
        "[1.71479390113941503051570922618728919263012621991690889173641 +/- 1.01e-14]",
        "[2.45369623297994154874387305035639127699323328304712453258021 +/- 1.01e-14]",
        "[1.23788283130734203248930951869293971715402717117303214519333 +/- 1.01e-14]",
        "[2.62422878594294500639937040778997685341622220165587771677825 +/- 1.01e-14]",
        "[5.26613906265362013129119076528590811365312832525004923771377 +/- 1.01e-14]",
        "[2.87350519198572223140442507249168774326997424178199008663084 +/- 1.01e-14]",
        "[-0.636379522093987014433221187067261842073650292644604827619941 +/- 1.01e-14]",
        "[0.479483227565543976843595095095651650959670182825949659890008 +/- 1.01e-14]",
        "[1.31593085830152973113127251684627771279736756340579273127556 +/- 1.01e-14]",
        "[1.03272189532023063436556799171656902030070632151004443993161 +/- 1.01e-14]",
        "[-1.50106412980433045032433910939626840454423206182933336514862 +/- 1.01e-14]",
        "[-2.34744947456998046305756002374145619230146071183107733403050 +/- 1.01e-14]",
        "[0.740304929625222513268467575754731282905382210991985143579891 +/- 1.01e-14]",
        "[-1.27907920282253119121938359071856403811628676392504028401775 +/- 1.01e-14]",
        "[-5.06580568598930445961751007145304932745431312187145101643257 +/- 1.01e-14]",
        "[-2.55134047234944145827207012109029407634415324783757500921023 +/- 1.01e-14]",
        "[1.80300951882156645813225429857664277386759098209233874170217 +/- 1.01e-14]",
        "[9.80291957727287698122288920972064632674195925063804161070984 +/- 1.83e-16]",
        "[10.0678003227349447028040270396798043133777852045101898239118 +/- 3.76e-12]",
        "[10.5029312437808312946652215295524965804090347537908974014723 +/- 3.76e-12]",
        "[10.8475079462114757951583998538508964933848283736436084079896 +/- 3.76e-12]",
        "[10.7920662839851749412484664581932712470295014360935059068398 +/- 3.76e-12]",
        "[11.0572963723826643909251775640385977432071047533432362075187 +/- 3.76e-12]",
        "[11.3993314331142946483003256601862079757780531815803835546008 +/- 3.76e-12]",
        "[11.5904070716441626062636408013670485166803799032107175960279 +/- 3.76e-12]",
        "[11.7253747311725573468000513145232987316847808015818328758302 +/- 3.76e-12]",
        "[12.0176472372566011581262817895012701552302505933435820347336 +/- 3.76e-12]",
        "[10.7520885731169750239853798409821954210328377458394158502069 +/- 2.85e-8]",
        "[10.5082346518145060446551969445402752876875321840783697150743 +/- 2.85e-8]",
        "[10.6488461363668058371146723491706081595385164589751899965254 +/- 2.85e-8]",
        "[10.9886321690988593482762328673568810404557235202777225871396 +/- 2.85e-8]",
        "[11.2586353801550381651568964790546518041870433291067489824196 +/- 2.85e-8]",
        "[9.60596726520808451163711891592614903947250358703120928334639 +/- 2.17e-12]",
        "[9.80114136451308729281242126979214819862345152837188775960352 +/- 2.17e-12]",
        "[10.1568503510335535099859275956633406635044810070620370900337 +/- 2.17e-12]",
        "[11.4181896102025335623216726380138276732290188011795169360432 +/- 2.85e-8]",
        "[9.81369294581722172902623323691842973845894030023900696330716 +/- 1.83e-16]",
        "[11.6909672562769543251405012642530188199966196700862128858651 +/- 2.85e-8]",
        "[9.32037538475980436660335689353430537221572973248932041098620 +/- 2.83e-31]",
        "[9.32095511065347971405707686934724547069333021362676293022627 +/- 2.75e-31]",
        "[9.32155230635965628794764094117656542969876638902124404223749 +/- 2.75e-31]",
        "[9.32216718961707139736614594000200789224738432076528108983629 +/- 2.75e-31]",
        "[9.32279997655693712264766099471306596396858167441957158221352 +/- 2.75e-31]",
        "[9.32345088138199806917333344368145185573143202838119537092565 +/- 2.75e-31]",
        "[9.32412011604943162673560934267619028111433517476460593154348 +/- 2.75e-31]",
        "[9.32480788995809177415879435392919858222861659952014350995540 +/- 2.75e-31]",
        "[9.32551440964058815099880598593460600114254371869170981307904 +/- 2.76e-31]",
        "[9.32623987846068188778873285115071739018335415094211053438041 +/- 2.79e-31]",
        "[9.32698449631646856288566034729615659413168368376167956900991 +/- 2.86e-31]",
        "[9.32774845934980665903400576140612217484320114416941590749755 +/- 3.01e-31]",
    ],
]

if __name__ == "__main__":
    main()
