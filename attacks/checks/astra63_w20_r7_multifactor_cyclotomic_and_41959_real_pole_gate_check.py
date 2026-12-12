#!/usr/bin/env python3
"""Finite companion to the multifactor and real-pole report.
Run unoptimized with numpy, scipy and python-flint. No project imports.
"""

import argparse
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt, gcd
from pathlib import Path
import numpy as np
from flint import arb as A, acb as C, ctx, arb_mat
from scipy.linalg import toeplitz, svd, subspace_angles

if not __debug__:
    raise SystemExit("assertions required")
ctx.prec = 240
P = 41959
BASE = "beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b"
SUPPLEMENT = "aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e"


def poly(i, j):
    return [
        sum(
            (-1) ** k * comb(8, k) * comb(7, h) * (i + 4 + b - k) ** (7 - h)
            for b in (j, -j)
            for k in range(9)
            if i + 4 + b >= k
        )
        for h in range(8)
    ]


def power(c, j):
    if c == 0:
        return 10 * (-1) ** (j // 2) if j % 2 == 0 else 0
    if abs(c) == 1:
        return (-c) ** j * (10 if j % 3 == 0 else 1)
    if abs(c) == 2:
        return 10 * (c // 2) ** j
    return 10 * (-1 if c > 0 else 1) ** j if j % 5 == 0 else 0


def integer(z):
    t = z.floor().unique_fmpz()
    assert t is not None
    return int(t)


def ledger(base):
    assert sha256(base.read_bytes()).hexdigest() == BASE
    p, o, t, x, y = np.loadtxt(base, delimiter=",", dtype="i8").T
    c = np.where(y == 0, x, np.where(x == 0, y * 3, -y * 4))
    assert (p[o == 0].tolist(), c[p == 2].tolist()) == ([P], [4])
    assert np.array_equal(t, (abs(c) == 3).astype(int) - (abs(c) == 4))
    assert len(p) == 148933 and p[-1] == 1999993
    return p, o, c, x, y


def moments(p, c, path):
    tab = [[A(0) for _ in range(8)] for i in range(42)]
    data = path.read_bytes()
    assert sha256(data).hexdigest() == SUPPLEMENT
    num, *lines = data.splitlines()
    assert int(num) == 23143860 and len(lines) == 42
    for i, l in enumerate(lines):
        k, *vals = map(int, l.split())
        assert len(vals) == 8
        for j, val in enumerate(vals):
            g = A(val, 4400 * k) / (1 << 60)
            tab[i][j] = g
    extra = 0
    for u, v in [(P, None)] + [(int(u), int(v)) for u, v in zip(p[:5000], c[:5000], strict=True) if u < P]:
        j = 1 if u == P else 2
        while (n := u**j) <= 1320000000:
            b = 4 * (-1) ** j if u == P else power(v, j)
            j += 1
            if not b:
                continue
            z = 2 * A(n).log()
            i = integer(z)
            if i >= 42:
                continue
            g = A(u).log() * b / A(n).sqrt()
            extra += 1
            for h in range(8):
                tab[i][h] += g
                g *= z - i
    assert extra == 2484 and p[4999] > P and A(21).exp() < 1320000000
    # Archimedean part, independently by exact radial Legendre quadrature
    # on each spline half interval. Analytic error bounded in the report.
    arch = [[A(0) for h in range(8)] for i in range(64)]
    for k in range(28):
        z, w = A.legendre_p_root(28, k, weight=True)
        v = (1 + z) / 2
        for i in range(64):
            t = (v + i) / 2
            u = w / 4 * (-3 * t / 2).exp() / (1 - (-2 * t).exp())
            for h in range(8):
                arch[i][h] += u
                u *= v
    ans = []
    pi = A.pi()
    for j in range(39):
        t = [poly(i, j) for i in range(42)]
        a = t[0][0]
        assert t[0][1] == 0
        prime = sum(g * y for m, r in zip(tab, t, strict=True) for g, y in zip(m, r, strict=True))
        integral = sum(
            a * m[0] - sum(g * y for g, y in zip(m, t[i], strict=True)) if i < 42 else a * m[0]
            for i, m in enumerate(arch)
        )
        s = (
            2
            * ((3 * A(P).log() + 5 * ((A(3) / 4).digamma() - pi.log())) * a + 10 * integral - prime)
            / 5040
        )
        ans.append(s + A(0, "1e-14"))
    assert max(v.rad() for v in ans) < A("1e-5")
    return ans


# Last ten columns are translated Poisson identities, not moment budgets.
SHIFTS = (0, 2, 4, 6, 8, 10, 12, 16, 20, 25)


def poisson(p, c):
    cap = 2_000_000
    err = 5 * (A(cap).log() + A(1) / 2) / cap**2
    assert err < A("1.88e-11")
    ret = [(3 * A(P).log() + 5 * ((C(2, A(t) / 2)).digamma().real - A.pi().log())) for t in SHIFTS]
    # exponent s = 3 + it
    for l, h in zip(p, c, strict=True):
        l = int(l)
        k = 1
        while (n := l**k) <= cap:
            b = power(int(h), k) if l != P else 4 * (-1) ** k
            k += 1
            if b == 0:
                continue
            v = A(l).log() * b / n**3
            w = A(n).log()
            for j, t in enumerate(SHIFTS):
                ret[j] -= v * (t * w).cos()
    return [u + A(0, err) for u in ret]


def column(x, y):
    z = C(x, y) / 10**6
    t = ((z / 4).sinh() / (z / 4)) ** 8 if z != 0 else C(1)
    val = [(t * (j * z / 2).cosh()).real for j in range(39)]
    for j in SHIFTS:
        r = C(2.5, j)
        s = r.conjugate()
        val.append(((r / (r * r - z * z) + s / (s * s - z * z)) / 2).real)
    return val


def witness(obs, m, real, coords, nodes, verbose=True):
    # Combined mass for each reflected orbit.
    x, y, *extra = coords
    mandatory = [(m, 0, 0), (2 if m == 1 else 0, real, 0), (4, x, y)] + [(2, 0, v) for v in extra]
    rhs = obs[:]
    for k, u, v in mandatory:
        rhs = [a - k * b for a, b in zip(rhs, column(u, v), strict=True)]
    cols = [column(u, v) for u, v in nodes]
    M = arb_mat([list(row) for row in zip(*cols)])
    I = M.inv()
    weights = I * arb_mat([[u] for u in rhs])
    w = [weights[j, 0] for j in range(49)]
    print("min", min(v.lower() for v in w), "max radius", max(v.rad() for v in w))
    print("first residuals", [str(u) for u in rhs[39:]])
    if verbose:
        print("masses", [(u, v, float(a.mid()), float(a.rad())) for (u, v), a in zip(nodes, w)])
    return w, I, rhs


# Each record is (g, real abscissa, quartet and optional axis ordinate,
# 49 residual coordinates). Charges in millionths; nodes in thousandths.
CASES = [
    (
        3,
        0,
        (114554, 336722),
        [
            (80, 625),
            (80, 700),
            (80, 725),
            (80, 1000),
            (80, 1025),
            (80, 1350),
            (80, 1375),
            (80, 1550),
            (80, 1900),
            (80, 1925),
            (499, 2000),
            (499, 2200),
            (499, 2225),
            (499, 2450),
            (499, 2475),
            (499, 2725),
            (499, 2750),
            (499, 3000),
            (499, 3025),
            (499, 3275),
            (499, 3300),
            (499, 3575),
            (499, 3600),
            (499, 3850),
            (499, 3875),
            (499, 4150),
            (499, 4175),
            (499, 4450),
            (499, 4475),
            (499, 4750),
            (499, 4775),
            (499, 5050),
            (499, 5075),
            (499, 5350),
            (499, 5375),
            (499, 5625),
            (499, 5650),
            (499, 6325),
            (499, 6525),
            (499, 6550),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 40000),
            (0, 40500),
        ],
    ),
    (
        1,
        40000,
        (120310, 337026),
        [
            (80, 625),
            (80, 675),
            (80, 700),
            (80, 1025),
            (80, 1050),
            (80, 1400),
            (80, 1425),
            (80, 1950),
            (80, 1975),
            (499, 2050),
            (499, 2075),
            (499, 2275),
            (499, 2300),
            (499, 2525),
            (499, 2550),
            (499, 2775),
            (499, 2800),
            (499, 3050),
            (499, 3075),
            (499, 3325),
            (499, 3350),
            (499, 3625),
            (499, 3650),
            (499, 3900),
            (499, 3925),
            (499, 4200),
            (499, 4225),
            (499, 4500),
            (499, 4525),
            (499, 4775),
            (499, 4800),
            (499, 5075),
            (499, 5100),
            (499, 5350),
            (499, 5375),
            (499, 5650),
            (499, 5675),
            (499, 6325),
            (499, 6525),
            (499, 6550),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 40000),
            (0, 40500),
        ],
    ),
    (
        3,
        0,
        (113792, 338168, 637529),
        [
            (80, 660),
            (80, 685),
            (80, 710),
            (80, 1035),
            (80, 1060),
            (80, 1385),
            (80, 1410),
            (80, 1960),
            (80, 1985),
            (499, 2075),
            (499, 2100),
            (499, 2300),
            (499, 2325),
            (499, 2550),
            (499, 2575),
            (499, 2825),
            (499, 2850),
            (499, 3100),
            (499, 3125),
            (499, 3375),
            (499, 3400),
            (499, 3675),
            (499, 3700),
            (499, 3950),
            (499, 3975),
            (499, 4250),
            (499, 4275),
            (499, 4525),
            (499, 4550),
            (499, 4825),
            (499, 4850),
            (499, 5100),
            (499, 5125),
            (499, 5375),
            (499, 5400),
            (499, 5650),
            (499, 5675),
            (499, 6325),
            (499, 6525),
            (499, 6550),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 40000),
            (0, 40500),
        ],
    ),
    (
        1,
        40000,
        (119078, 338566, 647720),
        [
            (80, 660),
            (80, 685),
            (80, 710),
            (80, 1035),
            (80, 1060),
            (80, 1410),
            (80, 1435),
            (80, 1960),
            (80, 1985),
            (499, 2100),
            (499, 2125),
            (499, 2325),
            (499, 2350),
            (499, 2575),
            (499, 2600),
            (499, 2850),
            (499, 2875),
            (499, 3125),
            (499, 3150),
            (499, 3425),
            (499, 3450),
            (499, 3700),
            (499, 3725),
            (499, 4000),
            (499, 4025),
            (499, 4300),
            (499, 4325),
            (499, 4600),
            (499, 4625),
            (499, 4875),
            (499, 4900),
            (499, 5150),
            (499, 5175),
            (499, 5425),
            (499, 5450),
            (499, 5650),
            (499, 5675),
            (499, 6325),
            (499, 6525),
            (499, 6550),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 40000),
            (0, 40500),
        ],
    ),
    (
        5,
        0,
        (100000, 400000),
        [
            (499, 300),
            (499, 525),
            (499, 550),
            (499, 800),
            (499, 825),
            (499, 1075),
            (499, 1100),
            (499, 1350),
            (499, 1375),
            (499, 1650),
            (499, 1675),
            (499, 1950),
            (499, 1975),
            (499, 2250),
            (499, 2275),
            (499, 2550),
            (499, 2575),
            (499, 2850),
            (499, 2875),
            (499, 3150),
            (499, 3175),
            (499, 3475),
            (499, 3500),
            (499, 3775),
            (499, 3800),
            (499, 4100),
            (499, 4125),
            (499, 4400),
            (499, 4425),
            (499, 4725),
            (499, 4750),
            (499, 5025),
            (499, 5050),
            (499, 5325),
            (499, 5350),
            (499, 5625),
            (499, 5650),
            (499, 6325),
            (499, 6525),
            (499, 6550),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 40000),
            (0, 40500),
        ],
    ),
    (
        7,
        0,
        (120000, 1700000),
        [
            (499, 200),
            (499, 425),
            (499, 450),
            (499, 700),
            (499, 725),
            (499, 1000),
            (499, 1025),
            (499, 1275),
            (499, 1300),
            (499, 1575),
            (499, 1600),
            (499, 1900),
            (499, 1925),
            (499, 2225),
            (499, 2250),
            (499, 2525),
            (499, 2550),
            (499, 2825),
            (499, 2850),
            (499, 3150),
            (499, 3175),
            (499, 3450),
            (499, 3475),
            (499, 3775),
            (499, 3800),
            (499, 4075),
            (499, 4100),
            (499, 4400),
            (499, 4425),
            (499, 4700),
            (499, 4725),
            (499, 5025),
            (499, 5050),
            (499, 5325),
            (499, 5350),
            (499, 5625),
            (499, 5650),
            (499, 6325),
            (499, 6525),
            (499, 6550),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 40000),
            (0, 40500),
        ],
    ),
]
CENTER = [
    -880719331063,
    -1697967149117,
    -1529975906822,
    -1302863241844,
    -1066634744257,
    -847258907732,
    -660772613711,
    -507315454545,
    -386246655906,
    -291211847621,
    -218618097960,
    -162961573705,
    -121090322625,
    -89385682349,
    -65816256294,
    -48128622877,
    -35105536133,
    -25420604122,
    -18358035422,
    -13154438776,
    -9397570147,
    -6652276235,
    -4696238480,
    -3276621776,
    -2281728942,
    -1565179167,
    -1072780178,
    -720711166,
    -484348367,
    -316355955,
    -207788086,
    -130125766,
    -82956876,
    -48877503,
    -30184631,
    -15755046,
    -9548043,
    -3524195,
    -2406561,
]


def central(obs):
    # Harmonic boundary + linear interpolation, piecewise derivative budgets.
    scale = 10**13
    assert sum(abs(b) * (A(j) / 4).cosh() for j, b in enumerate(CENTER)) < 31 * scale
    cost = sum(b * y for b, y in zip(CENTER, obs[:39], strict=True)) / scale
    h0 = A(sum(CENTER)) / scale
    assert h0 < 0 and (cost - A(33) / 100) / h0 < A("7.8")
    print("central h0, observed, upper", h0, cost, (cost - A(33) / 100) / h0)
    # On t>=40, the elementary transform envelope suffices.
    assert 2 * 31 * 4**8 * 100 * (1 + 40**2) < 40**8
    # For y>=10 use a radius .2 Cauchy circle.
    assert 31 * 21**2 * (A(1) / 8).cosh() ** 8 + 1 < 16000
    assert 50 * 31 * A("3.8").exp() * (4 * A(".175").cosh() / A("9.8")) ** 8 + 1 < 100

    def h(y):
        z = C(A(1) / 2, y)
        r = (z / 2).cosh()
        u = C(1)
        v = r
        val = C(CENTER[0])
        for a in CENTER[1:]:
            val += v * a
            u, v = v, 2 * r * v - u
        return (val * ((z / 4).sinh() / (z / 4)) ** 8 / scale - C("0.015") / (C("2.25") - z * z)).real

    for low, high, d, b in [(0, 10, 6000, 16000), (10, 40, 2500, 100)]:
        mx = max(h(A(k) / d).upper() for k in range(low * d, high * d + 1))
        print("boundary", low, high, mx, b / (8 * d * d))
        assert mx + A(b) / (8 * d * d) < 0


def genuine_four(p, c, x, y):
    # The first four log jets, truncated at the ledger, with directed rounding.
    ls = [[A(0) for _ in range(4)] for _ in range(3)]
    phi = (A(5).sqrt() + 1) / 2
    for l, h, a, b in zip(p, c, x, y, strict=True):
        l = int(l)
        k = 1
        ta = int(a) + int(b) * phi
        tb = int(a) + int(b) * (1 - phi)
        r = s = A(2)
        u, v = ta, tb
        while (n := l**k) <= 2_000_000:
            g = power(int(h), k) if l != P else 4 * (-1) ** k
            if l != P:
                d = u**5 - 4 * u**3 + 3 * u
                assert d.unique_fmpz() is not None
                col = (g, g + d + v, g + d + u)
            else:
                col = (g, 6 * (-1) ** k, 6 * (-1) ** k)
            a0 = 3 * A(n).log()
            z = 1 / (A(n) ** 2 * k)
            w = [z, -a0 * z, (a0 * a0 / 2 - a0) * z, (-(a0**3) / 6 + a0 * a0 - a0) * z]
            for f, y0 in zip(ls, col, strict=True):
                for j in range(4):
                    f[j] += y0 * w[j]
            r, u = u, ta * u - r
            s, v = v, tb * v - s
            k += 1
    # Discard only n multiples of 2,3,5,7 other than pure powers.
    m = 2_000_000
    a = A(m).log()
    integ = (
        1 + 3 * (a + 1) + A(9) / 2 * (a * a + 2 * a + 2) + A(27) / 6 * (a**3 + 3 * a * a + 6 * a + 6)
    ) / m
    pt = (1 + 3 * a + A(9) / 2 * a * a + A(27) / 6 * a**3) / m**2
    err = (18 * (48 * (integ / 210 + pt) + 8 * pt)).exp() - 1
    assert err < A(".039")
    print("relative error", err)

    def block(f):
        b = [f[0].exp()]
        t = []
        for j in range(1, 4):
            b.append(sum(b[j - k] * (k * f[k] - 10) for k in range(1, j + 1)) / j)
        for k in range(4):
            t.append([b[k - l] if l <= k else A(0) for l in range(4)])
        R = arb_mat(t)
        return R.transpose() * R

    T = [block(f) for f in ls]
    T += [T[0] + T[i] for i in (1, 2)]
    for j, G in enumerate(T):

        def inertia(x):
            signs = [1]
            for i in range(1, 5):
                B = arb_mat([[G[r, k] - (x * x if k == r else 0) for k in range(i)] for r in range(i)])
                y = B.det()
                assert not y.contains(0)
                signs.append(1 if y > 0 else -1)
            return sum(a != b for a, b in zip(signs, signs[1:]))

        for z in [A(4) ** (-A(1) / 3) / (1 + err), A(4) ** (-A(1) / 3) / (1 - err)]:
            assert inertia(z) == 2
        if j < 3:
            assert inertia(A((7, 8, 4)[j])) == 2
        r = []
        for i in range(2):
            low = 0
            high = 10**9
            while high - low > 1:
                mid = (low + high) // 2
                if inertia(A(mid) / 10**9) > i:
                    high = mid
                else:
                    low = mid
            r.append((low, high))
        if j < 3:
            assert r[1][1] < (259, 280, 182)[j] * 10**6
        print("certified small finite singular indices *1e9", j, r)
    angles(T)
    return ls


def factors(n, M, p, c, x, y):
    z = []
    H = []
    A = []
    B = []
    G = []
    N = []
    for l, x0, y0, c0 in zip(p, x, y, c):
        l = int(l)
        if l > M:
            break
        j = 1
        at = x0 + y0 * (1 + np.sqrt(5)) / 2
        bt = x0 + y0 * (1 - np.sqrt(5)) / 2
        a0 = a1 = 2
        a2 = at
        b2 = bt
        while (num := l**j) <= M:
            z.append(3 * np.log(num))
            N.append(num ** (-2) / j)
            if l == P:
                G.append(4 * (-1) ** j)
                H.append(2 * (-1) ** j)
                A.append(0)
                B.append(0)
            else:
                G.append(power(c0, j))
                H.append(round(a2**5 - 4 * a2**3 + 3 * a2))
                A.append(a2)
                B.append(b2)
            a0, a2 = a2, at * a2 - a0
            a1, b2 = b2, bt * b2 - a1
            j += 1
    z = np.array(z)
    coef = np.array([G, H, A, B]) * np.array(N)
    K = np.ones(len(z))
    prev = K * 0
    L = []
    for j in range(n):
        L.append(coef @ K)
        prev, K = K, ((2 * j - z) * K - (j - 1) * prev) / (j + 1)
    return np.array(L).T


def jet(log, amp):
    b = log.copy()
    b[1:] -= amp / np.arange(1, len(b))
    u = [np.exp(b[0])]
    v = b * np.arange(len(b))
    for j in range(1, len(b)):
        u.append(v[1 : j + 1] @ np.array(u[::-1]) / j)
    return np.array(u)


# Floating runs. Compute undivided numerators independently of SVD inversion.
def bulk(n, p, x, y, mate):
    from scipy.special import roots_legendre, k0, polygamma, gammaln

    a = np.zeros(33)
    a[1] = 1
    for l, u, v in zip(p, x, y):
        if l >= len(a):
            break
        t = u + v * (1 + (-1 if mate else 1) * np.sqrt(5)) / 2
        for j in range(l, len(a), l):
            a[j] = a[j // l] * t - (a[j // (l * l)] if j % (l * l) == 0 else 0)
    z, w = roots_legendre(128)
    z = 2 * (1 + z)
    N = np.arange(1, len(a))
    w = w * 8 * np.exp(3 * z) * (k0(2 * np.outer(np.exp(z), N)) @ (a[1:] * N))
    last, K = np.zeros(len(w)), np.ones(len(w))
    B = []
    for j in range(n):
        B.append(w @ K)
        last, K = K, ((2 * j + 3 * z) * K - (j - 1) * last) / (j + 1)
    # log Gamma((s+1)/2)^2 on the disk
    from math import factorial

    g = [2 * gammaln(1.5)]
    for j in range(1, n):
        g.append(
            2
            * sum(
                comb(j - 1, k - 1) * 1.5**k * polygamma(k - 1, 1.5) / factorial(k) for k in range(1, j + 1)
            )
        )
    return np.array(g), np.array(B)


def signals(p, c, x, y):
    saved = []
    for M in [200000, 2000000]:
        g, h, a, b = factors(32, M, p, c, x, y)
        for mate, (target, other) in enumerate(((a, b), (b, a))):
            gamma, B = bulk(12, p, x, y, mate)
            for amp in (6, 10):
                dd = [jet(g, amp), jet(g + h + other, amp)]
                # log U (or V), log Qs + log G
                L = [g + target, h + a + b + g]
                yy = [jet(log[:12] + gamma, amp) - np.convolve(d, B)[:12] for log, d in zip(L, dd)]
                for n in (4, 6, 8, 12, 16, 24, 32):
                    T = [toeplitz(X[:n], np.r_[X[0], np.zeros(n - 1)]) for X in dd]
                    T.append(np.vstack(T))
                    R = []
                    D = []
                    for T0 in T:
                        u, s, v = svd(T0, full_matrices=False)
                        k = s <= n ** (-1 / 3)
                        R.append(v[k].T)
                        D.append(s[k])
                        assert np.linalg.norm(u @ (s[:, None] * v) - T0) < 2.0e-12 * np.linalg.norm(T0)
                    angles = np.rad2deg(subspace_angles(*R[:2]))
                    data = (
                        M,
                        mate,
                        amp,
                        n,
                        [len(r) for r in D],
                        float(s[-1]),
                        float(angles[0]),
                        float(angles[-1]),
                    )
                    score = None
                    if n <= 12:
                        Y = np.r_[yy[0][:n], yy[1][:n]]
                        proj = (Y @ u[:, k]) / s[k]
                        score = float(proj @ proj / n)
                        # Consistency check only: no division used in Y.
                        b0 = jet(target[:n] + gamma[:n], 0) - B[:n]
                        assert np.linalg.norm(T[-1] @ b0 - Y) < 3.0e-9
                        assert abs(score - np.linalg.norm(v[k] @ b0) ** 2 / n) < 2.0e-6
                    print("finite", data, "IV/n", score, "sigma", D[-1], "angles", angles)
                    saved.append(data + (score,))
    return saved


def angles(T):
    projs = []
    deltas = []
    for j, G in enumerate(T[:3]):
        S = np.array([[float(G[u, v].mid()) for v in range(4)] for u in range(4)])
        lam, V = np.linalg.eigh(S)
        V = V[:, :2]
        R = arb_mat([[A(float(v)) for v in row] for row in V])
        Q = R.transpose() * R
        assert max(abs(Q[u, v] - int(u == v)) for u in range(2) for v in range(2)) < A("1e-9")
        Z = G * R - R * arb_mat([[A(float(lam[i])) if i == j else 0 for j in range(2)] for i in range(2)])
        assert np.max(np.abs(lam[:2])) < 0.1
        assert sum(Z[i, j] ** 2 for i in range(4) for j in range(2)) < A("1e-16")
        projs.append(R * Q.inv() * R.transpose())
        r = A(".039")
        eta = 2 * r + r * r
        H = (7, 8, 4)[j]
        L = A((259, 280, 182)[j]) / 1000
        deltas.append((eta * (1 + r) * L * H / ((1 - r) * (H * H - ((1 + r) * L) ** 2))) + A("1e-8"))

    def check(M, x):
        ok = True
        for t in (-1, 1):
            for k in range(1, 5):
                d = arb_mat([[t * M[i, j] + int(i == j) * x for i in range(k)] for j in range(k)]).det()
                assert not d.contains(0)
                ok = ok and d > 0
        return ok

    for j, (l, h) in enumerate([(28, 29), (490, 491)], 1):
        S = projs[0] - projs[j]
        a = A(l) / 10000
        b = A(h) / 10000
        assert not check(S, a) and check(S, b)
        d = deltas[0] + deltas[j]
        print("sin angle true limits", j, a - d, b + d)
        if j == 1:
            assert b + d < A(".01")
        if j == 2:
            assert a - d > A(".041")


def companion(p, x, y):
    phi = (1 + A(5).sqrt()) / 2
    cap = 2000000
    err = (A(cap).log() + A(1) / 2) / cap**2
    first = [
        [A(P).log() + C(2, A(t) / 2).digamma().real - A.pi().log() + A(0, err) for t in SHIFTS]
        for _ in range(2)
    ]
    tab = [[[A(0) for _ in range(8)] for _ in range(28)] for _ in range(2)]
    for l, a, b in zip(p, x, y, strict=True):
        l = int(l)
        if l == P:
            continue
        ta = int(a) + int(b) * phi
        tb = int(a) + int(b) * (1 - phi)
        r = s = A(2)
        u, v = ta, tb
        k = 1
        while (n := l**k) <= cap:
            z = A(n).log()
            h = A(l).log()
            i = integer(2 * z)
            if i < 28:
                t = 2 * z - i
                w = h / A(n).sqrt()
                for j in range(8):
                    tab[0][i][j] += u * w
                    tab[1][i][j] += v * w
                    w *= t
            for j, t in enumerate(SHIFTS):
                c = h * (t * z).cos() / n**3
                first[0][j] -= c * u
                first[1][j] -= c * v
            r, u = u, ta * u - r
            s, v = v, tb * v - s
            k += 1
    arch = [[A(0) for h in range(8)] for i in range(64)]
    for k in range(28):
        z, w = A.legendre_p_root(28, k, weight=True)
        v = (1 + z) / 2
        for i in range(64):
            t = (v + i) / 2
            u = w / 4 * (-3 * t / 2).exp() / (1 - (-2 * t).exp())
            for h in range(8):
                arch[i][h] += u
                u *= v
    ans = [[], []]
    pi = A.pi()
    for j in range(25):
        t = [poly(i, j) for i in range(28)]
        a = t[0][0]
        assert t[0][1] == 0
        integral = sum(
            a * m[0] - sum(g * y for g, y in zip(m, t[i], strict=True)) if i < 28 else a * m[0]
            for i, m in enumerate(arch)
        )
        for b in (0, 1):
            prime = sum(g * y for m, r in zip(tab[b], t, strict=True) for g, y in zip(m, r, strict=True))
            s = 2 * ((A(P).log() + (A(3) / 4).digamma() - pi.log()) * a + 2 * integral - prime) / 5040
            ans[b].append(s + A(0, "1e-14"))
    return [ans[j] + first[j] for j in (0, 1)]


SIGNED = [
    (
        -1,
        [101234, 99000],
        [
            (0, 710),
            (0, 735),
            (0, 1110),
            (0, 1135),
            (0, 1635),
            (0, 1660),
            (499, 2050),
            (499, 2075),
            (499, 2425),
            (499, 2450),
            (499, 2850),
            (499, 2875),
            (499, 3275),
            (499, 3300),
            (499, 3725),
            (499, 3750),
            (499, 4175),
            (499, 4200),
            (499, 4625),
            (499, 4650),
            (499, 5100),
            (499, 5125),
            (499, 5525),
            (499, 5550),
            (499, 6400),
            (499, 6425),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 39000),
            (0, 39500),
        ],
    ),
    (
        1,
        [245000],
        [
            (0, 835),
            (0, 860),
            (0, 1135),
            (0, 1160),
            (0, 1735),
            (0, 1760),
            (499, 2075),
            (499, 2100),
            (499, 2425),
            (499, 2450),
            (499, 2850),
            (499, 2875),
            (499, 3250),
            (499, 3275),
            (499, 3725),
            (499, 3750),
            (499, 4175),
            (499, 4200),
            (499, 4675),
            (499, 4700),
            (499, 5125),
            (499, 5150),
            (499, 5575),
            (499, 5600),
            (499, 6400),
            (499, 6425),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 39000),
            (0, 39500),
        ],
    ),
    (
        1,
        [140000],
        [
            (0, 760),
            (0, 785),
            (0, 1235),
            (0, 1260),
            (0, 1710),
            (0, 1735),
            (499, 2150),
            (499, 2175),
            (499, 2525),
            (499, 2550),
            (499, 2925),
            (499, 2950),
            (499, 3350),
            (499, 3375),
            (499, 3775),
            (499, 3800),
            (499, 4200),
            (499, 4225),
            (499, 4650),
            (499, 4675),
            (499, 5125),
            (499, 5150),
            (499, 5550),
            (499, 5575),
            (499, 6400),
            (499, 6425),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 39000),
            (0, 39500),
        ],
    ),
    (
        1,
        [245000],
        [
            (0, 835),
            (0, 860),
            (0, 1135),
            (0, 1160),
            (0, 1735),
            (0, 1760),
            (499, 2075),
            (499, 2100),
            (499, 2425),
            (499, 2450),
            (499, 2850),
            (499, 2875),
            (499, 3250),
            (499, 3275),
            (499, 3725),
            (499, 3750),
            (499, 4175),
            (499, 4200),
            (499, 4675),
            (499, 4700),
            (499, 5125),
            (499, 5150),
            (499, 5575),
            (499, 5600),
            (499, 6400),
            (499, 6425),
            (499, 8100),
            (499, 8200),
            (499, 10500),
            (499, 11600),
            (499, 16500),
            (499, 20200),
            (0, 25500),
            (0, 39000),
            (0, 39500),
        ],
    ),
]


def validate_signed(obs, mu, extra, L):
    def short(x, y):
        v = column(x, y)
        return v[:25] + v[39:]

    rhs = obs[:]
    for m, y in [(mu, 0)] + [(2, y) for y in extra]:
        rhs = [u - m * v for u, v in zip(rhs, short(0, y), strict=True)]
    assert len(set(L)) == 35 and all(abs(x) < 500 and y >= 660 and (y >= 2000 or x == 0) for x, y in L)
    M = arb_mat([list(row) for row in zip(*(short(x * 1000, y * 1000) for x, y in L))])
    weights = M.inv() * arb_mat([[u] for u in rhs])
    w = [weights[j, 0] for j in range(35)]
    print(
        "companion",
        mu,
        extra,
        "masses",
        [(u, v, float(a.mid()), float(a.rad())) for (u, v), a in zip(L, w)],
    )
    assert min(w) > A(".02") and max(v.rad() for v in w) < A(".0002")
    return min(w), max(v.rad() for v in w)


# Numerical constants of the published average Brun--Titchmarsh envelopes.
TABLE = (1223, 1632, 1750, 1820, 2090, 2250, 2470, 2660, 2760, 2880)


def charge(b):
    return (
        A(1005) / 100000
        + A(sum(TABLE)) / 200000
        + A(14) / 13 * (A(472) / 420).log()
        + 8 * (A(2400) / (3000 - b)).log()
    )


def rank_conditions(alpha, beta, theta, x, d):
    return (
        alpha > F(2, 3)
        and beta > F(1, 2)
        and theta > max(0, 10 * d - 1)
        and theta < min(beta, alpha, x - 1 + alpha)
        and 3 * (1 - alpha) < 2 * x - 1
        and 4 * d < beta
        and 4 * x * d < 2 * x - 2 + alpha
        and x < 1
    )


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def cyctests():
    assert sum(TABLE) == 21535 and charge(675) < A(".4975") and charge(601) < A(".2468")
    assert charge(602) > A(".25") and charge(676) > A(".5")
    assert A(".778") < (-A(1) / 4).exp() < A(".779")
    # The CRT helper lemma: even a family of dense prime sets need not be
    # dense in a prescribed residue class. Charge one omitted unit per modulus.
    divs = (3, 5, 7, 11, 13, 17, 19, 23, 29)
    assert all(prime(r) for r in divs)
    assert sum((F(1, r - 1) for r in divs), F(0)) > 1
    # Prime order Vandermonde quotients: every distinct index tuple in two small fields.
    from itertools import combinations

    for r in (7, 11):
        for size in range(1, r + 1):
            for cols in combinations(range(r), size):
                a = b = 1
                for j in range(size):
                    for i in range(j):
                        a *= cols[j] - cols[i]
                        b *= j - i
                assert a % b == 0 and gcd(a // b, r) == 1
    q, r, s = 10169, 31, 41
    m = q - 1
    assert all(prime(j) for j in (q, r, s)) and m == 8 * r * s
    assert r**3 > q and s**2 < q and (r * s) ** 3 > q * q
    # Actual distinct residues, not a claim that this conditional sample is prime.
    perm = [pow(3, k, q) for k in range(m)]
    assert len(set(perm)) == m
    z = np.arange(m)
    mask = z % r != 1
    assert mask.sum() == 9840 and (r - 1) ** 3 > q
    # Multiplicity and support by integer histograms; direct FFT check is secondary.
    assert np.bincount(z[mask] % r).tolist() == [328, 0] + [328] * 29
    assert all(np.bincount(z[mask] % 8) == 1230)
    assert all(np.bincount(z[mask] % s) == 240)
    assert all(np.bincount(z[mask] % (8 * s)) == 30)
    # Uniform k-subset without replacement: normalized centered sum
    # has fourth moment O(k^-2); no RNG is used for the finite witness.
    rr = np.fft.fft(mask.astype(float)) / mask.sum()
    assert abs(np.sum(abs(rr[1:]) ** 4) - 1 / 30**3) < 1.0e-14
    assert len(set((z[mask] % r).tolist())) == r - 1
    assert len({j for j in range(1, m) if j % (m // r) == 0}) == 30
    # Every incurring frequency can even be faithful on the product.
    mask2 = mask & (z % r != 2)
    assert mask2.sum() == 9512 and all(np.bincount(z[mask2] % 8) == 1189)
    freq = {(i * s + r) % (r * s) for i in range(1, r)}
    assert len(freq) == 30 and all(gcd(k, r * s) == 1 for k in freq)
    assert len(set((z[mask2] % r).tolist())) == 29
    rr2 = np.fft.fft(mask2.astype(float)) / mask2.sum()
    assert abs(np.sum(abs(rr2[1:]) ** 4) - (6 * r - 16) / (r - 2) ** 4) < 1.0e-14
    # Reconstruction exponents both the unconditional and marginal-law versions.
    a = F(675, 1000)
    b = F(601, 1000)
    for k in [5, 20, 120]:
        d = b / 4 - F(1, 10**k)
        assert rank_conditions(a, b, F(51, 100), F(999, 1000), d)
        d = (1 + F(778, 1000)) / 10 - F(1, 10**k)
        assert rank_conditions(
            F(778, 1000), F(778, 1000), 10 * d - 1 + F(1, 10**k), 1 - F(1, 10 ** (k + 1)), d
        )
    print("charge .601 .675", charge(601), charge(675), "missing cell, rank, fourth", r - 1, F(1, 30**3))


def valid_g(g):
    return 0 < g <= 7 and g % 2 == 1


def allowed(g, h, u, v, t, center=False):
    return (
        min(g, h, u, v, t) >= 0
        and u + v + h == t + 2 * g
        and (not center or (h == 1 and valid_g(g) and u % 2 == 0 and v % 2 == 0 and t % 2 == 1))
    )


def audit_gates(obs, sigs):
    result = []
    for i, (g, real, d, z) in enumerate(CASES):
        nodes = [(u * 1000, v * 1000) for u, v in z]
        assert valid_g(g) and (g == 1) == (real > 0) and len(set(nodes)) == 49
        assert all(0 <= u < 500 and v > 0 for u, v in z)
        if i <= 3:
            assert all(v >= (625 if i < 2 else 660) and (u <= 80 or v >= 2000) for u, v in z)
        assert 80000 < d[0] < 500000 and 0 < d[1] < 2_000_000
        assert all(520000 < v < 660000 for v in d[2:])
        w, I, rhs = witness(obs, g, real, d, nodes)
        assert min(w) > A(".0125") and max(v.rad() for v in w) < A(".000826")
        assert all(v.is_finite() for v in w)
        assert 0 < w[0] < 3 and z[0][0] > 0

        def k(u, v):
            return (C("1.5") / (C("2.25") - C(u, v) ** 2 / 10**12)).real

        budget = sum(k(u, v) * a for (u, v), a in zip(nodes, w, strict=True)) + g * k(0, 0) + 4 * k(*d[:2])
        if real:
            budget += 2 * k(real, 0)
        for v in d[2:]:
            budget += 2 * k(0, v)
        assert 22 < budget < 33
        print("branch", i, "K-total", budget, "first gap", 4 - w[0])
        assert allowed(g, 1, g - 1, g + 1, 1, True) and allowed(g, 1, g + 1, g + 1, 3, True)
        assert allowed(1, 0, 1, 1, 0)
        result.append((I, rhs, w))
    assert {g for g, *_ in CASES} == {1, 3, 5, 7}
    assert [x for x, _, _ in SIGNED] == [-1, 1, 1, 1]
    for i, (mu, extra, L) in enumerate(SIGNED):
        assert all(0 < t < 279815 for t in extra)
        validate_signed(sigs[i % 2], mu, extra, L)
    return result


def selftest(base, receipt, obs, proof, run, logs):
    labels = []

    def reject(name, condition):
        assert name not in labels and not condition, name
        labels.append(name)

    for nm, f, d in [("ledger", base, BASE), ("bins", receipt, SUPPLEMENT)]:
        data = f.read_bytes()
        reject(nm + " cropped", sha256(data[:-1]).hexdigest() == d)
        reject(nm + " sign", sha256(data[:1] + b"-" + data[1:]).hexdigest() == d)
    reject("undercharged 602", charge(602) < A(".25"))
    reject("undercharged 676", charge(676) < A(".5"))
    par = [F(675, 1000), F(601, 1000), F(51, 100), F(999, 1000), F(15, 100)]
    assert rank_conditions(*par)
    for idx, v, s in [
        (0, F(2, 3), "critical reservoir"),
        (1, F(3, 5), "closed mean endpoint"),
        (2, F(1, 2), "sparse equality"),
        (2, F(62, 100), "large orbit"),
        (3, F(95, 100), "fiber undercount"),
        (3, F(1), "no scale separation"),
        (4, F(1, 6), "jump without input"),
    ]:
        bad = par[:]
        bad[idx] = v
        reject(s, rank_conditions(*bad))
    reject("nonprimitive generator", len({pow(9, k, 10169) for k in range(10168)}) == 10168)
    reject("trivial r component faithful", gcd(31, 31 * 41) == 1)
    reject("one-cell fourth formula on two holes", F(6 * 31 - 16, 29**4) == F(1, 30**3))
    reject("full product as orbit", 30 == 30 * 40)
    reject("wrong conditional moment", F(1, 30**3) == F(1, 31**3))
    reject("swapped cubic order", power(1, 3) == 10)
    reject("quartic odd trace", power(0, 3) == 10)
    reject("order ten fifth sign", power(4, 5) == 10)
    for nm, v in [
        ("even center", (2, 1, 2, 2, 1)),
        ("overlarge center", (9, 1, 8, 10, 1)),
        ("wrong U V parity", (3, 1, 3, 3, 1)),
        ("missing payment", (3, 1, 2, 2, 1)),
        ("false H center", (3, 3, 2, 2, 1)),
        ("even tetrahedral", (3, 1, 2, 2, 0)),
    ]:
        reject(nm, allowed(*v, center=True))
    reject("single payment at quartet", allowed(1, 0, 1, 0, 0))
    reject("two poles with H absent", allowed(1, 0, 0, 0, 0))
    I, rhs, w = proof[0]

    def fits(rhs0):
        z = I * arb_mat([[y] for y in rhs0])
        return all(z[j, 0].overlaps(w[j]) for j in range(49))

    assert fits(rhs)
    t = column(114554, 336722)
    for s, delta in [("pair for quartet", 2), ("drop quartet", 4), ("double quartet", -4)]:
        reject(s, fits([a + delta * b for a, b in zip(rhs, t, strict=True)]))
    for name, i in [
        ("wrong spline", 33),
        ("lost gamma shift", 39),
        ("wrong translated sign", 46),
        ("shift 25 missing", 48),
    ]:
        r = rhs[:]
        r[i] += 1
        reject(name, fits(r))
    reject("first orbit integral", w[0].contains(4))
    reject("spline factor two", fits([2 * v for v in rhs[:39]] + rhs[39:]))
    reject("missing center pair", fits([a + 2 * b for a, b in zip(rhs, column(0, 0), strict=True)]))
    four = [r for r in run if r[0] == 2000000 and r[2:4] == (10, 4)]
    assert len(four) == 2 and all(r[4] == [2, 2, 2] for r in four)
    assert four[0][6] < 0.17 and 2.8 < four[1][6] < 2.9
    reject("coalesced embeddings", abs(four[0][6] - four[1][6]) < 1)
    reject("wrong angular unit", np.deg2rad(four[1][6]) > 2)
    reject("no common small modes", four[0][4][-1] == 0)
    reject("G equals VH", logs[0][0].overlaps(logs[1][0]))
    reject("universal IV small score", four[1][-1] < 0.01)
    assert len(labels) >= 25
    print("NEGATIVE CONTROLS", len(labels), labels)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("prime_csv", type=Path)
    ap.add_argument("moments10", type=Path)
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    cyctests()
    p, o, c, x, y = ledger(a.prime_csv)
    obs = moments(p, c, a.moments10) + poisson(p, c)
    assert len(obs) == 49 and A(14).exp() < 2000000
    print("Poisson totals", obs[39:])
    central(obs)
    sigs = companion(p, x, y)
    proof = audit_gates(obs, sigs)
    logs = genuine_four(p, c, x, y)
    run = signals(p, c, x, y)
    if a.selftest:
        selftest(a.prime_csv, a.moments10, obs, proof, run, logs)
    print("PASS: interval certificates and finite controls; asymptotic arguments require paper review")


if __name__ == "__main__":
    main()
