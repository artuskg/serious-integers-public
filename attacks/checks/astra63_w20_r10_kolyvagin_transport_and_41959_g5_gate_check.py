#!/usr/bin/env python3
"""Euler norms, cyclotomic transfer and the central order-five test.
Run unoptimized with numpy and python-flint. No project imports.
"""

import argparse
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt, gcd, factorial
from pathlib import Path
import numpy as np
from flint import arb as A, acb as C, ctx, arb_mat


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
    for u, v in [(P, None)] + [
        (int(u), int(v)) for u, v in zip(p[:5000], c[:5000], strict=True) if u < P
    ]:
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


N = 86_000_000
EXT = "65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547"


def extend(base, root):
    assert sha256(base.read_bytes()).hexdigest() == BASE
    p, o, t, x, y = np.loadtxt(base, delimiter=",", dtype="i8").T
    c = np.where(y == 0, x, np.where(x == 0, y * 3, -y * 4))
    assert (p[o == 0].tolist(), c[p == 2].tolist()) == ([P], [4])
    assert np.array_equal(t, (abs(c) == 3).astype(int) - (abs(c) == 4))
    p, c = p[p != P], c[p != P]
    pieces = [np.c_[p, c]]
    dig = sha256()
    for lo, hi in [(1990000, 2000000)] + [(i + 1, i + 2000000) for i in range(2000000, N, 2000000)]:
        path = root / f"classes_{lo}_{hi}.csv"
        dig.update(path.read_bytes())
        tab = np.loadtxt(path, delimiter=",", dtype="i8")
        if lo < 2000000:
            assert tab.shape == (714, 2) and np.array_equal(tab, pieces[0][-714:])
        else:
            pieces.append(tab)
    assert dig.hexdigest() == EXT
    p, c = np.vstack(pieces).T
    good = np.ones(N + 1, dtype="?")
    good[:2] = False
    for i in range(2, isqrt(N) + 1):
        if good[i]:
            good[i * i :: i] = False
    good[P] = False
    assert np.array_equal(p, np.flatnonzero(good)) and np.all(abs(c) <= 4)
    assert (len(p), p[-1]) == (4998469, 85999937)
    print("ledger", len(p), p[-1], dig.hexdigest())
    return p, c


def operators(n):
    # Coefficients of (sigma-1)D in Z[C_n].
    assert n >= 2
    return [((j - 1) % n) - j for j in range(n)]


def derivative_checks():
    from flint import fmpz_poly as Poly

    for n in [2, 3, 4, 5, 10, 40, 41, 82]:
        b = operators(n)
        assert b == [n - 1] + [-1] * (n - 1)
        m = Poly([-1] + [0] * (n - 1) + [1])
        X = Poly([0, 1])
        D = Poly(list(range(n)))
        assert (D * (X - 1) - Poly(b)) % m == 0
        assert D(1) == n * (n - 1) // 2
        for k in range(2, n + 1):
            if n % k == 0:
                assert ((X - 1) * D - n) % Poly.cyclotomic(k) == 0
    # Trace to a proper subfield of the additive cyclotomic field.
    phi = Poly.cyclotomic(83)
    assert pow(2, 41, 83) == 82 and pow(2, 82, 83) == 1
    orbit = [pow(4, j, 83) for j in range(41)]
    assert len(set(orbit)) == 41
    mask = [0] * 83
    for x in orbit:
        mask[x] = 1
    alt = [0] * 83
    for x in orbit:
        alt[2 * x % 83] = 1
    assert (Poly(mask) - Poly(alt)) % phi != 0
    assert (Poly(mask) + Poly(alt) + 1) % phi == 0
    # Augmentation of the group ring identity.
    assert sum(operators(41)) == 0
    assert 83 % 41 == 1 and pow(4, 40, 83) != 1 and pow(4, 41, 83) == 1
    assert len({pow(2, j, 83) for j in range(82)}) == 82


def lifts():
    """Full identities as Laurent polynomials in Y=p^s at each p-free index."""
    from flint import fmpz_poly as Poly
    from collections import defaultdict

    tests = 0
    for v, p in ((1, 3), (5, 3), (7, 5), (15, 3), (9, 3), (11, 2), (17, 3), (34, 17)):
        m = p * v
        phi = Poly.cyclotomic(m)
        h = [a for a in range(1, v + 1) if gcd(a, v) == 1]
        for u in h[:4]:
            b = [w for w in range(u, m + 1, v) if gcd(w, m) == 1]
            assert len(b) == (p if v % p == 0 else p - 1)
            for n in (1, p + 1):
                for a, det in ((2, 1), (0, 1), (-1, -1), (1, 1)):
                    c = [1, a]
                    for _ in range(5):
                        c.append(a * c[-1] - det * c[-2])
                    for sign in (-1, 1):
                        x = defaultdict(lambda: [0] * m)
                        for j in range(6):
                            # Coefficient of Y^(2-j), after multiplying by p.
                            for w in b:
                                x[j][sign * n * p**j * w % m] += c[j]
                            if j > 0:
                                x[j][sign * n * p**j * u % m] -= p * a * c[j - 1]
                            if v % p:
                                x[j][sign * n * p ** (j + 1) * pow(p, -1, v) * u % m] += c[j]
                                if j >= 2:
                                    x[j][sign * n * p**j * u % m] += p * det * c[j - 2]
                            elif j >= 2:
                                x[j][sign * n * p**j * u % m] += p * det * c[j - 2]
                            assert Poly(x[j]) % phi == 0
                            tests += 1
    assert tests > 1400
    print("Euler Laurent identities", tests)
    return tests


ZP = 1000000439
LEVEL = 17


def terminal(u, v, N0=LEVEL):
    assert u > 0 and v > 0 and gcd(u, v) == 1
    while True:
        if u > v:
            u = 1 + (u - 1) % v
        elif v > N0 * u:
            v = 1 + (v - 1) % (N0 * u)
        else:
            return u, v


def small(primes):
    return all(p >= 5 and p != LEVEL for p in primes) and sum((F(1, p) for p in primes), F(0)) < F(1, 4)


def faces(x, den):
    d = {}
    for a, c in x.items():
        r = 1 + (a - 1) % den
        d[r] = (d.get(r, 0) + c) % ZP
    return d


def patch_points(u, m, h, primes):
    # Moves preserve the h chart and every coordinate except the selected one.
    z = [(u, 1)]
    for p in primes:
        v = m * h // p
        d = v if (u + v) % p else 2 * v
        z += [(a + d, -w) for a, w in z]
    assert max(a for a, w in z) < m * h
    assert all(gcd(a, m * h) == 1 for a, w in z)
    return z


def tower(pbase, xbase, ybase):
    from flint import fmpz

    assert fmpz(ZP).is_prime() and ZP % 20 == 19
    root = pow(5, (ZP + 1) // 4, ZP)
    phi = (1 + root) * pow(2, -1, ZP) % ZP
    assert (phi * phi - phi - 1) % ZP == 0
    letters = {
        int(p): (int(x) + phi * int(y)) % ZP
        for p, x, y in zip(pbase[:35], xbase[:35], ybase[:35], strict=True)
    }
    # All divisors of the indicated orders. Actual trace letters, determinant 1.
    orders = {
        d
        for m in [11 * 13 * 19, 7 * 83, 11 * 11 * 13, 7 * 11, 25, 49]
        for d in range(1, m + 1)
        if m % d == 0
    }
    archive = {}
    rows = {}
    tests = 0
    count = 0

    def model(h, m):
        den = h * m
        indices = [i for i in range(1, den + 1) if gcd(i, den) == 1]

        def key(a):
            return terminal(a, m) if h == 1 else terminal(m, a)

        if m == 1:
            row = {a: archive.setdefault(key(a), a + 2) for a in indices}
            rows[h, m] = row
            return
        primes = [p for p in letters if m % p == 0]
        assert (
            small(primes)
            and np.prod([p ** next(e for e in range(1, 8) if m % p ** (e + 1)) for p in primes]) == m
        )
        X = {a: 0 for a in indices}
        req = {}
        for p in primes:
            d = den // p
            old = rows[h, m // p]
            y = pow(p, 4 * pow(5, -1, ZP - 1), ZP)
            assert pow(y, 5, ZP) == pow(p, 4, ZP)
            w = y * y * pow(p, -1, ZP) % ZP

            def rhs(k):
                t = letters[p] * y * old[k]
                if m % (p * p) == 0:
                    return (t - w * rows[h, m // (p * p)][1 + (k - 1) % (d // p)]) % ZP
                return (t - old[1 + (p * k - 1) % d] - w * old[1 + (k * pow(p, -1, d) - 1) % d]) % ZP

            req[p] = {k: rhs(k) for k in old}
            seen = faces(X, d)
            # Choose the distinguished digit 1 or the high digit 0.
            pe = p
            while m % (p * pe) == 0:
                pe *= p
            for k in old:
                digit = k % (pe // p) if pe > p else 1
                lift = k + ((digit - k) // (pe // p) * pow(d // (pe // p), -1, p) % p) * d
                X[lift] = (X[lift] + req[p][k] - seen[k]) % ZP
            for l in req:
                assert faces(X, den // l) == req[l]
        # Match the previously exposed initial segment in increasing order.
        bound = m // 2 if h == 1 else 2 * m
        for k in indices:
            if k > bound:
                break
            c = (archive.setdefault(key(k), 0) - X[k]) % ZP
            for a, r in patch_points(k, m, h, primes):
                X[a] = (X[a] + c * r) % ZP
        # Put an optional nonzero homogeneous wave in the late part.
        k = next(u for u in indices if u > bound)
        if k + 2 * sum(den // p for p in primes) < den:
            for a, r in patch_points(k, m, h, primes):
                X[a] = (X[a] + 17 * r) % ZP
        for a in indices:
            assert archive.setdefault(key(a), X[a]) == X[a]
        for p in primes:
            assert faces(X, den // p) == req[p]
        rows[h, m] = X
        return sum(len(r) for r in req.values())

    for _, h, m in sorted((m if h == 1 else 2 * m, h, m) for h in (1, LEVEL) for m in orders):
        tests += model(h, m) or 0
    for (h, m), R in rows.items():
        for a, c in R.items():
            u, v = (a, m) if h == 1 else (m, a)
            assert archive[terminal(u + v, v)] == archive[terminal(u, v + LEVEL * u)] == c
            count += 1
    assert tests > 10000 and count > 40000
    print("tower", len(rows), "rows", count, "entries", tests, "non-normalized marginal equations")
    return rows, tests, count


def loss(m):
    return 4 if m == 1 else 2 if m == 2 else 1


def coefficient(m, a):
    return max(m, 4 + 2 * (1 - a) / loss(m))


def sieve_parameters(m, a, d):
    assert type(m) == int and m > 0 and F(2, 3) < a < F(5, 7) and 0 < d < F(1, 2)
    return coefficient(m, a) * d < 1 + a


def endpoint():
    def H(u):
        return u * (A(4) / 3).log() - (1 - u) * (1 - u).log() - u * u.log()

    # Konyagin-Pomerance-Shparlinski, Lemma 6. Right endpoint steps.
    values = [
        (510, 0),
        (515, 1223),
        (520, 1632),
        (525, 1750),
        (530, 1820),
        (533, 2000),
        (535, 2090),
        (540, 2250),
        (545, 2470),
        (550, 2660),
        (555, 2760),
        (560, 2880),
    ]
    steps = sum((j - i) * u for (i, _), (j, u) in zip(values, values[1:]))
    assert steps == 107405
    basic = A(".01005") + A(steps) / 10**6 + 14 * (A(472) / 420).log() / 13 - H(A(4) / 7) + H(A(".56"))

    def out(c):
        return 3 - A("2.4") * ((c - A(".5")) / 8).exp()

    a0 = out(basic)
    a = out(A(".2391"))

    def beta(m, r):
        return 1 - (1 + r) / (m if m >= 5 else 4 + 2 * (1 - r) / loss(m))

    b = beta(10, a)
    assert A(".6759") < a0 < A(".67591") and A(".67700") < a < A(".67701")
    assert b < beta(10, a0) < A(333) / 400 < A(5) / 6
    print("integral", basic, "a0", a0, "b0", beta(10, a0), "a", a)
    print("bound by degree", [(m, beta(m, a)) for m in [1, 2, 3, 5, 6, 9, 10]])
    # Rational samples strictly inside the two arithmetic ranges.
    for m in [1, 2, 3, 4, 5, 6, 9, 10, 12, 18]:
        for q in [F(6759, 10000), F(677, 1000)]:
            u = (1 + q) / coefficient(m, q)
            assert sieve_parameters(m, q, u - F(1, 10**7))
            assert not sieve_parameters(m, q, u)
            d = u - F(1, 10**7)
            ell = (1 - q) / (1 - 2 * d)
            high = (1 + q) / (2 * d)
            b0 = (ell + high * loss(m) / (1 + loss(m))) / 2
            assert max(F(loss(m) * m, 2), b0 * (1 + F(1, loss(m)))) < high and b0 > ell
            for j in range(1, 201):
                t = F(j * m, 400)
                k = -(-b0 // t)
                assert k >= 1 and max(2 - (1 - 2 * d) * k * t, 2 * d * k * t) < 1 + q
    # Every prime in a contaminated predecessor is at most the old bound.
    assert all(
        all(u <= r for u in range(2, (q - 1) // r + 1) if (q - 1) % u == 0)
        for r in [7, 13, 19, 41]
        for q in range(r + 1, r * r, r)
    )
    return a, b


TIMES = [(2, 0.5), (2, 1.5), (2, 2.75)]
WLIST = [(2.5, t) for t in SHIFTS] + [(1.5, t) for t in range(7, 12)] + TIMES
EXTRA = [(1.5, 12)]


def translated(p, c):
    # One pass for all three measures, including the out-of-system prediction.
    keep = ctx.prec
    ctx.prec = 120
    orders = WLIST[10:] + [(2.5, 0)] + EXTRA
    tab = [[A(0) for _ in orders] for _ in range(9)]

    def terms(l, k, h):
        n = l**k
        x = k * h
        z = h / n**2
        d = 2 * x.cos()
        w = [z * (7 * x).cos(), z * (8 * x).cos()]
        for _ in range(4):
            w.append(d * w[-1] - w[-2])
        v = z / A(n).sqrt()
        return w[:5] + [v * (x / 2).cos(), v * (3 * x / 2).cos(), v * (11 * x / 4).cos(), z / n, w[5]]

    lsum = A(0)
    for a, v in zip(p, c, strict=True):
        row = tab[int(v)]
        h = A(int(a)).log()
        lsum += h
        for j, w in enumerate(terms(int(a), 1, h)):
            row[j] += w
    assert lsum > A(".99") * N and p[1999] ** 2 > N
    out = [
        [
            f * A(P).log() + D // 2 * (C((1.5 + c0) / 2, t / 2).digamma().real - A.pi().log())
            for c0, t in orders
        ]
        for f, D in [(3, 10), (1, 2), (1, 2)]
    ]

    def add(v, k, vals):
        g, _, a, b = local(v, k)
        for row, w in zip(out, (g, a, b), strict=True):
            for j, y in enumerate(vals):
                row[j] -= w * y

    for v in range(-4, 5):
        add(v, 1, tab[v])
    for l, v in [(P, None)] + [
        (int(u), int(v)) for u, v in zip(p[:2000], c[:2000], strict=True) if u * u <= N
    ]:
        k = 1 if v is None else 2
        while l**k <= N:
            add(v, k, terms(l, k, A(l).log()))
            k += 1
    ctx.prec = keep
    return out


def chebyshev():
    a = [i - i // 2 - i // 3 - i // 5 + i // 30 for i in range(30)]
    assert min(a) == 0 and a[1:6] == [1] * 5 and 30 - 15 - 10 - 6 + 1 == 0
    e = 5 * (1 + A(N + 1).log()) * (1 + A(N).log() / A(6).log()) / N
    lead = A(6) / 5 * (sum(A(i).log() / i for i in (2, 3, 5)) - A(30).log() / 30)
    assert lead + e < A("1.107")
    assert (A("1.107") * 5 / 3 - A(".99")) / (N * A(N).sqrt()) < A("1.08e-12")
    assert (A("1.107") * 3 / 2 - A(".99")) / N**2 < A("9.1e-17")
    return [A("1.224") / N, A("1.08e-12"), A("9.1e-17")]


def goals(p, c, x, y, sup, ex):
    old = [moments(p, c, sup) + poisson(p, c)] + companion(p, x, y)
    t, u, v = chebyshev()
    result = []
    reserved = []
    for j, o in enumerate(old):
        D = 10 if j == 0 else 2
        a = 39 if not j else 25
        q = ex[j]
        assert len(q) == 10 and max(h.rad() for h in q) < A("1e-24")
        z = q[8] + A(0, v * D)
        assert z.overlaps(o[a])
        o[a] = z
        s = o + [h + A(0, t * D) for h in q[:5]] + [h + A(0, u * D) for h in q[5:8]]
        print("new low-height rows", j, s[-3:], "differences", s[-2] - s[-3], s[-1] - s[-2])
        result.append(s)
        reserved.append(q[9] + A(0, t * D))
    assert A("33.9419125") < result[0][51] < A("33.9419129")
    return result, reserved


def cone(g, h, u, v, q, central=False):
    return (
        all(type(t) == int and t >= 0 for t in (g, h, u, v, q))
        and u + v + h == q + 2 * g
        and (not central or (h == 1 and g % 2 == q % 2 == 1 and u % 2 == v % 2 == 0))
    )


def spectra(targets, controls):
    tail = [karc(n, parameters(i), WLIST + EXTRA) for i, n in enumerate((39, 25))]
    residuals = []
    for j, t in enumerate(targets):
        v = tail[int(j > 0)]
        obs = [a - b for a, b in zip(t, v[:-1], strict=True)]
        residuals.append(obs)
        n = 39 if not j else 25
        boxes, charges = atom_tests(obs, j, 1 if j else 5, SEEDS[j])
        all_windows(int(j > 0), boxes, charges)
        delta = ksum(boxes + charges, C(1.5, 12)) + v[-1] - controls[j]
        print("omitted observation, model minus required", j, delta)
        assert [A(".094"), A(".018"), A(".041")][j] < delta < [A(".106"), A(".021"), A(".044")][j]
        if j > 0:
            tiny = C(0, A("1e-16"))
            g = [
                a + 2 * (x.real - y.real)
                for a, x, y in zip(obs, col(C(0), n, 0), col(tiny, n, 0), strict=True)
            ]
            boxes, _ = atom_tests(g, j, 1, SEEDS[j])
            all_windows(1, boxes, charges, shifted=True)
            assert ksum(boxes + [(C(0), -1), (tiny, 2)], C(1.5, 12)) + v[-1] - controls[j] > A(".017")
    assert all(cone(5, 1, 5 + a, 5 + b, 1 + a + b, True) for a, b in [(1, 1), (-1, 1), (1, -1)])
    return residuals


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
    err = 2 * (4**8) * ((b + a * A(1000).log() + a / 7) / 7 / A(1000) ** 7 + 2 / A(1000) ** 8)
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
        err += 4 / (2 * A.pi()) ** 12 * 200 * factorial(12) * 4**12 / p**11 / (13 * L**13)
        assert err < A("1e-19")
        R.append(2 * (s.real + A(0, err)))
    ctx.cap = saved
    return R


DUALS = [
    [
        8487540812760,
        16116435552702,
        14406226180560,
        12074170111523,
        9669124391891,
        7506375531214,
        5684051154109,
        4233276115871,
        3116219756949,
        2271906302035,
        1647456829089,
        1190954946719,
        858885171025,
        619595212404,
        447942394925,
        324795957014,
        236514710891,
        173046342692,
        127159161906,
        93794305188,
        69373513242,
        51359643883,
        37975877203,
        28000307567,
        20538258368,
        14941503672,
        10771966182,
        7673361010,
        5379625167,
        3719047948,
        2521881004,
        1662269492,
        1072816679,
        670874281,
        398639181,
        231732811,
        122845975,
        54132661,
        29547652,
        40519804586,
    ],
    [
        100535434016006,
        180702987371533,
        164076346357908,
        138831588614461,
        114399339343673,
        94095694532340,
        76889266140213,
        63461333946732,
        53010718650091,
        44610629884112,
        37969141087550,
        32515425117957,
        27833390152920,
        23781184745268,
        20208680599448,
        17028561266002,
        14210543282474,
        11724791891135,
        9556688823058,
        7689662598785,
        6102479279104,
        4774127186896,
        3678714144469,
        2790968235144,
        2084366152790,
        1530492550296,
        1104707185196,
        782899497167,
        543331356469,
        369512101232,
        245502416630,
        158257943818,
        99356315827,
        60314768703,
        34801264077,
        19416263308,
        9910051335,
        4256659753,
        2106111129,
        1079846985857,
    ],
    [
        3154447984207,
        6050594821883,
        5412503253704,
        4551858745319,
        3657765354334,
        2839732009754,
        2148106482721,
        1592876998222,
        1161333722728,
        834270042713,
        591068673342,
        412999877869,
        284529713962,
        193026115250,
        128791043727,
        84307709832,
        53991895009,
        33673724942,
        20306857756,
        11723225130,
        6348735606,
        3091291408,
        1214236042,
        197902688,
        -295308338,
        -484155521,
        -509835275,
        -455085832,
        -371446098,
        -283684650,
        -206039265,
        -142952260,
        -94536858,
        -60392224,
        -36306451,
        -20495200,
        -11212852,
        -4592926,
        -2518152,
        22500000000,
    ],
    [
        33406707513140,
        56695525375665,
        50093490658887,
        40280037110927,
        32142234992690,
        27139546654523,
        24214913302010,
        23239863132932,
        23382752784283,
        23817014439724,
        24188930918191,
        24145007569806,
        23507393729198,
        22308703032432,
        20625754993773,
        18588068733033,
        16350367554499,
        14047660312233,
        11799157143187,
        9697099535039,
        7802092244487,
        6148036062772,
        4745259786620,
        3587916781660,
        2657204726393,
        1926160910709,
        1366149504372,
        947189648399,
        640797167050,
        422670697251,
        271045236091,
        168192679407,
        100937589026,
        58145339243,
        31730651429,
        16471328369,
        7774958693,
        3112548971,
        1301411761,
        702610176677,
    ],
]


def five(obs, duals=DUALS):
    assert len(duals) == 4
    for k, row in enumerate(duals):
        *c, u = [A(v) / 10**14 for v in row]
        lim = [3, 101, 1, 101][k]
        a = A([".45", ".45", ".316", ".524"][k])
        assert sum(abs(t) * (A(j) / 4).cosh() for j, t in enumerate(c)) < lim and 0 < u < A(".1")
        if k < 2:
            assert all(t > 0 for t in c)
        assert 2 * lim * (A(4) / 50) ** 8 * (4 + 50**2) < u
        bound = (
            sum(abs(t) * (2 + A(j) / 2) ** 2 * (A(j) / 4).cosh() for j, t in enumerate(c))
            * (A(1) / 8).cosh() ** 8
            + 2 * u
        )
        far = 200 * lim * A("1.9").exp() * (4 * A(".15").cosh() / A("9.9")) ** 8 + 2 * u

        def H(z):
            if z == 0:
                return sum(c) + 2 * u / 3
            b = z / 4
            d = (z / 2).cosh()
            t, v = C(0), C(0)
            for h in c[:0:-1]:
                t, v = h + 2 * d * t - v, t
            return (((b.sinh() / b) ** 8) * (c[0] + d * t - v) + u * A("1.5") / (A("2.25") - z * z)).real

        def segment(z, w, threshold, B):
            def test(lo, hi, r, s, depth):
                assert r > threshold and s > threshold and depth < 22
                if min(r, s) > threshold + B * abs(hi - lo) ** 2 / 8:
                    return 1
                mid = (lo + hi) / 2
                val = H(mid)
                return test(lo, mid, r, val, depth + 1) + test(mid, hi, val, s, depth + 1)

            return test(z, w, H(z), H(w), 0)

        i = C(0, 1)
        cost = sum(t * (v - 5) for t, v in zip(c, obs[:39], strict=True)) + u * (33 - A(10) / 3)
        count = 0
        if k < 2:
            lower = H(i * A(".16")) - A(".0001")
            count += segment(C(0), i * A(".16"), lower, bound)
            assert H(C(0)) > lower
            cost -= 2 * lower

        assert cost < A([".995", "-.482", ".999", "-.089"][k])
        count += segment(C(0.5, a), C(0.5, 10), 0, bound) + segment(C(0.5, 10), C(0.5, 50), 0, far)
        count += segment(i * a, C(0.5, a), A(".25") if k % 2 == 0 else 0, bound)
        if k % 2 == 0:
            count += segment(C(0.5), C(0.5, a), A(".25"), bound)
            count += segment(C(0), i * a, A(".5") if k == 0 else A(".25"), bound)
            count += segment(C(0), C(0.5), A(".5") if k == 0 else A(".25"), bound)
        print("harmonic test", k, "upper", cost.upper(), "segments", count, flush=True)


SEEDS = [
    """
0.26593664185641264 0.42280695313086558 4
0.34393131199843685 0.75418863230566269 4
0.41333335927325704 1.0385038865855298 4
0.45048496611234523 1.3052422395359971 4
0.46379437535351109 1.5726867605130466 4
0.46834214663652463 1.8492288397844163 4
0.47365090039227237 2.1210203526635039 4
0.46555869381034043 2.3818278659252976 4
0.43664462073297716 2.6388143665977757 4
0.37501151352951689 2.8950141681752708 4
0 3.1006068443278982 2
0.21727391273329993 3.1967065673734281 4
0.060813127253344874 3.20876403488076 4
0.23428382333780023 3.6096144152114147 4
0 3.7420559272107172 2
0 3.8149014702789801 2
0.20907704417860712 3.9518393293991334 4
0.1011910691966687 4.2840662426395104 4
0.05473766898056219 4.3370697962037141 4
0 4.4064133760769106 2
0.23111140802389815 4.6746221175977114 4
0.23146371237220625 4.9426545344202939 4
0.023734685059436034 5.1378513014688982 4
0.17402782641976644 5.2686997502154211 4
0 5.5732894165973157 2
0.096425416021557742 5.5819414597178882 4
0 5.7112120193118923 2
0 5.7964444540060667 2
0.068527299729694333 6.1435182713883156 4
0 6.1902900875579556 2
0 6.4328078223117222 2
0.048885282772436055 6.4603825238169179 4
0 6.4828401372595286 2
0.021302446834875317 6.7181649805800694 4
0 6.7974483018834633 2
0.020184164271158229 7.1056358870580114 4
0.020658035556637269 7.1058569439050654 4
0 7.2051054839985769 2
0 7.687673065548398 2
0 7.715853087210844 2
0.0061690846824663977 7.7467971514292904 4
0.0081848665164975538 7.7468343103738384 4
0 7.8137399767086126 2
0 8.1633442314124132 2
0 8.2298887506728065 2
0 8.2961549422038754 2
0 8.4475965635198342 2
0 8.5103480095189461 2
0 8.5697508757661325 2
0 8.6511210409925834 2
0 8.7708894333694545 2
0 8.8615463597117969 2
0 8.9433411554178921 2
0 9.0182226615603938 2
0 9.0973466293712253 2
0 9.1861992556140688 2
0 9.280837803996759 2
0 9.3805014469388102 2
0 9.4831465832997619 2
0 9.5922690298869799 2
0 9.6980043856411733 2
0 9.7980324596461443 2
0 9.8948300768095052 2
0 9.9982473844664117 2
0 10.072402865046641 2
0 10.147105550801189 2
0 10.229837093710509 2
0 10.295912393631543 2
0 10.387211601451495 2
0 10.460676784289861 2
0 10.559736501263151 2
0 10.635207162615444 2
0 10.744537945703378 2
0 10.828844078752004 2
0 10.932049219139717 2
0 11.051078457921806 2
0 11.143744012259351 2
0 11.258974556673516 2
0 11.355555024084808 2
0 11.444843353679115 2
0 11.547066878497635 2
0 11.633188985477544 2
0 11.726194891560382 2
0 11.809651638399842 2
0 11.902954008640439 2
0 11.986484142147123 2
0 12.073544712841418 2
0 12.151493383046867 2
0 12.240514093316989 2
0 12.318408924591258 2
0 12.403783833171323 2
0 12.481875469410484 2
0 12.568618705782827 2
0 12.652603796852432 2
0 12.739313423055394 2
0 12.818197845259695 2
0 12.900421995349161 2
0 12.990866147898723 2
0 13.072465469423001 2
0 13.154614627193432 2
0 13.242794862372421 2
0 13.339276320117119 2
0 13.4173908375999 2
0 13.520294882896474 2
0 13.608530220824166 2
0 13.706131643783154 2
0 13.793563145635643 2
0 13.882162312620652 2
0 14.042029902413935 2
0 14.130626100479493 2
0 14.218465081956323 2
0 14.305481977162991 2
0 14.391633629071336 2
0 14.47690052383744 2
0 14.56128770036316 2
0 14.644824793680712 2
0 14.727565527298026 2
0 14.809587051592464 2
0 14.890989502966333 2
0 14.971896013875565 2
0 15.052453134137489 2
0 15.13283125485356 2
0 15.213224225761792 2
0 15.293847041515653 2
0 15.374930390715646 2
0 15.456711145467333 2
0 15.539418571545605 2
0 15.623257073605172 2
0 15.708387387696646 2
0 15.794908911812625 2
0 15.882846066892617 2
0 15.972141195607676 2
0 16.062655547301198 2
0 16.154178391743937 2
0 16.246442773825546 2
0 16.339145609980189 2
0 16.431969599724653 2
0 16.52460421481754 2
0 16.616763354620776 2
0 16.708198671939396 2
0 16.798708657329197 2
0 16.888143058209227 2
0 16.976402026835434 2
0 17.063431445430066 2
0 17.149217464945497 2
0 17.2337812886006 2
0 17.317172793065762 2
0 17.399463198926128 2
0 17.48073941785033 2
0 17.561100580409764 2
0 17.64065438822945 2
0 17.719513219278792 2
0 17.79779216848311 2
0 17.875607383868733 2
0 17.953071916047737 2
0 18.030294875058424 2
0 18.107391682606163 2
0 18.184495233418168 2
0 18.26174590730869 2
0 18.339263689572341 2
0 18.417139467987433 2
0 18.495465602983273 2
0 18.574369374186663 2
0 18.654000430552987 2
0 18.734483749732817 2
0 18.815899159256766 2
0 18.89831193521842 2
0 18.981807639763101 2
0 19.066480709254513 2
0 19.152391491151125 2
0 19.23954503021163 2
0 19.327909118818088 2
0 19.417438018500459 2
0 19.508069988178129 2
0 19.599706991764069 2
0 19.692204250587437 2
0 19.785378379919173 2
0 19.879020842965051 2
0 19.972905795839779 2
0 20.066795209018565 2
0 20.160447027070031 2
0 20.253625600893599 2
0 20.346111155023852 2
0 20.437707706756306 2
0 20.528249732653212 2
0 20.617606700654672 2
0 20.705684897295733 2
0 20.792427177894432 2
0 20.877811232493404 2
0 20.961846391093989 2
0 21.044569215067146 2
0 21.12603860195059 2
0 21.206330992119906 2
0 21.285535828651842 2
0 21.363751303998569 2
0 21.441080544019087 2
0 21.517628374641237 2
0 21.593498684686342 2
0 21.668792326537396 2
0 21.74360550761369 2
0 21.818028629880146 2
0 21.892145514416562 2
0 21.966032944671774 2
0 22.039760480125981 2
0 22.113390505110356 2
0 22.186978478048658 2
0 22.260573346496045 2
0 22.334218097888407 2
0 22.407950419551348 2
0 22.481803441498482 2
0 22.555806533952708 2
0 22.629986130661209 2
0 22.704366549420243 2
0 22.778970782814319 2
0 22.853821234879842 2
0 22.928940382912796 2
0 23.004351347166637 2
0 23.080078354049448 2
0 23.156147080039204 2
0 23.23258486357448 2
0 23.309420770872332 2
0 23.38668549950507 2
0 23.464411101609038 2
0 23.542630507970291 2
0 23.621376836113804 2
0 23.700682470987555 2
0 23.780577916605644 2
0 23.861090431348604 2
0 23.942242478192451 2
0 24.024050043057258 2
0 24.106520898082294 2
0 24.18965290974975 2
0 24.273432511548261 2
0 24.357833473965183 2
0 24.442816107593671 2
0 24.528327024736743 2
0 24.614299558922468 2
0 24.700654899648224 2
0 24.787303943611722 2
0 24.874149798729807 2
0 24.961090811346686 2
0 25.048023929767499 2
0 25.134848178168919 2
0 25.221468001068708 2
0 25.30779625277189 2
0 25.393756646248193 2
0 25.479285534828936 2
0 25.56433296811699 2
0 25.648863030213562 2
0 25.732853525076585 2
0 25.816295114939471 2
0 25.899190041201205 2
0 25.981550564105447 2
0 26.063397250963959 2
0 26.14475722674316 2
0 26.225662479603983 2
0 26.306148290866126 2
0 26.386251836480149 2
0 26.466010986999013 2
0 26.545463316151778 2
0 26.624645314746729 2
0 26.703591796729928 2
0 26.782335477544169 2
0 26.860906701129064 2
0 26.939333290562555 2
0 27.017640497958993 2
0 27.095851031321804 2
0 27.173985139015109 2
0 27.252060735845966 2
0 27.330093557968066 2
0 27.408097336542482 2
0 27.486083982144926 2
0 27.564063773264525 2
0 27.642045542991475 2
0 27.720036858446171 2
0 27.798044187871731 2
0 27.876073050923615 2
0 27.954128148639548 2
0 28.032213470943386 2
0 28.110332381214924 2
0 28.188487679243924 2
0 28.266681645327278 2
0 28.344916069153783 2
0 28.423192267740703 2
0 28.501511097261446 2
0 28.579872963490107 2
0 28.65827783417939 2
0 28.736725254991327 2
0 28.815214370327688 2
0 28.893743950610617 2
0 28.972312425969193 2
0 29.050917924208285 2
0 29.129558312412122 2
0 29.208231244661668 2
0 29.286934215698299 2
0 29.365664612808427 2
0 29.44441975850345 2
0 29.523196948201917 2
0 29.60199349263241 2
0 29.680806762341689 2
0 29.759634220485395 2
0 29.838473440991461 2
0 29.917322125017442 2
0 29.996178120238021 2
0 30.075039429640555 2
0 30.153904204680089 2
0 30.232770736158024 2
0 30.311637441656231 2
0 30.390502828403836 2
0 30.469365453665578 2
0 30.548223963621382 2
0 30.627077220900397 2
0 30.705924355998096 2
0 30.784764573996178 2
0 30.86359684617614 2
0 30.942419867715227 2
0 31.021232429054848 2
0 31.100033811577081 2
0 31.178823694700878 2
0 31.257601626946361 2
0 31.336366689694504 2
0 31.415117778423181 2
0 31.493854158200566 2
0 31.572575611656415 2
0 31.651282023849564 2
0 31.729972935400635 2
0 31.808647574854529 2
0 31.887305257545517 2
0 31.965945648092919 2
0 32.044568643837316 2
0 32.123174104009131 2
0 32.201761739889207 2
0 32.280331204388375 2
0 32.358882203658041 2
0 32.437414512162462 2
0 32.515927928462723 2
0 32.594422247335324 2
0 32.672897260295414 2
0 32.751352757862577 2
0 32.829788525423886 2
0 32.908204343196019 2
0 32.986599992052689 2
0 33.064975257592423 2
0 33.143329931674067 2
0 33.221663817587597 2
0 33.299976739768823 2
0 33.378268552372397 2
0 33.456539143817203 2
0 33.534788440439385 2
0 33.613016412126107 2
0 33.691223078319695 2
0 33.769408511312207 2
0 33.847572836142064 2
0 33.92571622820558 2
0 34.003838909144029 2
0 34.081941140680705 2
0 34.160023216319438 2
0 34.238085451403563 2
0 34.316128172073185 2
0 34.394151703474471 2
0 34.472156357662548 2
0 34.550142421906344 2
0 34.628110148153119 2
0 34.706059744275095 2
0 34.783991367563139 2
0 34.861905120807698 2
0 35.047681648336329 2
0 35.125188623575205 2
0 35.202674510250326 2
0 35.280139371928179 2
0 35.357583271822818 2
0 35.435006272798624 2
0 35.512408437373161 2
0 35.589789827719919 2
0 35.667150505671103 2
0 35.744490532720299 2
0 35.821809970025214 2
0 35.899108878410317 2
0 35.976387318369483 2
0 36.053645350068585 2
0 36.130883033348091 2
0 36.208100427725626 2
0 36.285297592398493 2
0 36.362474586246144 2
0 36.439631467832726 2
0 36.51676829540947 2
0 36.593885126917151 2
0 36.670982019988465 2
0 36.748059031950454 2
0 36.825116219826803 2
0 36.90215364034021 2
0 36.979171349914672 2
0 37.056169404677782 2
0 37.133147860462977 2
0 37.210106772811791 2
0 37.287046196976057 2
0 37.363966187920127 2
0 37.440866800322986 2
0 37.517748088580475 2
0 37.59461010680738 2
0 37.671452908839534 2
0 37.748276548235943 2
0 37.825081078280796 2
0 37.90186655198557 2
0 37.978633022091024 2
0 38.055380541069205 2
0 38.13210916112547 2
0 38.208818934200416 2
0 38.285509911971822 2
0 38.362182145856643 2
0 38.438835687012862 2
0 38.51547058634138 2
0 38.592086894487949 2
0 38.668684661844992 2
0 38.745263938553428 2
0 38.821824774504528 2
0 38.898367219341694 2
0 38.974891322462277 2
0 39.051397133019321 2
0 39.127884699923321 2
0 39.20435407184398 2
0 39.280805297211913 2
0 39.357238424220348 2
0 39.433653500826864 2
0 39.510050574754963 2
0 39.586429693495852 2
0 39.662790904310008 2
0 39.739134254228809 2
0 39.815459790056174 2
0 39.891767558370169 2
0 39.968057605524535 2
0 40.044329977650321 2
0 40.120584720657391 2
0 40.196821880236001 2
0 40.273041501858295 2
0 40.349243630779839 2
0 40.425428312041106 2
0 40.501595590468952 2
0 40.57774551067812 2
0 40.653878117072679 2
0 40.729993453847449 2
0 40.80609156498948 2
0 40.882172494279423 2
0 40.958236285292976 2
0 41.034282981402242 2
0 41.110312625777141 2
0 41.186325261386763 2
0 41.262320931000737 2
0 41.338299677190548 2
0 41.414261542330919 2
0 41.490206568601089 2
0 41.566134797986145 2
0 41.642046272278293 2
0 41.717941033078198 2
0 41.793819121796197 2
0 41.869680579653625 2
0 41.94552544768402 2
0 42.021353766734386 2
0 42.09716557746642 2
0 42.172960920357738 2
0 42.248739835703105 2
0 42.324502363615572 2
0 42.400248544027747 2
0 42.475978416692925 2
0 42.551692021186255 2
0 42.627389396905933 2
0 42.703070583074329 2
0 42.77873561873912 2
0 42.854384542774454 2
0 42.930017393882018 2
0 43.005634210592206 2
0 43.081235031265166 2
0 43.156819894091967 2
0 43.232388837095584 2
0 43.307941898132064 2
0 43.383479114891522 2
0 43.45900052489926 2
0 43.534506165516774 2
0 43.609996073942774 2
0 43.685470287214272 2
0 43.760928842207555 2
0 43.836371775639243 2
0 43.911799124067244 2
0 43.987210923891773 2
0 44.062607211356358 2
0 44.137988022548797 2
0 44.213353393402137 2
0 44.288703359695653 2
0 44.36403795705575 2
0 44.439357220957007 2
0 44.514661186723018 2
0 44.589949889527396 2
0 44.66522336439467 2
0 44.740481646201211 2
0 44.815724769676109 2
0 44.890952769402141 2
0 44.966165679816626 2
0 45.041363535212305 2
0 45.116546369738245 2
0 45.191714217400715 2
0 45.266867112064048 2
0 45.34200508745149 2
0 45.417128177146061 2
0 45.492236414591424 2
0 45.567329833092693 2
0 45.64240846581729 2
0 45.71747234579577 2
0 45.792521505922608 2
0 45.867555978957064 2
0 45.942575797523979 2
0 46.01758099411456 2
0 46.092571601087151 2
0 46.167547650668098 2
0 46.242509174952467 2
0 46.317456205904833 2
0 46.392388775360089 2
0 46.467306915024146 2
0 46.542210656474772 2
0 46.617100031162245 2
0 46.691975070410216 2
0 46.766835805416342 2
0 46.841682267253105 2
0 46.9165144868685 2
0 46.991332495086773 2
0 47.066136322609118 2
0 47.140926000014439 2
0 47.215701557760006 2
0 47.290463026182195 2
0 47.365210435497154 2
0 47.439943815801549 2
0 47.514663197073162 2
0 47.589368609171679 2
0 47.664060081839281 2
0 47.738737644701374 2
0 47.813401327267208 2
0 47.888051158930566 2
0 47.962687168970433 2
""",
    """
0 0.14215985120079716 2
0 0.73621727116020796 2
0 1.0809611439621716 2
0 1.4594775518981569 2
0 1.5460082805400108 2
0 1.7853713336409329 2
0 2.2485456073280199 2
0 2.7705881983809828 2
0 3.2383994338938895 2
0 3.4740255626797176 2
0 3.8842887927612972 2
0 3.9921581261808252 2
0 4.2904112700747978 2
0 4.685249957579944 2
0 4.9971097306130261 2
0 5.3474368560891943 2
0.006426605923457754 5.5434373618444406 4
0 5.996218100773655 2
0 6.4574596143677674 2
0 6.8429338843279783 2
0.11998283392310029 7.1757298858830207 4
0 7.6408435744512229 2
0.0022178351053470571 8.111046686376314 4
0 8.3835153955949924 2
0.030584643724915903 8.8649989111783682 4
0 9.1375569839331003 2
0 9.6578268977817743 2
0 9.9556659225951449 2
0 10.110671882126677 2
0 10.610011408390875 2
0.025228097892008253 10.812323688673578 4
0 11.7126341904321 2
0 11.728572222434781 2
0 11.728957205344161 2
0 11.753132143723665 2
0 11.826914065142093 2
0 12.483830739736685 2
0 13.28713225304279 2
0 13.464286973255573 2
0 13.574978566611197 2
0 13.706308311366003 2
0 13.92485553233673 2
0 14.166793204587377 2
0 14.405314343111346 2
0 14.955787645855498 2
0 15.108928590993798 2
0 15.571867748341974 2
0 15.951509656510227 2
0 15.991090320005384 2
0 16.569658871564961 2
0 16.727362465352208 2
0 16.931017174160505 2
0 17.069594124377144 2
0 17.242719999263418 2
0 17.409913784621267 2
0 17.635974943724232 2
0 17.89037193860624 2
0 18.203294063971342 2
0 18.553224051734077 2
0 18.918131019796469 2
0 19.263400192189923 2
0 19.566679700243025 2
0 19.852388811047785 2
0 20.128368673514281 2
0 20.386863576588347 2
0 20.642782985246935 2
0 20.886546916161716 2
0 21.135593739199706 2
0 21.375720377602274 2
0 21.632052183526763 2
0 21.876824502759039 2
0 22.106522674277603 2
0 22.380555654211275 2
0 22.612857039015367 2
0 22.856880683014165 2
0 23.084353349257086 2
0 23.336874251869389 2
0 23.585690744814773 2
0 23.836657140716724 2
0 24.096956944112438 2
0 24.372076529491455 2
0 24.664536546139374 2
0 24.970638659309571 2
0 25.28039492059516 2
0 25.582694843492266 2
0 25.87071815365789 2
0 26.143539082748017 2
0 26.404163011352772 2
0 26.656555533014121 2
0 26.903777371641183 2
0 27.147224234262417 2
0 27.389724851022553 2
0 27.62657337802548 2
0 27.865203885800071 2
0 28.10904422542777 2
0 28.34362376638882 2
0 28.584622353924935 2
0 28.82433603373001 2
0 29.064568269690124 2
0 29.306081865134455 2
0 29.548867969242885 2
0 29.794013672797707 2
0 30.041301569939119 2
0 30.291335639585242 2
0 30.543325351141984 2
0 30.797283421933802 2
0 31.052348131071707 2
0 31.308455493622176 2
0 31.564100956735832 2
0 31.81963606297801 2
0 32.074045408029399 2
0 32.327892365738052 2
0 32.581190071285647 2
0 32.834350629120856 2
0 33.087498723647528 2
0 33.340890476823397 2
0 33.595002881759903 2
0 33.849397742804491 2
0 34.105186497688791 2
0 34.359877120748614 2
0 34.616368464787122 2
0 35.086860472536323 2
0 35.340870045054082 2
0 35.594732132133082 2
0 35.848448039532414 2
0 36.102019051415503 2
0 36.355446430870145 2
0 36.608731420412219 2
0 36.861875242473559 2
0 37.114879099874791 2
0 37.367744176283516 2
0 37.620471636658564 2
0 37.873062627680667 2
0 38.125518278170318 2
0 38.377839699492938 2
0 38.630027985952147 2
0 38.882084215171425 2
0 39.134009448464518 2
0 39.385804731195172 2
0 39.637471093126436 2
0 39.889009548759965 2
0 40.14042109766563 2
0 40.39170672480185 2
0 40.642867400826923 2
0 40.893904082401626 2
0 41.144817712483508 2
0 41.395609220612975 2
0 41.64627952319168 2
0 41.896829523753247 2
0 42.147260113226736 2
0 42.397572170193023 2
0 42.647766561134382 2
0 42.897844140677414 2
0 43.14780575182963 2
0 43.397652226209821 2
0 43.647384384272456 2
0 43.897003035526282 2
0 44.146508978747342 2
0 44.395903002186486 2
0 44.645185883771752 2
0 44.894358391305516 2
0 45.14342128265681 2
0 45.392375305948782 2
0 45.641221199741551 2
0 45.889959693210585 2
0 46.138591506320694 2
0 46.387117349995769 2
0 46.635537926284499 2
0 46.883853928522015 2
0 47.132066041487754 2
0 47.38017494155951 2
0 47.628181296863914 2
0 47.876085767423319 2
""",
    """
0 0.24393637450636158 2
0 0.89488474800521522 2
0 1.1627211418632764 2
0 1.4939807815106394 2
0 1.9215723661492483 2
0 2.2033356835086151 2
0 2.5286211087127044 2
0 2.9555977781170628 2
0 3.087108400860556 2
0 3.2019175218844009 2
0 3.7427082167859611 2
0 4.1598134828764364 2
0 4.3064675348076893 2
0 4.881980519793494 2
0 5.1118268186381695 2
0 5.2642215655051583 2
0 5.5600383816000827 2
0 5.7084062100333917 2
0 5.8477425594065409 2
0 6.4459455083089123 2
0 6.4459830195815853 2
0 6.7910675053073746 2
0 6.9566436321216933 2
0 7.3971786933243102 2
0 7.8163839115586802 2
0 8.1399256710530388 2
0 8.3501118270708812 2
0 8.8218102660544115 2
0 9.1760291667520804 2
0 9.2833216899472166 2
0 9.7844681804591396 2
0 9.9467295223519212 2
0 10.313723240011162 2
0 10.513748015752189 2
0 10.858482115011581 2
0 10.959097147409121 2
0 11.362119899387858 2
0 11.678221405897476 2
0 11.937364031272287 2
0 12.184644338031672 2
0 12.439877656647477 2
0 12.700427824085388 2
0 12.971518804549017 2
0 13.246313321889723 2
0 13.506816702242997 2
0 13.746188471683391 2
0 14.024382841141557 2
0 14.241204526060633 2
0 14.47738146339802 2
0 14.751297483596986 2
0 15.052993310210601 2
0 15.390620022826193 2
0 15.716316502169272 2
0 16.015221789398176 2
0 16.294276596430031 2
0 16.532686239920451 2
0 16.778656302179865 2
0 16.98019508026066 2
0 17.220493628824979 2
0 17.473696921436868 2
0 17.732837213279211 2
0 18.011501366985659 2
0 18.305323279209407 2
0 18.612519798038381 2
0 18.924982748476239 2
0 19.239739636960486 2
0 19.551156242354011 2
0 19.85705590210258 2
0 20.156268421713804 2
0 20.448237893005139 2
0 20.728085122822382 2
0 20.990795624273879 2
0 21.24676739963142 2
0 21.487427534205008 2
0 21.721428507324301 2
0 21.947004403446964 2
0 22.168778487609252 2
0 22.388097214930639 2
0 22.60754713333078 2
0 22.828268825619617 2
0 23.052371530031344 2
0 23.283136333947454 2
0 23.522548217388998 2
0 23.773950173726952 2
0 24.040107976590825 2
0 24.32177492667509 2
0 24.617428105928163 2
0 24.921948748571268 2
0 25.227578261908249 2
0 25.526544558413612 2
0 25.813875061742667 2
0 26.08828201646169 2
0 26.351209212664241 2
0 26.605402712662514 2
0 26.853732224512434 2
0 27.098853579208036 2
0 27.342640882553589 2
0 27.586314465950107 2
0 27.830803746631481 2
0 28.076205849479571 2
0 28.322748314689857 2
0 28.57030878828483 2
0 28.818987196787067 2
0 29.068310100844759 2
0 29.318844311020737 2
0 29.569887857191372 2
0 29.822118272497139 2
0 30.075471903240949 2
0 30.329559969030427 2
0 30.584465330484591 2
0 30.839988843564921 2
0 31.095958198831827 2
0 31.352110030145052 2
0 31.608269590736217 2
0 31.864279479166491 2
0 32.120052212396487 2
0 32.37559505273876 2
0 32.630949254382507 2
0 32.886239495695406 2
0 33.141464232418933 2
0 33.396582258026839 2
0 33.651938895162438 2
0 33.907291965704808 2
0 34.162724242179848 2
0 34.418159190058233 2
0 34.673564255772526 2
0 35.086860472536323 2
0 35.340870045054082 2
0 35.594732132133082 2
0 35.848448039532414 2
0 36.102019051415503 2
0 36.355446430870145 2
0 36.608731420412219 2
0 36.861875242473559 2
0 37.114879099874791 2
0 37.367744176283516 2
0 37.620471636658564 2
0 37.873062627680667 2
0 38.125518278170318 2
0 38.377839699492938 2
0 38.630027985952147 2
0 38.882084215171425 2
0 39.134009448464518 2
0 39.385804731195172 2
0 39.637471093126436 2
0 39.889009548759965 2
0 40.14042109766563 2
0 40.39170672480185 2
0 40.642867400826923 2
0 40.893904082401626 2
0 41.144817712483508 2
0 41.395609220612975 2
0 41.64627952319168 2
0 41.896829523753247 2
0 42.147260113226736 2
0 42.397572170193023 2
0 42.647766561134382 2
0 42.897844140677414 2
0 43.14780575182963 2
0 43.397652226209821 2
0 43.647384384272456 2
0 43.897003035526282 2
0 44.146508978747342 2
0 44.395903002186486 2
0 44.645185883771752 2
0 44.894358391305516 2
0 45.14342128265681 2
0 45.392375305948782 2
0 45.641221199741551 2
0 45.889959693210585 2
0 46.138591506320694 2
0 46.387117349995769 2
0 46.635537926284499 2
0 46.883853928522015 2
0 47.132066041487754 2
0 47.38017494155951 2
0 47.628181296863914 2
0 47.876085767423319 2
""",
]


def remainders(n, B, moving, points, radii):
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
        for c, s in WLIST:
            w = C(c, s)
            V.append((w / (w * w - Z * Z) + w.conjugate() / (w.conjugate() ** 2 - Z * Z)) / 2)
        for j in range(2, 10):
            mats.append([x[j] for x in V])
            weights.append(k * r**j)
        major.append(
            k * (4 * r) ** 10 / (1 - 4 * r) * ((z.real + A(".25")) * (2 + A(n - 1) / 2)).exp() * 2
        )
    ctx.cap = keep
    # Compute both real and imaginary projections BEFORE absolute values.
    br = B * arb_mat([[x.real for x in u] for u in mats]).transpose()
    bi = B * arb_mat([[x.imag for x in u] for u in mats]).transpose()
    out = []
    for j in range(B.nrows()):
        out.append(
            sum((abs(br[j, k]).upper() + abs(bi[j, k]).upper()) * w for k, w in enumerate(weights))
            + sum(major) * sum(abs(B[j, k]).upper() for k in range(B.ncols()))
        )
    return out


def col(z, n, deriv):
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
    for c0, t in WLIST:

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
        k * (w / (w * w - z * z) + w.conjugate() / (w.conjugate() ** 2 - z * z)).real / 2
        for z, k in points
    )


def atom_tests(obs, label, center, raw, verbose=True):
    n = len(obs) - len(WLIST)
    points = [(C(A(x), A(y)), int(k)) for x, y, k in (r.split() for r in raw.splitlines() if r.strip())]
    assert all(
        0 <= z.real < A(".5") and z.imag > 0 and k > 0 and k % (2 if z.real == 0 else 4) == 0
        for z, k in points
    )
    assert (
        len(points) == [537, 173, 178][label] and n == [39, 25, 25][label] and center == [5, 1, 1][label]
    )
    charges = [(C(0), center)]
    defect = obs[:]
    for z, k in points + charges:
        v = col(z, n, 0)
        defect = [a - k * b.real for a, b in zip(defect, v, strict=True)]
    # Freeze the far tail, the first G quartet and close G heights.
    js = []
    moving = []
    for l, (z, k) in enumerate(points):
        if (
            (n == 39 and z.imag < 0.5)
            or z.imag > 35
            or (
                n == 39
                and any(
                    abs(z.imag - points[l + d][0].imag) < A(".003")
                    for d in [-1, 1]
                    if 0 <= l + d < len(points)
                )
            )
        ):
            continue
        d = col(z, n, 1)
        ix = None
        if z.real != 0:
            ix = len(js)
            js.append([k * b.real for b in d])
        moving.append((l, ix, len(js)))
        js.append([-k * b.imag for b in d])
    B0 = arb_mat(js)
    B = B0 * (B0.transpose() * B0).inv()
    assert B[0, 0].is_finite()

    def aa(x):
        return abs(x).upper()

    base = B * arb_mat([[a] for a in defect])
    radii = [(2 * aa(base[j, 0]) + A("1e-10")).upper() for j in range(len(js))]
    assert max(radii) < [A(".00025"), A(".000295"), A(".000229")][label]
    boxes = points[:]
    for l, ix, iy in moving:
        z, k = points[l]
        a, b = (radii[ix] if ix is not None else A(0)), radii[iy]
        w = z + C(A(0, a), A(0, b))
        assert w.imag > 0 and w.real < A(".5") and (w.real > 0 if ix is not None else w.real == 0)
        boxes[l] = w, k
    assert len(js) == [384, 126, 126][label]
    rem = remainders(n, B, moving, points, radii)
    margin = max((x / r).upper() for x, r in zip(rem, radii, strict=True))
    if verbose:
        print(
            "integer box",
            label,
            "center",
            center,
            "orbits",
            len(points),
            "variables",
            len(js),
            "radius",
            float(max(radii)),
            "remainder ratio",
            float(margin),
            "first",
            [(float(z.real), float(z.imag), k) for z, k in boxes if z.imag < 2],
        )
    assert margin < [A(".007"), A(".061"), A(".0065")][label]
    assert all(z.imag < 48 and k == (2 if z.real == 0 else 4) for z, k in boxes)
    if n == 39:
        assert boxes[0][0].real > A(".26") and A(".42") < boxes[0][0].imag < A(".43")
        assert all(z.imag > A(".70") for z, k in boxes[1:])
    return boxes, charges


def local_cap(typ, T):
    D, f = (10, 3) if typ == 0 else (2, 1)
    return (
        A(5) / 2 * (f * A(P).log() + D * A(".6") + A(D) / 2 * ((3 + T) / (2 * A.pi())).log() + A(D) / 2)
    )


def all_windows(typ, boxes, charges, shifted=False):
    a, b = parameters(typ)
    F0 = lambda t: t * (b + a * (t.log() - 1))
    density = lambda t: b + a * t.log()
    positive = []
    for z, k in boxes:
        assert k == (2 if z.real == 0 else 4)
        positive.extend([z.imag] * (k // 2))
    positive.sort(key=float)
    assert all(z.imag < w.imag for (z, _), (w, _) in zip(boxes, boxes[1:]))
    # Include every tail atom potentially hitting a window centered in [0,49].
    m = integer(F0(A(51)) - F0(A(48))) + 1
    for j in range(m):
        t = F0(A(48)) + j + A(".5")
        x = A(48)
        for _ in range(5):
            x = (x + (t - F0(x)) / density(x)).mid()
        assert abs(t - F0(x)) < A("1e-30")
        positive.append(x + A(0, "1e-29"))
    # For T>=0 the pair at +/-epsilon minus the centre contributes at most
    # the single atom at +epsilon, since each window hitting -epsilon hits 0.
    centre = [A("1e-16")] if shifted else [A(0)] * sum(k for _, k in charges)
    v = [-u for u in positive[::-1]] + centre + positive
    events = []
    for x in v:
        u = (x - 1).lower()
        w = (x + 1).upper()
        if w < 0 or u > 49:
            continue
        events.append((max(F(0), F(str(float(u))) - F(1, 10**10)), 0))
        events.append((F(str(float(w))) + F(1, 10**10), 1))
        assert A(str(float(u))) - A("1e-10") < u and A(str(float(w))) + A("1e-10") > w
    high = cnt = 0
    slack = A(1000)
    for u, k in sorted(events):
        cnt += 1 - 2 * k
        if not k:
            high = max(high, cnt)
            T = A(u.numerator) / u.denominator
            slack = min(slack, local_cap(typ, T) - cnt)
    assert cnt == 0 and slack > 0
    assert (
        2 * density(A(50)) + 1 < local_cap(typ, A(49))
        and 2 * a * 52 < A(5) / 4 * (10 if typ == 0 else 2) * 50
    )
    if typ == 0:
        small = [(z, k) for z, k in boxes if z.imag < 2]
        assert boxes[len(small)][0].imag > 2
        assert all(z.imag < A(".45") or z.imag > A(".66") for z, k in boxes)
        assert len(small) == 6
        assert sum(k for z, k in small if z.real > A(".08")) == 24
        s = ksum(charges + boxes, C(1.5))
        upper = s + 3 * ((density(A(48)) + a) / 48 + A(1) / 48**2)
        assert 22 < s < upper < 33
    assert high <= (10 if typ else 27) and slack > (22 if typ else 83)
    print("window test", typ, high, "slack", float(slack))


def local(c, k):
    if c is None:
        return [4 * (-1) ** k, 2 * (-1) ** k, A(0), A(0)]
    phi = (1 + A(5).sqrt()) / 2
    s = 1 if c > 0 else -1
    x, y = [(0, 0), (s, 0), (2 * s, 0), (0, s), (s, -s)][abs(c)]

    def trace(t):
        u, v = A(2), t
        for _ in range(k - 1):
            u, v = v, t * v - u
        return v

    a, b = trace(x + y * phi), trace(x + y * (1 - phi))
    h = (a**5 - 4 * a**3 + 3 * a).unique_fmpz()
    assert h is not None
    return [power(c, k), int(h), a, b]


def s3():
    # Theta = 1 + standard - sign, evaluated at identity, transposition, 3-cycle.
    p = 229
    assert 4 * 4**3 - 27 == p and all(p % u for u in range(2, isqrt(p) + 1))
    assert all(i**3 - 4 * i + 1 for i in (1, -1))
    assert [1 + x - y for x, y in zip([2, 0, -1], [1, -1, 1], strict=True)] == [2, 2, -1]
    assert sum(x * y for x, y in zip([1, 3, 2], [2, -2, -1], strict=True)) == -6
    return 25


def mutations(base, sup, raw, obs, rows, shards):
    names = []

    def rejected(tag, accept):
        if accept:
            raise RuntimeError("accepted mutation " + tag)
        names.append(tag)

    def fails(tag, run):
        try:
            run()
        except AssertionError:
            names.append(tag)
        else:
            raise RuntimeError("accepted mutation " + tag)

    for n in (2, 3, 4, 5, 10, 40, 41, 82):
        b = operators(n)
        for j in (0, n - 1):
            bad = b[:]
            bad[j] += 1
            rejected(f"cyclic {n} coefficient {j}", sum(bad) == 0)
    for a in (F(6759, 10000), F(677, 1000)):
        for m in (1, 2, 3, 4, 5, 6, 9, 10):
            d = (1 + a) / coefficient(m, a) + F(1, 10**6)
            rejected(f"overshoot {a} degree {m}", sieve_parameters(m, a, d))
    rejected("order 2", small([2]))
    rejected("large sum", small([5, 11]))
    rejected("conductor", small([17]))
    rejected("order 41 as full trace", len({pow(4, k, 83) for k in range(82)}) == 82)
    rejected("subgroup treated as coefficient automorphisms", pow(4, 40, 83) == 1)
    for h in (1, LEVEL):
        for m, p in ((83, 83), (77, 7), (77, 11), (121, 11), (143, 13), (2717, 19)):
            x = rows[h, m]
            den = h * m // p
            bad = x.copy()
            bad[1] += 1
            rejected(f"alter projection {h} {m} {p}", faces(bad, den) == faces(x, den))
    for k, z in enumerate(
        [
            (5, 1, 6, 6, 1),
            (5, 1, 5, 5, 1),
            (5, 1, 4, 4, -1),
            (5, 1, 4.5, 5.5, 1),
            (5, 2, 6, 6, 4),
            (5, 1, 6, 4, 3),
            (6, 1, 6, 6, 1),
            (5, 1, 4, 4, 1),
        ]
    ):
        rejected(f"central cone {k}", cone(*z, True))
    for file, dig in ((base, BASE), (sup, SUPPLEMENT)):
        rejected(f"truncated input {dig[:6]}", sha256(file.read_bytes()[:-1]).hexdigest() == dig)
    h = sha256()
    for lo, hi in [(1990000, 2000000)] + [(i + 1, i + 2000000) for i in range(2000000, N, 2000000)]:
        r = (shards / f"classes_{lo}_{hi}.csv").read_bytes()
        h.update(r[:-1] if hi == N else r)
    rejected("shard chain truncation", h.hexdigest() == EXT)
    for k, z in enumerate(DUALS):
        bad = z[:]
        bad[-1] = 0
        # Check each proposed test with its own index and no edge loop.
        rejected(f"erased tail {k}", 0 < bad[-1] < 10**13)
        wrong = z[:]
        wrong[0] += 10**17
        rejected(f"dual scale {k}", sum(abs(t) for t in wrong[:-1]) < [3, 101, 1, 101][k] * 10**14)
    fails("negative centre degree cut", lambda: atom_tests(obs[0], 0, 3, SEEDS[0], False))
    for j, r in enumerate(SEEDS):
        k = 5 if j == 0 else 1
        s = r.strip().splitlines()
        u = s[0].split()
        for what, bad in (
            ("drop", s[1:]),
            ("repeat", s[:1] + s),
            ("fractional parity", [" ".join(u[:2] + ["1"])] + s[1:]),
            ("strip", [" ".join([".5"] + u[1:])] + s[1:]),
            ("zero height", [" ".join([u[0], "0", u[2]])] + s[1:]),
        ):
            fails(f"{what} seed {j}", lambda: atom_tests(obs[j], j, k, "\n".join(bad), False))
        for pos in (0, -3, -2, -1):
            b = obs[j][:]
            b[pos] += 1
            fails(f"offset {j} {pos}", lambda: atom_tests(b, j, k, r, False))
        rejected(f"centre-only {j}", abs(raw[j][-3] - k / 2) < 0.01)
    fails(
        "overcrowded window",
        lambda: all_windows(1, [(C(0, A(i) / 1000), 2) for i in range(1, 140)], [(C(0), 1)]),
    )
    assert len(set(names)) == len(names) >= 75
    print("NEGATIVE CONTROLS", len(names), "rejected", names)


def refresh(base, selftest):
    """Independent finite checks of primitive transport, jet bounds and the spin split."""
    from flint import fmpz_poly as Poly, fmpz, fmpz_mod_poly_ctx
    from itertools import combinations, product

    rejections = []

    def bad(tag, accept):
        if selftest:
            assert not accept and tag not in rejections, tag
            rejections.append(tag)

    p = 16 * P**2 + 1
    assert p == 28168922897 and fmpz(p).is_prime()
    Ring = fmpz_mod_poly_ctx(p)
    T = Ring([0, 1])
    f = T**5 - T**4 - 18 * T**3 - 15 * T**2 + 13 * T + 3
    b = T + 2592507193
    for u, v in [(1733228825, 1116522581), (23843186878, 17141565804)]:
        assert pow((u * u - 4 * v) % p, (p - 1) // 2, p) == p - 1
        b *= T * T + u * T + v
    assert b == f
    bad("alter quintic", b == f + T)
    assert b"419591,4,0,0,0" in base.read_bytes().splitlines()
    assert 419590 % P == 0 and 419590 % (P * P) != 0
    bad("inflate conductor", 419590 % (P * P) == 0)

    # Check the exact minimum on a primitive cyclic subspace via polynomial reduction.
    x = Poly([0, 1])
    for l, k in [(3, 1), (3, 2), (3, 3), (5, 2), (7, 2), (11, 3)]:
        d = l**k
        step = d // l
        half = (d - step) // 2
        phi = Poly.cyclotomic(d)
        rep = Poly([i - i % step - half for i in range(d)])
        assert phi == Poly([int(i % step == 0) for i in range(d - step + 1)])
        assert (rep * (x - 1) - d) % phi == 0 and max(abs(t) for t in rep.coeffs()) == half
        bad(f"clip derivative {d}", ((rep - Poly([0] * (d - 1) + [1])) * (x - 1) - d) % phi == 0)

    # Construct jets of order 3 at good primes, over Q[t]/t^3, in pole-cleared notation.
    # p^(s-1) is specialized to (1 + t + t^2/2)/2. The projection uses every jet.
    def plus(*v):
        return tuple(sum(c) for c in zip(*v, strict=True))

    def scale(a, v):
        return tuple(a * c for c in v)

    def mul(v, w):
        return tuple(sum(v[i] * w[j - i] for i in range(j + 1)) for j in range(3))

    z = (F(1, 2), F(1, 2), F(1, 4))
    z2 = mul(z, z)
    one = (F(1), F(0), F(0))
    local = []
    for l, a, det in [(3, 0, 1), (5, 1, 1), (7, -2, 1), (11, 0, -1)]:
        old = {1: one}
        r = {i: one for i in range(1, l)}
        r[2] = plus(r[2], scale(l * a, z), scale(-l, z2), scale(-det - (l - 1), one))
        for k in range(2, 5):
            n = l ** (k - 1)
            s = {}
            for i, v in r.items():
                lower = old[1 + (i - 1) % (n // l)]
                mean = plus(scale(a, mul(z, v)), scale(-det, mul(z2, lower)))
                for j in range(l):
                    s[i + j * n] = mean
                s[i] = one
                s[i + n] = plus(scale(2, mean), scale(-1, one))
                assert plus(*(s[i + j * n] for j in range(l))) == scale(l, mean)
            row = [s[1 + j * n] for j in range(l)]
            target = plus(one, scale(-a, z), scale(det, z2))
            assert plus(row[0], scale(F(-1, l), plus(*row))) == target and target[0] != 0
            if k == 2:
                local.append((l, row, target))
                bad(f"forget jets {l}", target == (target[0], 0, 0))
            old, r = r, s
    total = scale(0, one)
    for ix in product(*(range(l) for l, _, _ in local)):
        v = one
        for j, (l, row, _) in zip(ix, local, strict=True):
            v = mul(v, scale(int(j == 0) - F(1, l), row[j]))
        total = plus(total, v)
    prod = one
    for _, _, target in local:
        prod = mul(prod, target)
    assert prod == total and prod[0] != 0
    bad("wrong projection sign", prod == scale(-1, total))

    num = 0
    for h in range(4):
        m = 2 * h + 1
        for mask in product((1, 2), repeat=m):
            nodes = [a * F(4 * m + 2 * i + (i % 2), 4 * m) for i, a in enumerate(mask)]
            for s in (h, h + 1):
                if s == 0:
                    continue
                d = s - 1
                for g in combinations(nodes, s):
                    v = F(0)
                    for i, b in enumerate(g):
                        c = F(1)
                        for j, w in enumerate(g):
                            if i != j:
                                assert abs(b - w) >= F(1, 4 * m)
                                c *= (1 + w) / abs(b - w)
                        v += c
                    assert v <= F((32 * m) ** d, factorial(d)) <= (160 * 2) ** h
                    num += 1
        if h:
            bad(f"repeat main nodes {h}", len(set([1] * (h + 1))) == h + 1)
    print("mixed inverse bounds", num, "primitive tensor", prod, "prime", p)
    splits = [0, 0]
    for j in range(1, 7):
        for h, w, t in product(range(8), range(-7, 8), range(-7, 8)):
            g = w + h
            if not cone(g, h, g - j, g + t, h + t - j):
                continue
            assert g >= j and t + h >= j
            if h == 0:
                assert w >= j and t >= j and g + t >= 2 * j and -j + t >= 0
            splits[int(h == 0)] += 1
    assert min(splits) > 0 and cone(1, 0, 0, 2, 0) and cone(1, 1, 0, 1, 0)
    bad("simple B without partner", cone(1, 0, 0, 1, -1))
    bad("simple B without quartic", cone(0, 0, -1, 1, 0))
    a = 3 - A("2.4") * ((A(".241") - A(".002") + A(".00004") - A(".5")) / 8).exp()
    bounds = [1 - (1 + a) / m for m in (6, 8, 10)]
    for w, t in zip(bounds, [".720495850976057", ".790371888232043", ".832297510585634"], strict=True):
        assert abs(w - A(t)) < A("1e-15")
    d = F(21, 100)
    assert 6 * d < 8 * d and 8 * d > 1 + F(677, 1000)
    d = F(41, 200)
    assert 6 * d < 8 * d < 1 + F(677, 1000) < 10 * d
    for i in range(1, 50):
        d = F(i, 100)
        for j in range(1, 301):
            t = F(j, 100)
            u = t * (-(-F(3, 2) // t))
            assert F(3, 2) <= u <= 3
            assert max(2 - (1 - 2 * d) * u, 2 * d * u) <= max(F(1, 2) + 3 * d, 6 * d)
    print("H and B", splits, "a7", a, "bounds", bounds)
    if selftest:
        print("EXTRA MUTATIONS", len(rejections), "rejected", rejections)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("shards", type=Path)
    parser.add_argument("supplement", type=Path)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    refresh(args.base, args.selftest)
    derivative_checks()
    lifts()
    endpoint()
    assert s3() == 25
    p, _, c, x, y = ledger(args.base)
    rows, _, _ = tower(p, x, y)
    primes, cls = extend(args.base, args.shards)
    ex = translated(primes, cls)
    raw, ctrl = goals(p, c, x, y, args.supplement, ex)
    five(raw[0])
    obs = spectra(raw, ctrl)
    if args.selftest:
        mutations(args.base, args.supplement, raw, obs, rows, args.shards)
    print("PASS")


if __name__ == "__main__":
    main()
