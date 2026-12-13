#!/usr/bin/env python3
"""Finite checks for the Wave 20 Round 2 SF obstruction. No external tables or CAS servers."""

import argparse
from array import array
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from sys import byteorder

import sympy as sp
from sympy import Matrix as Mat
from sympy import eye, zeros
from sympy.matrices.normalforms import hermite_normal_form as hnf

if not __debug__:
    raise RuntimeError("run with assertions enabled")

# Wave 19, Part 2 §2: ID, conductor, summands, optimal degree to check.
ROWS = (
    (3, 2534, 7, 32761, 49500),
    (9, 1110, 37, 32768, 49280),
    (10, 1110, 640, 729, 1728),
    (11, 1218, 343, 59049, 120960),
    (15, 2730, 7168, 78125, 430080),
    (16, 2730, 1, 4095, 8192),
    (17, 2730, 875, 2197, 6912),
    (18, 4290, 121, 255879, 1161216),
    (19, 4290, 507, 32768, 168960),
    (20, 4290, 64, 6591, 13824),
    (21, 53130, 121, 48234375, 1579253760),
    (22, 53130, 15625, 48384, 3833856),
    (23, 39270, 33, 2000000, 18579456),
    (24, 39270, 32768, 859375, 61501440),
    (25, 39270, 7168, 46875, 1327104),
)
LARGE = frozenset((1110, 1218, 2534, 2730, 4290, 39270, 53130))


def guard(n):
    if type(n) is not int or n not in LARGE:
        raise ValueError("outside the closed seven-conductor manifest")


def model(row):
    _, n, a, b, _ = row
    guard(n)
    if row not in ROWS:
        raise ValueError("not a manifest curve")
    abc = a * b * (a + b)
    assert (
        0 < a < b and gcd(a, b) == 1 and abc % 32 == 0 and prod(sp.factorint(abc)) == n
    )
    roots = [a, b, -a - b]
    B = next(t for t in roots if not t % 2)
    A = next(t for t in roots if t % 2)
    if A % 4 == 1:
        A, B = -A, -B
    assert A % 4 == 3 and B % 32 == 0 and abs(A * B * (A + B)) == abc
    assert gcd(A * A + A * B + B * B, n) == 1
    return A, B


@cache
def params(n):
    guard(n)
    primes = tuple(sp.factorint(n))
    assert prod(primes) == n and 2 in primes and any(p % 4 == 3 for p in primes)
    index = prod(p + 1 for p in primes)
    assert index % 12 == 0
    D = 1 + index // 12 - 2 ** (len(primes) - 1)
    b = index // 6
    m = max(2 * b, 4 * D)
    k = (isqrt(m - 1) + 2) // 2
    wide = 1 + int(sp.integer_nthroot(n**4 - 1, 3)[0])
    assert (
        4 * (k - 1) ** 2 < m <= 4 * k * k
        and (wide - 1) ** 3 < n**4 <= wide**3
        and wide >= max(m, 10 * n)
    )
    return primes, index, D, b, m, k, wide


def chi(x, p):
    t = pow(x, (p - 1) // 2, p)
    return -1 if t == p - 1 else t


def direct(p, A, B):
    # y^2 = x(x-A)(x+B), odd prime of good reduction.
    return -sum(chi(x * (x - A) * (x + B), p) for x in range(p))


def bad(p, A, B):
    if p == 2:
        return 1 if (B - A - 1) % 8 == 0 else -1
    assert A * B * (A + B) % p == 0
    return chi(B if A % p == 0 else -A if B % p == 0 else A, p)


def bsgs(p, A, B):
    """Determine #E by Hasse, full 2-torsion and point annihilation, twists allowed."""
    h = isqrt(4 * p)
    lo, hi = (p + 1 - h + 3) // 4, (p + 1 + h) // 4
    step = isqrt(hi - lo) + 1
    possible = None
    for x in range(min(p, 25)):
        b = x * (x - A) * (x + B) % p
        if not b:
            continue
        # (bx,b^2) belongs to Y^2=X(X-bA)(X+bB). Its count is p+1-sign*a_p.
        sign = chi(b, p)
        c = (B - A) * b % p
        d = -A * B * b * b % p

        def add(P, R, c=c, d=d):
            if P is None:
                return R
            if R is None:
                return P
            x1, y1 = P
            x2, y2 = R
            if x1 == x2:
                if y1 != y2 or not y1:
                    return None
                slope = (3 * x1 * x1 + 2 * c * x1 + d) * pow(2 * y1, -1, p) % p
            else:
                slope = (y2 - y1) * pow(x2 - x1, -1, p) % p
            z = (slope * slope - c - x1 - x2) % p
            return z, (slope * (x1 - z) - y1) % p

        def mul(j, P):
            R = None
            for i in range(j.bit_length() - 1, -1, -1):
                R = add(R, R)
                if (j >> i) & 1:
                    R = add(R, P)
            return R

        P = mul(4, (b * x % p, b * b % p))
        if P is None:
            continue
        babies = {}
        R = None
        for i in range(step):
            babies.setdefault(R, []).append(i)
            R = add(R, P)
        negstep = None if R is None else (R[0], -R[1] % p)
        R = mul(lo, (P[0], -P[1] % p))
        traces = set()
        for j in range(lo, hi + 1, step):
            for i in babies.get(R, ()):
                if j + i <= hi:
                    traces.add(sign * (p + 1 - 4 * (j + i)))
            R = add(R, negstep)
        possible = traces if possible is None else possible & traces
        assert possible
        if len(possible) == 1:
            return possible.pop()
    return direct(p, A, B)


def prime_traces(row, limit):
    A, B = model(row)
    n = row[1]
    sieve = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    for p in range(2, limit + 1):
        if not sieve[p]:
            continue
        if n % p == 0:
            t = bad(p, A, B)
            assert abs(t) == 1
        else:
            t = direct(p, A, B) if p < 97 else bsgs(p, A, B)
            assert t * t <= 4 * p and (p + 1 - t) % 4 == 0
        yield p, t


def coefficients(row):
    n = row[1]
    limit = params(n)[-1]
    a = array("i", [1]) * (limit + 1)
    a[0] = 0
    for p, t in prime_traces(row, limit):
        power, prev, cur = p, 1, t
        while power <= limit:
            for j in range(power, limit + 1, power):
                if j // power % p:
                    a[j] *= cur
            power *= p
            prev, cur = cur, t * cur - (p * prev if n % p else 0)
    return a


def encode(a):
    assert a.itemsize == 4
    if byteorder == "little":
        return a.tobytes()
    b = a[:]
    b.byteswap()
    return b.tobytes()


# Independent modular degree via actual periods of 2*pi*i*f(z) dz.
BITS = 190
ONE = 1 << BITS
H = 5040  # kills differential denominators; see report. Not a Manin constant.


def pi_floor():
    def arctan(d):
        x = sum(Q((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(56))
        return x, x + Q(1, 113 * d**113)

    x, y = arctan(5)
    v, w = arctan(239)
    lo = int(ONE * (16 * x - 4 * w))
    assert lo == int(ONE * (16 * y - 4 * v))
    return lo


PI = pi_floor()


def cmul(x, y):
    a, b = x
    c, d = y
    return ((a * c - b * d) >> BITS, (a * d + b * c) >> BITS)


@cache
def exp_step(h, imag):
    t = 2 * PI // h
    x = (0, t) if imag else (-t, 0)
    term = (ONE, 0)
    r, i = term
    for k in range(1, 109):
        u, v = cmul(term, x)
        term = u // k, v // k
        r += term[0]
        i += term[1]
    return r, i


@cache
def unit_roots(n):
    guard(n)
    step = exp_step(n, True)
    roots = [(ONE, 0)]
    for _ in range(1, n):
        roots.append(cmul(roots[-1], step))
    return roots


def dft(a, roots, factors):
    """Mixed radix positive-exponent DFT, fixed-point integer arithmetic."""
    if len(a) == 1:
        return a
    r = factors[0]
    h = len(a)
    m = h // r
    stride = len(roots) // h
    sub = [dft(a[i::r], roots, factors[1:]) for i in range(r)]
    out = sub[0] * r
    for i in range(1, r):
        part = sub[i]
        for k in range(h):
            x, y = out[k]
            u, v = cmul(part[k % m], roots[(i * k % h) * stride])
            out[k] = x + u, y + v
    return out


def primitive_values(n, a):
    primes, index, *_ = params(n)
    roots = unit_roots(n)
    vals = {}
    for h in sp.divisors(n):  # cusp widths at n, never new levels
        ps = [p for p in primes if h % p == 0]
        w = prod(-a[p] for p in ps)
        assert abs(w) == 1 and prod(ps) == h
        step = exp_step(h, False)[0]
        radial = ONE
        bins = [0] * h
        for i in range(1, 10 * h + 1):
            radial = radial * step >> BITS
            bins[i % h] += w * a[i] * radial // i
        vals[n // h] = dft([(b, 0) for b in bins], roots, ps)
    assert sum(map(len, vals.values())) == index
    return vals


def scales(A, B):
    # Fixed-point intervals for H/(real or imaginary primitive period of the minimal model).
    l, m, r = sorted((0, A, -B))
    assert 1 <= r - l < 10**8
    out = []
    for t in (r - m, m - l):
        lo = isqrt(t * ONE**2)
        hi = isqrt((r - l) * ONE**2) + 1
        x, y = lo, hi - 1
        X, Y = lo + 1, hi
        for _ in range(20):
            x, y = isqrt(x * y), (x + y) // 2
            X, Y = isqrt(X * Y) + 1, (X + Y + 1) // 2
        low = H * x * ONE // (2 * (PI + 1))
        high = 1 + H * Y * ONE // (2 * PI)
        assert 0 < low <= high <= 10**7 * ONE and high - low < 10**10
        out.append(low)
    return out


def wedge(x, y):
    return x[0] * y[1] - x[1] * y[0]


def lattice_index(points):
    # Combine rows to (d,b) with d the gcd of x-coordinates. Then all
    # other x-coordinates can be cleared, and the remaining y gcd suffices.
    u, v = 0, 0
    for x, y in points:
        if (not u and not x) or (u and x % u == 0):
            continue
        s, t, g = map(int, sp.gcdex(u, x))
        assert s * u + t * x == g and g > 0
        u, v = g, s * v + t * y
    assert u > 0
    index = 0
    for x, y in points:
        assert x % u == 0
        index = gcd(index, u * y - v * x)
    assert index > 0
    return index


def period_degree(row, a):
    """Recover the period lattice and its oriented cup product. No degree input in calculation."""
    A, B = model(row)
    n = row[1]
    vals = primitive_values(n, a)
    sx, sy = scales(A, B)

    def label(c, d):
        s = gcd(c, n)
        h = n // s
        return s, d * pow(c, -1, h) % h

    def integral(key, opp):
        x, y = vals[key[0]][key[1]]
        u, v = vals[opp[0]][opp[1]]
        return x - u, y - v

    # Each edge is g(infinity) -> g(0). Use the star from the cusp s=1.
    tree = {s: integral((1, s % n), label(s, -1)) if s != 1 else (0, 0) for s in vals}
    edges = {}
    for s in vals:
        h = n // s
        inv = pow(h, -1, s)
        for j in range(h):
            c = s
            d = (s * j + h * inv) % n
            key = (s, j)
            assert label(c, d) == key
            opp = label(d, -c)
            nxt = label(-d, c + d)
            x, y = integral(key, opp)
            u, v = tree[s]
            t, w = tree[opp[0]]
            # Round closed periods only. Absolute error < 10^-10 (report).
            rx, ry = (x + u - t) * sx, (y + v - w) * sy
            x = (rx + ONE**2 // 2) // ONE**2
            y = (ry + ONE**2 // 2) // ONE**2
            assert max(abs(rx - x * ONE**2), abs(ry - y * ONE**2)) * 10**10 < ONE**2
            edges[key] = (opp, nxt, (x, y))
    total = 0
    for key, (opp, nxt, P) in edges.items():
        back, _, T = edges[opp]
        _, third, R = edges[nxt]
        _, first, S = edges[third]
        assert back == key and first == key and len({key, nxt, third}) == 3
        assert T == (-P[0], -P[1]) and (P[0] + R[0] + S[0], P[1] + R[1] + S[1]) == (
            0,
            0,
        )
        total += wedge(P, R)
    idx = lattice_index([P for _, _, P in edges.values()])
    assert abs(total) % (6 * idx) == 0
    return abs(total) // (6 * idx), idx, abs(total) // 6


# Deterministic moment counterfactuals, not estimates with an unspecified O(1).
GRID = 10**17


@cache
def mu(e):
    # E_ST |sin((e+1)theta)/sin(theta)|; exp_step controls sin and cos.
    m = e + 1
    c, s = exp_step(4 * m, True)
    err = 10**12
    assert min(c, s) > err
    lo = 4 * m * (c - err) * ONE * GRID // ((m * m - 1) * (PI + 1) * (s + err))
    hi = 1 + 4 * m * (c + err) * ONE * GRID // ((m * m - 1) * PI * (s - err))
    assert 0 < lo < hi <= GRID
    return lo, hi


def factors(limit):
    sieve = array("I", [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            continue
        for j in range(p * p, limit + 1, p):
            sieve[j] = p
    for j in range(1, limit + 1):
        out = []
        while j > 1:
            p = sieve[j] or j
            e = 0
            while j % p == 0:
                e += 1
                j //= p
            out.append((p, e))
        yield out


def moments(a, limit):
    n = 53130
    sums = [0] * 8
    high = [0] * 8
    for j, facts in enumerate(factors(limit), 1):
        tau, badpart, tb = 1, 1, 1
        lo = hi = gl = gh = GRID
        for p, e in facts:
            tau *= e + 1
            l, u = mu(e)
            lo, hi = lo * l // GRID, 1 + hi * u // GRID
            if n % p:
                gl, gh = gl * l // GRID, 1 + gh * u // GRID
            else:
                badpart *= p**e
                tb *= e + 1
        g = j // badpart
        assert abs(a[j]) == abs(a[g])
        r, t, z = (isqrt(x * GRID**2) for x in (j, g, badpart))
        ag = abs(a[g])
        for i, (x, y) in enumerate(
            (
                (r * tau, (r + 1) * tau),
                (r, r + 1),
                (r * lo // GRID, 1 + (r + 1) * hi // GRID),
                (t * gl // GRID, 1 + (t + 1) * gh // GRID),
                (ag * GRID, ag * GRID),
                (ag * z, ag * (z + 1)),
                (ag * z * tb, ag * (z + 1) * tb),
                (t * (tau // tb), (t + 1) * (tau // tb)),
            )
        ):
            sums[i] += x
            high[i] += y
    # Every printed value is the floor of the exact sum times 1000.
    floors = [x * 1000 // GRID for x in sums]
    assert floors == [x * 1000 // GRID for x in high]
    return floors


# Prime calibration: Manin plus symbols, adapted from the Round 1 checker.
def prime_params(n):
    if type(n) is not int or not 11 <= n < 120 or not sp.isprime(n):
        raise ValueError("prime calibration outside domain")
    e2 = 1 + int(sp.kronecker_symbol(-4, n))
    e3 = 1 + int(sp.kronecker_symbol(-3, n))
    d = (n + 1 - 3 * e2 - 4 * e3) // 12
    b = (n + 1) // 6
    return [n], n + 1, d, b, max(2 * b, 4 * d)


def ker(a):
    return Mat.hstack(*a.nullspace()) if a.rows else eye(a.cols)


def coords(v):
    # A left inverse of a full column rank matrix
    i = list(v.T.rref()[1])
    return v[i, :].inv() * eye(v.rows)[i, :]


def manin(n):
    ps, index, dim, *_ = prime_params(n)

    @cache
    def key(c, d):
        return tuple((d * pow(c, -1, p)) % p if c % p else p for p in ps)

    reps = {}
    for c in range(n + 1):
        for d in range(n + 1):
            if gcd(c, d) == 1:
                reps.setdefault(key(c, d), (c, d))
        if len(reps) == index:
            break
    assert len(reps) == index
    ids = {x: i for i, x in enumerate(reps)}

    def ix(c, d):
        return ids[key(c % n, d % n)]

    # Manin S, triangle and star-plus relations (sparse integer rows).
    rel = set()
    for i, (c, d) in enumerate(reps.values()):
        rel.add(tuple(sorted([i, ix(d, -c)])))
        rel.add(tuple(sorted([i, ix(d, -c - d), ix(-c - d, c)])))
        j = ix(-c, d)
        if i < j:
            rel.add((i, ~j))
    a = sp.MutableSparseMatrix(len(rel), index, {})
    for r, t in enumerate(sorted(rel)):
        for j in t:
            a[r, j if j >= 0 else ~j] += 1 if j >= 0 else -1
    rr, piv = a.rref()
    free = sorted(set(range(index)) - set(piv))
    project = eye(index)[free, :]
    for r, j in enumerate(piv):
        project[:, j] = -Mat(rr[r, free]).T
    assert not (a * project.T).todok()
    lifts = []
    cusps = sp.divisors(n)
    bd = zeros(len(cusps), len(free))
    for i, j in enumerate(free):
        c, d = list(reps.values())[j]
        bd[cusps.index(gcd(c, n)), i] += 1
        bd[cusps.index(gcd(d, n)), i] -= 1
        u = pow(d, -1, c) if c else 1
        v = (u * d - 1) // c if c else 0
        assert u * d - v * c == 1
        lifts.append((u, c, v, d))
    cusp = ker(bd)
    assert cusp.cols == dim and len(free) == dim + len(cusps) - 1
    left = coords(cusp)

    @cache
    def path(x, y):
        # Infinity to x/y. If consecutive convergents have determinant -1,
        # negate the first column of the lift, not the oriented path.
        prev, cur, sign = 1, 0, -1
        out = []
        while y:
            q, r = divmod(x, y)
            prev, cur = cur, prev + q * cur
            out.append(ix(sign * cur, prev))
            x, y, sign = y, r, -sign
        return tuple(out)

    @cache
    def tp(p):
        counts = {}
        for j, (a, c, b, d) in enumerate(lifts):
            col = Counter()
            for x, y, sgn in ((a, c, 1), (b, d, -1)):
                for r in range(p):
                    for h in path(x + r * y, p * y):
                        col[h] += sgn
                if n % p:
                    for h in path(p * x, y):
                        col[h] += sgn
            counts.update({(h, j): v for h, v in col.items() if v})
        img = project * sp.SparseMatrix(index, len(free), counts) * cusp
        t = left * img
        assert cusp * t == img
        return t

    return tp


def prime_forms(n):
    _, _, d, b, m = prime_params(n)
    assert m < n and d > 0
    tp = manin(n)
    ops = [zeros(d), eye(d)]
    for j in range(2, m + 1):
        p = next(iter(sp.factorint(j)))
        t = j // p
        ops.append(tp(p) * ops[t] - (p * ops[t // p] if t % p == 0 else zeros(d)))
    for base in range(1, 128):
        sep = sum((base**j * ops[j] for j in range(2, b + 1)), zeros(d))
        cp = sep.charpoly().as_poly()
        if cp.is_sqf:
            break
    assert cp.is_sqf and all(sep * T == T * sep for T in ops)
    coeff = Mat.hstack(*(T.reshape(d * d, 1) for T in ops[1:]))
    assert coeff[:, :b].rank() == coeff.rank() == d
    out = []
    for polynomial, e in cp.factor_list()[1]:
        if polynomial.degree() != 1:
            continue
        t = -polynomial.nth(0) / polynomial.nth(1)
        diff = sep - t * eye(d)
        v = ker(diff)
        assert e == 1 and v.cols == 1
        a = coords(v) * Mat.hstack(*(T * v for T in ops[1:]))
        assert a[0, 0] == 1 and all(t.is_Integer for t in a)
        comp = Mat.hstack(*((diff * T).reshape(d * d, 1) for T in ops[1:]))
        w = comp[list(comp.T.rref()[1]), :]
        assert w.rows == d - 1 and a.col_join(w)[:, :b].rank() == d
        out.append((a, w))
    return sorted(out, key=lambda pair: list(pair[0]))


# (conductor, local orbit) -> (response, dual denominator, dual numerator,
# approximation denominator, approximation numerator, ternary lift).
# fmt: off
PRIME_CERTS = {
    (11, 1): (1, 1,
        [1, -1, -1, 1],
        1, [0, 0, 0, 0],
        [0, 0, -1, 0]),
    (17, 1): (1, 1,
        [1, -1, 0, -1, -1, 0],
        1, [0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0]),
    (19, 1): (1, 1,
        [1, 0, -1, -1, 1, 0],
        1, [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 1, 0]),
    (37, 1): (2, 1,
        [1, -1, -1, -1, -1, 1, -1, 0, 1, 1, -1, -1],
        3, [-5, 0, -5, 10, 0, 0, 5, 0, 10, 0, -15, 10],
        [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (37, 2): (2, 2,
        [2, 0, 2, -2, 0, 2, -2, 0, -2, 1, 2, -2],
        1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
    (43, 1): (2, 2,
        [2, -2, -2, 2, 0, 2, -2, -1, -2, 2, 2, -2, -2, 2],
        1, [-2, 0, 0, 0, -4, 4, 4, 0, 2, 4, 2, 0, -2, -4],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (53, 1): (2, 9,
        [9, -9, -9, 9, 9, 9, -9, 1, 9, -9, -9, 9, -9, 8, -3, -9, -9, -9],
        9, [-14, 3, -1, -16, -2, 14, -30, 27, 28, 30, 4, -1, -14, 36, 0, 40, 20, -8],
        [0, 0, 1, 1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0]),
    (61, 1): (2, 1,
        [1, -1, -1, 1, -1, 0, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1],
        4, [-3, -2, 2, -5, -1, 8, 0, -6, 3, 12, -14, 8, 15, 3, -8, 9, 4, -4, -12, 7],
        [0, 0, 1, 1, -1, 1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
    (67, 1): (5, 5,
        [5, 5, -5, -1, 5, -5, -5, -5, 5, 5, -5, -5, -5, -5, -5, 3, 5, 5, 5, 5, 1, -5],
        3, [-4, -1, -1, 6, 6, -4, -1, 6, -4, -4, 0, 1, 7, 0, -10, -12, 6, 2, 6, -5, 12, -2],
        [-1, 1, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (73, 1): (3, 39,
        [39, 39, -39, -39, 39, -39, 39, -39, -39, 39, -39, -24, -39, 39, 39, -39, -22, -39, 39, -39, 39, -19, 39, -32],
        13, [-8, 0, 4, -4, 4, 12, 14, -16, -12, 14, -10, 0, -6, -4, -18, -4, 26, 16, 32, 22, -18, -26, -12, 0],
        [0, -1, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (79, 1): (2, 130,
        [130, -130, 130, -130, -130, 130, -130, 130, -130, 130, -130, -130, 116, 130, 130, -130, -93, -130, 68, 130, 38, 130, 130, -130, 130, -114],
        65, [-147, -55, -95, 55, -151, -1, -15, 103, -22, 133, 18, 199, 195, 15, 185, 125, -390, 408, 260, 117, 65, -194, -70, 111, -152, -195],
        [1, 0, 0, 0, 1, 0, -1, 1, -1, -1, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
    (83, 1): (2, 23,
        [23, -23, 5, -23, -23, -9, -23, 23, -23, 23, 23, 7, -23, -11, 23, -23, 23, -23, 23, 23, -20, -23, -23, -23, 8, 23, 23, 23],
        23, [-29, 17, -23, -9, -34, 23, -11, 9, -44, -8, 33, 23, -66, 69, 38, 29, 47, 58, 22, 38, 69, 15, 12, 19, -23, 112, -45, -123],
        [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (89, 1): (2, 163,
        [163, -163, -163, -163, 163, 163, -55, 163, -163, 163, -163, 163, 163, -163, 163, 150, 5, 86, -163, -163, 163, 111, 163, -98, -163, -163, 163, 163, -163, -163],
        163, [-125, 333, 85, -75, -339, 9, -652, -163, 6, -1, -82, -123, 220, 734, -35, -163, 489, 326, -479, 827, 628, 326, 725, -489, -552, 188, -229, 244, 438, 161],
        [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (89, 2): (5, 278,
        [278, 278, 278, 277, -278, 4, 278, -278, -278, -278, -278, -278, 278, -50, -278, -278, 278, -278, 278, 85, 278, -251, 278, -278, -278, -28, -278, -278, -278, -278],
        278, [-202, -307, -64, -278, -246, 556, 26, -69, 433, 189, -642, -56, -24, 556, 48, 372, 1363, 613, -1056, 556, 7, -1112, 166, 872, 82, 556, -292, 564, -218, -992],
        [0, 0, 0, 1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (101, 1): (2, 14,
        [14, 14, -14, -14, -14, 8, -3, 9, 14, -14, -14, 14, 14, 2, 14, 14, 6, -3, -14, -14, 14, -14, 14, 6, -14, -14, 14, 14, -14, -14, -14, 14, 14, -14],
        49, [-82, -56, -55, 3, -34, 0, -98, 0, 26, 49, 45, 173, -13, 0, 39, 155, 147, 0, -199, 117, 77, 49, -31, 0, -55, 224, 52, -70, 54, 259, -91, -14, 33, 7],
        [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (109, 1): (4, 439,
        [439, 439, -439, -439, 439, 439, 439, -439, -134, -439, 134, -439, 439, 439, 417, -439, -439, -439, -439, -439, -439, 439, 81, -439, -439, -382, 439, -439, -439, 439, 439, 364, 304, -439, 439, -439],
        1317, [-2179, -2315, 560, 2759, 1027, -3120, 2006, -1207, -3951, 7295, 1317, 620, -584, 1602, 0, -305, -9152, 2057, -4217, -1447, 460, 1165, 9219, 3576, 6232, 0, -5388, -1150, -3949, -3272, 4378, 6585, 0, -8092, 1162, 9211],
        [0, 0, 0, 0, 1, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (113, 1): (6, 2886,
        [2886, -2886, 2886, 2886, 2886, -2886, 2886, 2886, -395, -2886, 2886, -2886, 2886, 2886, 2886, 2801, -2886, -2886, 2886, -2886, 1942, -2886, -2886, 2886, 2886, -2886, -2886, -2886, -2886, -2886, -2886, -2886, -226, -2880, -1522, 1216, 1288, -2886],
        962, [-720, 722, -209, -1249, -662, -163, -1577, 2311, 962, -412, -340, -413, 1452, -1642, 2155, -962, -2230, 959, 2477, 292, 0, 516, 993, 3095, -2061, 1778, -2416, 1929, 848, -643, -3172, -399, 0, 5772, 0, -962, 1924, -1531],
        [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
}
# fmt: on


def check_lp(n, j, a, w, cert):
    r, ex, x, ev, v, u = cert
    x = Mat(x) / ex
    v = Mat([v]) / ev
    u = Mat(u)
    assert max(map(abs, x)) == 1 and w * x == zeros(w.rows, 1)
    assert w.col_join(v).rank() == w.rows
    D = sum(map(abs, a - v))
    norm = sum(map(abs, a))
    assert (a * x)[0] == D and D > 0 and r > 0
    assert max(map(abs, u)) == 1 and w * u == zeros(w.rows, 1) and abs((a * u)[0]) == r
    c = a.col_join(w)
    bc = lcm(*(int(sp.denom(z)) for z in c))
    h = hnf(Mat((bc * c).tolist()))
    assert lcm(*(int(sp.denom(z)) for z in bc * h.inv()[:, 0])) == r
    return (n, j, w.rows + 1, a.cols, r, norm, D, D / norm, D / r)


def prime_table():
    table = []
    for n in sp.primerange(11, 120):
        if not prime_params(n)[2]:
            continue
        for j, (a, w) in enumerate(prime_forms(n), 1):
            table.append(check_lp(n, j, a, w, PRIME_CERTS[n, j]))
    assert {(n, j) for n, j, *_ in table} == set(PRIME_CERTS) and len(table) == 17
    return table


# SHA-256 of every signed coefficient through the wide window, int32le,
# including a zero placeholder at index 0. Optional disk cache never trusted.
TRACES = {
    3: (
        "298a220d29de8b59467c732961f469dbc803b40cd8c40db4561b9a228f748bb9",
        14219,
        1580011,
    ),
    9: (
        "a9584e74fecbb56458d1f74512f721579d0f52146e48276475c90fe46f71174c",
        9491,
        400141,
    ),
    10: (
        "86e85f1afbeb565ef7ccd0ef4ff27e6ec272c150b59eb9b5fb2a69a45ebf84c2",
        7753,
        338033,
    ),
    11: (
        "1740fbac3c5b3929daee506b7a132583b349414f72276658a2ef3455a10fab55",
        10675,
        506220,
    ),
    15: (
        "00e3f707febf56c99ab897653c6e9acf816c8abbb3688b437020170a79f0639f",
        36624,
        1904690,
    ),
    16: (
        "1b0137db0570046b2f970bf61085319d8ee2461ee251fba819104ef5fae6ef97",
        31750,
        1627458,
    ),
    17: (
        "d53b85212da5bff878f1788db8b3672408efb6f76b72ccdfcec482a146e158bb",
        36910,
        1924588,
    ),
    18: (
        "75224ad224fb6065c10a08c62ff52b80390dfa1b076fe839c5910486b6163d04",
        68388,
        4730047,
    ),
    19: (
        "2fa9336e7ff9aaace9082b2b023bf04f5e782b03c8733c35708d0f04cad009ed",
        55944,
        3898261,
    ),
    20: (
        "d065f6a4d56b64ea7548fe6d7dead1fbda978301194eacd2efb129be5b0b5498",
        70512,
        4859995,
    ),
    21: (
        "736f3364320c639d33669cfb238f096abb4f98fe8b2e64bb0278371b2f420207",
        2991530,
        622718744,
    ),
    22: (
        "815cb32f751974689af460a4647ba0507ea1f4b98974071bc27e7be86a68c8cd",
        3165104,
        658698774,
    ),
    23: (
        "5b5542bdb5164e7a8d0889e7d0d523b63fe1ec747e1b92f975a27985ec594c53",
        1920636,
        338108490,
    ),
    24: (
        "aa0e2af4916387ee6c065e00f90bcec16614b59c985f559387cd7925e7b944ec",
        2073936,
        365041224,
    ),
    25: (
        "eb89ce3034d2dee8237d2e59e82ba5d825e3a2a591e47d65c56c861d7165728f",
        1912438,
        338214862,
    ),
}


def extend21(row, a):
    """Additional threshold scan for ID 21 only, continuing the wide prefix."""
    assert row[0] == 21 and len(a) == params(row[1])[-1] + 1
    A, B = model(row)
    limit = 4_000_000
    offset = len(a)
    out = a + array("i", [0]) * (limit - offset + 1)
    f = array("I", [0]) * (limit - offset + 1)
    for p in sp.primerange(2, isqrt(limit) + 1):
        for j in range((-offset) % p, len(f), p):
            f[j] = p
    for j, p in enumerate(f, offset):
        if not p:
            out[j] = bsgs(j, A, B)
            assert out[j] ** 2 <= 4 * j and (j + 1 - out[j]) % 4 == 0
        else:
            s = j // p
            out[j] = out[p] * out[s] - (
                p * out[s // p] if not s % p and row[1] % p else 0
            )
    return out


def crossings(a, m):
    bounds = {}
    total = 0
    for i in range(1, len(a)):
        total += abs(a[i])
        for k in (1, 2, 3, 118, 0):
            if k not in bounds and total * (k or (isqrt(i - 1) + 2) // 2) >= m:
                bounds[k] = (i, total - abs(a[i]), total)
        if len(bounds) == 5:
            return bounds
    raise ArithmeticError("scan too short")


EXTRA = "5a3394e1ea67c8a200640b44afa0750a2cb078cdd783663c7cda9ee7edad2011"


def disk_or_compute(folder, stem, expected, calculate):
    path = folder / (stem + ".dat") if folder else None
    if path and path.is_file():
        raw = path.read_bytes()
        assert sha256(raw).hexdigest() == expected, "untrusted cache"
        a = array("i")
        a.frombytes(raw)
        if byteorder != "little":
            a.byteswap()
        return a
    a = calculate()
    raw = encode(a)
    assert sha256(raw).hexdigest() == expected
    if path:
        with path.open("xb") as fp:
            fp.write(raw)
    return a


def necessary(m, s):
    assert m > 0 and s > 0
    k = (m + s - 1) // s
    assert (k - 1) * s < m <= k * s
    return k


def slack(n):
    # 2^ceil(ceil(log_2 N)^(2/3)/2) without logarithms.
    b = (n - 1).bit_length()
    t = 1
    while 8 * t**3 < b * b:
        t += 1
    return 2**t


def record(row, a):
    i, n, _, _, degree = row
    *_, m, k, w = params(n)
    assert len(a) == w + 1 and a[0] == 0 and a[1] == 1
    s = sum(map(abs, a[: m + 1]))
    t = sum(map(abs, a))
    assert (s, t) == TRACES[i][1:]
    computed, idx, area = period_degree(row, a)
    assert computed == degree and idx * degree == area and idx % H**2 == 0
    radius, wide_radius = necessary(degree, s), necessary(degree, t)
    assert k * slack(n) >= radius and slack(n) >= wide_radius
    return i, n, degree, idx // H**2, s, k * s, radius, t, wide_radius


def must_fail(f):
    try:
        f()
    except (AssertionError, ValueError):
        return
    raise AssertionError("mutation survived")


def check_strict(m, s, k):
    assert 0 < k * s < m


def controls():
    for n in (0, 11, 1001, 53131):
        must_fail(lambda n=n: guard(n))
    must_fail(lambda: prime_params(1009))
    must_fail(lambda: model((21, 53130, 121, 48234375, 1)))
    assert necessary(12, 3) == 4
    must_fail(lambda: check_strict(12, 3, 4))
    check_strict(12, 3, 3)
    must_fail(lambda: disk_or_compute(None, "bad", "00" * 32, lambda: array("i", [1])))
    for row in ROWS:
        _, n, a, b, _ = row
        A, B = model(row)
        for p in sp.primerange(3, 487):
            if n % p:
                t = direct(p, A, B)
                assert t == bsgs(p, A, B) and abs(t) == abs(direct(p, a + b, -a))
    # Synthetic rectangular periods: gcd of minors, including dependent rows.
    pts = [(6, 9), (-12, -18), (4, 3), (7, 1)]
    assert lattice_index(pts) == gcd(*(wedge(x, y) for x in pts for y in pts))
    # Fully enumerated DFT versus mixed radices.
    roots = unit_roots(1110)
    a = [(i * ONE, ONE) for i in range(15)]
    v = dft(a, roots, [3, 5])
    for k, (x, y) in enumerate(v):
        products = [cmul(z, roots[(k * j % 15) * 74]) for j, z in enumerate(a)]
        assert (
            max(
                abs(x - sum(u for u, w in products)),
                abs(y - sum(w for u, w in products)),
            )
            < 10**24
        )
    a, w = prime_forms(37)[0]
    c = PRIME_CERTS[37, 1]
    must_fail(lambda: check_lp(37, 1, a, w, (*c[:-1], [0] * a.cols)))
    must_fail(lambda: check_lp(37, 1, a, w, (c[0], c[1], [0] * a.cols, *c[3:])))
    must_fail(lambda: check_lp(37, 1, a, w, (c[0] + 1, *c[1:])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--checkpoint",
        type=Path,
        help="optional private directory for signed int32 coefficient caches",
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="also run direct point counts and mutation controls",
    )
    opt = parser.parse_args()
    if opt.checkpoint:
        opt.checkpoint.mkdir(exist_ok=True, parents=True)
    if opt.selftest:
        controls()
        print(
            "PASS: domain, point counts, quadratic twist, DFT, index, strict threshold, cache, LP, ternary, degree controls",
            flush=True,
        )
    assert (
        {r[1] for r in ROWS} == LARGE
        and {r[0] for r in ROWS} == set(TRACES)
        and len(ROWS) == 15
    )
    print("N I D B M K Mwide budget_factor")
    for n in sorted(LARGE):
        print(n, *params(n)[1:], slack(n))
    print("ID N m index/H^2 S K*S required S_wide required_wide")
    failures = []
    no_ternary = []
    for row in ROWS:
        i, n, _, _, m = row
        a = disk_or_compute(
            opt.checkpoint, str(i), TRACES[i][0], lambda row=row: coefficients(row)
        )
        values = record(row, a)
        print(*values, flush=True)
        *_, size, k, wide = params(n)
        if values[6] > k:
            failures.append(i)
        if values[6] > 1:
            no_ternary.append(i)
        if i == 21:
            s = values[4]
            assert (size, k, s, k * s, values[6], values[8]) == (
                55296,
                118,
                2991530,
                353000540,
                528,
                3,
            )
            check_strict(m, s, k)
            check_strict(m, values[7], 2)
            assert (
                size**13654 < s**10000 < size**13655
                and size**5740 < 528**10000 < size**5741
            )
            assert 44737 * k * s < 10000 * m < 44739 * k * s
            for window in (size, wide):
                print("moment floors x1000", window, *moments(a, window), flush=True)
            ext = disk_or_compute(
                opt.checkpoint,
                "21-extended",
                EXTRA,
                lambda row=row, a=a: extend21(row, a),
            )
            assert ext[: wide + 1] == a
            cut = crossings(ext, m)
            assert {k: v[0] for k, v in cut.items()} == {
                0: 117683,
                118: 151527,
                3: 1784253,
                2: 2342058,
                1: 3729545,
            }
            print("necessary-only crossings (0 = moving cap)", cut, flush=True)
    assert failures == [21] and no_ternary == [3, 9, 11, 15, 18, 19, 21, 22, 23, 24]
    print("prime N j D M m norm distance ratio overhead")
    for rec in prime_table():
        print(*rec)
    print(
        "PASS: 15 degrees and norms, 7 allowlisted conductors, 17 prime-level rational targets below 120; no holdout evaluation"
    )


if __name__ == "__main__":
    main()
