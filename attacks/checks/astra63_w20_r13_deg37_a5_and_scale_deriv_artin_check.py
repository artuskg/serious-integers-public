#!/usr/bin/env python3
"""Round 13. Ordinary degree six, join-meet signs, spectral and jet tests.
Run with python-flint and numpy. The full run regenerates all projective
primes, coefficients and moments. --checkpoint DIR retains the slower
stages. --resume accepts only pinned outputs in that checkpoint. The two
line-model lists and oriented 50000 spin prefix are embedded observations.
No external project imports. See the report for the proof and limitations.
"""

import argparse
import json
import operator
from fractions import Fraction as F
from math import prod
import flint
from flint import arb_series, acb_mat

import numpy as np
from pathlib import Path
from hashlib import sha256
from math import isqrt, gcd, comb, factorial
from flint import arb as A, acb as C, nmod_poly, ctx, fmpz_poly

if not __debug__:
    raise SystemExit("Assertions required")

FIELDS = {
    136: ([2, -2, 2, 0, -1, 1], 17),
    536: ([-4, 6, -4, 2, 0, 1], 67),
    41959: ([3, 13, -15, -18, -1, 1], 41959),
}
CUT = {136: 16500000, 536: 202000000, 41959: 65659969}


def order_table(h, save=None):
    N = CUT[h]
    f, bad = FIELDS[h]
    assert (
        fmpz_poly(f).resultant(fmpz_poly(f).derivative())
        == (h * (2 if h == 536 else 1)) ** 2
    )
    sieve = bytearray([1]) * (N + 1)
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(N) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes(1 + (N - p * p) // p)
    ps = np.flatnonzero(np.frombuffer(sieve, dtype=np.uint8)).astype(np.int32)
    assert int(ps[-1]) <= N

    def kind(p):
        if p == 2 and h != 41959:
            return 0
        if p == bad:
            return 4
        x = nmod_poly([0, 1], p)
        poly = nmod_poly(f, p)
        return {5: 1, 2: 3, 1: 2, 0: 5}[(pow(x, p, poly) - x).gcd(poly).degree()]

    path = save / ("table%d.bin" % h) if save else None
    if path and path.exists():
        assert RESUME
        tab = np.fromfile(path, np.uint8)
        assert len(tab) == len(ps)
    else:
        tab = np.fromiter((kind(int(p)) for p in ps), np.uint8, len(ps))
        if path:
            with path.open("xb") as out:
                out.write(tab.tobytes())
    ident = sha256(tab.tobytes()).hexdigest()
    assert ident == TAB[h]
    print("table", h, len(ps), np.bincount(tab).tolist(), ident, flush=True)
    return ps, tab


def local(t, k):
    """Good classes use their orders. Code 0 is wild and 4 denotes the odd bad prime."""
    if k == 0:
        return 1
    if t == 0:
        return 0
    if t == 4:
        return (-1) ** k * (k + 1)
    if t == 1:
        return comb(k + 5, 5)
    if t == 3:
        return 0 if k % 3 else k // 3 + 1
    if t == 5:
        return k // 5 + 1
    assert t == 2
    return (-1) ** k * sum((a + 1) * (k - 2 * a + 1) for a in range(k // 2 + 1))


def generate(h, ps, tab):
    """At most one large prime, then insert each exact small-prime valuation once."""
    N = CUT[h]
    assert h != 41959 and N < 2**28
    a = np.zeros(N + 1, np.int64)
    a[1] = 1
    L = np.searchsorted(ps, isqrt(N), side="right")
    a[ps[L:]] = np.array([local(t, 1) for t in range(6)], np.int64)[tab[L:]]
    for p, t in zip(ps[:L].tolist(), tab[:L].tolist(), strict=True):
        n = p
        k = 1
        while n <= N:
            v = local(t, k)
            if v:
                b = a[1 : N // n + 1].copy()
                b[p - 1 :: p] = 0
                if v != 1:
                    b *= v
                a[n::n] += b
            n *= p
            k += 1
    assert sha256(memoryview(a)).hexdigest() == COEF[h]
    print("coefficient count", h, np.count_nonzero(a), np.max(abs(a)), flush=True)
    return a


K = 64
H = 12
R = 5
T0 = 124
WIDTH = 100


def blocks(N):
    low = 1
    while low <= N:
        m = min((N - low) // 2, low // WIDTH)
        c = low + m
        yield c, m
        low = c + m + 1


def moments(a):
    for c, m in blocks(len(a) - 1):
        if m == 0:
            yield c, [int(a[c])] + [0] * (K - 1)
            continue
        b = a[c - m : c + m + 1]
        ix = np.flatnonzero(b)
        ds = (m - ix).tolist()
        h = b[ix].tolist()
        u = []
        for i in range(K):
            u.append(sum(h))
            if i + 1 < K:
                h = list(map(operator.mul, h, ds))
        yield c, u


def saved_moments(h, a, save):

    path = save / ("moment%d_%d_%d.json" % (h, K, WIDTH)) if save else None
    if path and path.exists():
        assert RESUME
        rows = json.loads(path.read_bytes())
    else:
        rows = list(moments(a))
        if path:
            with path.open("x") as out:
                json.dump(rows, out)
    assert norm(rows) == BLOCK[h]
    print(
        "moments",
        h,
        len(rows),
        sha256(json.dumps(rows).encode()).hexdigest(),
        flush=True,
    )
    return rows


def envelope(h, ps, tab, a):
    """Bound N times the omitted absolute Dirichlet sum on the 2-line."""
    N = CUT[h]
    out = A(2).zeta() ** 6
    for p, u in zip(ps[:10000].tolist(), tab[:10000].tolist(), strict=True):
        x = A(1) / p**2
        out *= (1 - x) ** 6 * [
            1,
            (1 - x) ** (-6),
            1 / (1 - x * x) ** 2 / (1 - x) ** 2,
            1 / (1 - x**3) ** 2,
            (1 - x) ** (-2),
            1 / (1 - x) / (1 - x**5),
        ][u]
    Q = 2**61
    assert np.max(abs(a)) < 200

    def lower(x, y):
        # All summands are nonnegative. Even modular summation is a lower bound.
        return int(np.sum((Q // (x * x)) * y, dtype=np.uint64))

    step = 1_000_000
    use = 0
    for j in range(10000, len(ps), step):
        x = ps[j : j + step].astype(np.uint64)
        y = np.array([6, 0, 4, 6, 4, 5], dtype=np.uint64)[tab[j : j + step]]
        use += lower(x, y)
    out *= (-A(use) / Q).exp()
    sm = 0
    for j in range(1, N + 1, step):
        v = np.abs(a[j : j + step]).astype(np.uint64)
        sm += lower(np.arange(j, j + len(v), dtype=np.uint64), v)
    total = (out - A(sm) / Q) * N
    print("envelope", h, use, sm, total.str(12), flush=True)
    assert 0 < total < 1
    return total


def grid(h, rows):
    """Moments give both signs of the imaginary mesh by conjugation before tilt."""
    assert [c for c, _ in rows] == [c for c, m in blocks(CUT[h])]
    v = [C(R, A(j) / H) for j in range(T0 * H + 1)]

    def rising(z):
        w = C(1)
        u = [w]
        for k in range(1, K):
            w = w * (z + k - 1) / k
            u.append(w)
        return u

    E = acb_mat([rising(z) for z in v]).transpose()
    dp = [C(0) for _ in v]
    for off in range(0, len(rows), 50):
        batch = rows[off : off + 50]
        M = (
            acb_mat(
                [[C(A(w) / c ** (k + R)) for k, w in enumerate(m)] for c, m in batch]
            )
            * E
        )
        for i, (c, m) in enumerate(batch):
            x = C(0, -A(c).log() / H).exp()
            y = C(1)
            for j in range(len(v)):
                if j % 16 == 0:
                    y = C(0, -A(j) * A(c).log() / H).exp()
                dp[j] += y * M[i, j]
                y *= x
    la = (A(h) ** 2 / A.pi() ** 3).log()
    g = [
        v0 * (la * z).exp() * (z / 2).gamma() ** 2 * ((z + 1) / 2).gamma() ** 4
        for z, v0 in zip(v, dp, strict=True)
    ]
    return v, g


def evaluate(h, ng, i):
    v, g = ng
    t = C.zeta_zero(i).imag
    s = C(A(1) / 2, t)
    assert C.zeta_zero(i).real == A(".5") and s.zeta().contains(0)
    c, a = (
        [
            (28, 490),
            (34, 540),
            (37, 590),
            (41, 627),
            (43, 646),
            (49, 649),
            (46, 717),
            (44, 769),
            (40, 875),
            (38, 910),
            (34, 981),
        ]
        if h == 136
        else [
            (28, 490),
            (34, 540),
            (37, 590),
            (41, 627),
            (43, 646),
            (43, 711),
            (40, 787),
            (38, 846),
            (34, 965),
        ]
    )[i - 1]
    a = A(a) / 1000
    b = 3 * a - 1 / t
    N = A(CUT[h])
    pi = A.pi()
    L = A(h) ** 2 / pi**3
    assert 0 < b < 3 and abs(v[-1]) < 125

    def cost(r, x):
        return (
            L**r
            * (A(r) / 2).gamma() ** 2
            * ((A(r) + 1) / 2).gamma() ** 4
            / x.cos() ** (3 * r + 2)
        )

    scale = (
        (L.log() * s).exp()
        * (s / 2).gamma() ** 2
        * ((s + 1) / 2).gamma() ** 4
        * (b * t).exp()
    )
    tail = (
        (1 + (3 * a - b) / (3 * a + b))
        * cost(c, a)
        * N ** (1 - c)
        / (pi * (c - A(".5")) * (3 * a - b))
    )
    quad = sum(
        2 * cost(r, A(1)) * (1 + N.log()) ** 6 / (pi * (r - A(".5")) * (3 - b))
        for r in (1, 9)
    ) / ((8 * pi * H).exp() - 1)
    mesh = (
        2
        * cost(5, A("1.49"))
        * 2**6
        / (pi * A("4.5") * (A("4.47") - b))
        * ((b - A("4.47")) * T0).exp()
    )
    poly = (
        2
        * cost(R, A(1))
        * 4
        * A(2) ** 6
        * comb(124 + K, K)
        / A(WIDTH) ** K
        / (pi * A("4.5"))
        * (A(1) / H + 1 / (3 - b))
    )

    def main(z, f):
        return (f * (C(0, -b) * (z - A(".5"))).exp() / (z - s)).real

    u = sum(
        main(z, f) + (0 if j == 0 else main(z.conjugate(), f.conjugate()))
        for j, (z, f) in enumerate(zip(v, g, strict=True))
    ) / (pi * H)
    ans = (u + A(0, tail + quad + mesh + poly)) / scale
    print(
        "value",
        h,
        i,
        ans.str(14),
        abs(ans).str(12),
        [float(x / abs(scale)) for x in (tail, quad, mesh, poly, u.rad())],
        flush=True,
    )

    def deriv(z, f):
        return (f * (C(0, -b) * (z - A(".5"))).exp() / (z - s) ** 2).imag

    y = sum(
        deriv(z, f) + (0 if j == 0 else deriv(z.conjugate(), f.conjugate()))
        for j, (z, f) in enumerate(zip(v, g, strict=True))
    ) / (pi * H)
    eta = tail / (c - A(".5")) + 2 * quad + (mesh + poly) / A("4.5")
    signed = (y + A(0, eta)) / abs(scale)
    print(
        "tilted derivative",
        h,
        i,
        float((y / abs(scale)).mid()),
        float(signed.rad()),
        flush=True,
    )
    assert abs(signed) > A(".43")
    assert u.rad() / abs(scale) < A("1e-30") and y.rad() / abs(scale) < A("1e-30")
    if i < (11 if h == 136 else 9):
        assert abs(u + A(0, tail + quad + mesh + poly)) > A(".15") * abs(scale)
    return signed


TARGETS = (1, 2, 3, 4, 5, 7, 15, 64)


def waves(ps, tab, save):
    path = save / "triangles.json" if save else None
    if path and path.exists():
        assert RESUME
        return json.loads(path.read_bytes())
    ts = [C.zeta_zero(i).imag for i in TARGETS]
    sums = [[C(0) for _ in range(19)] for t in ts]
    N = CUT[41959]
    assert N < A(18).exp() < N + 1
    terms = 0
    for p, r in zip(ps.tolist(), tab.tolist(), strict=True):
        assert r
        n = p
        k = 1
        while n <= N:
            terms += 1
            tr = 2 if r == 4 else (0, 6, -2, 0, 0, 1)[r // gcd(k, r)]
            if tr:
                u = A(n).log()
                j = int(u.floor().unique_fmpz())
                v = u - j
                c = tr * u / k / A(n).sqrt()
                for t, row in zip(ts, sums, strict=True):
                    a, b = (u * t).sin_cos()
                    val = C(b, a) * c
                    row[j] += val * (1 - v)
                    row[j + 1] += val * v
            n *= p
            k += 1
    assert terms == 3878366
    print("power count", terms, flush=True)
    out = [[[z.real.str(23), z.imag.str(23)] for z in row[:18]] for row in sums]
    if path:
        with path.open("x") as f:
            json.dump(out, f)
    return out


def shifted_weil(i, pairs):
    """Build the modulated Gram matrix. Retest a rounded vector directly."""
    t = C.zeta_zero(i).imag
    z = C(A(".5"), -t)

    def f(x):
        if not x:
            return (z / 2).polygamma(1) / 4
        return sum((-(z + 2 * j) * x).exp() / (z + 2 * j) ** 2 for j in range(60)) + C(
            A(0, "1e-50"), A(0, "1e-50")
        )

    h = [f(x) for x in range(19)]
    s = [C(A(a), A(b)) for a, b in pairs]
    co = [
        C(
            2
            * (
                2 * A(41959).log()
                + 3 * ((z / 2).digamma() - A.pi().log())
                + 6 * (h[0] - h[1])
                - s[0]
            ).real
        )
    ] + [-6 * (h[j + 1] - 2 * h[j] + h[j - 1]) - s[j] for j in range(1, 18)]
    M = acb_mat(
        [
            [co[a - b] if a >= b else co[b - a].conjugate() for b in range(18)]
            for a in range(18)
        ]
    )
    y = M.inv() * acb_mat([[1]] * 18)

    def fix(x):
        return int((x.mid() * 1000000 + A(".5")).floor().unique_fmpz())

    w = [C(fix(z.real), fix(z.imag)) for z in y.entries()]

    def value(w):
        v = acb_mat([[x] for x in w])
        return (v.transpose().conjugate() * M * v)[0, 0].real / abs(sum(w)) ** 2

    print("W", i, value([1] * 18).str(10), value(w).str(12), flush=True)
    return value(w)


def good_data(s):
    return (
        len(s) == 5133
        and sha256(s.encode()).hexdigest()
        == "aa45591ec7c875fa0392ba23e50d4e23a9fe32397c58c87f86748ec53a3cd0ea"
    )


def spin_ledger(data):
    assert good_data(data)
    M = 50000
    sieve = bytearray(b"\1") * (M + 1)
    primes = []
    for i in range(2, M + 1):
        if not sieve[i]:
            continue
        primes.append(i)
        if i <= isqrt(M):
            sieve[i * i :: i] = bytes(1 + (M - i * i) // i)
    return [(p, int(c) - 4) for p, c in zip(primes, data, strict=True) if p != 41959]


def compare_window(row, ledger, which, t):
    d = A("1.5")
    P = 41959
    M = 50000
    phi = (1 + (1 if which == 1 else -1) * A(5).sqrt()) / 2
    value = A(P).log() + C(A("1.5"), t / 2).digamma().real - A.pi().log()
    for p, v in ledger:
        a = (1 if v > 0 else -1) * [0, 1, 2, phi, 1 - phi][abs(v)]
        q = A(p).log()
        m, b, n, i = A(2), A(a), p, 1
        while n <= M:
            value -= b * q * (i * t * q).cos() / n**2
            m, b = b, a * b - m
            i += 1
            n *= p
    value += A(0, 2 * (A(M).log() + 1) / M)

    def W(y):
        return d / (d * d + (t - y) ** 2)

    def pair(y):
        return W(y) + W(-y)

    x = W(0) + sum(pair(y) for y in row)
    S = C(d, t)
    alpha = 1 / A.pi()
    c = alpha * (A(P).log() + (24 / A.pi()).log())
    assert c > 0 and abs(S) < 24
    s = sum(
        (-1) ** k
        * (S / 48) ** (2 * k + 1)
        * (c / (2 * k + 1) + alpha / (2 * k + 1) ** 2)
        for k in range(30)
    )
    err = pair(A(48)) / 2 + 4 * (c + alpha) / A(2) ** 61
    x += 2 * s.real + A(0, err + A("1e-25"))
    return value, x, x - value


def res(x, y):
    return 4 * x**4 / ((x * x + y * y) * (4 * x * x + y * y))


def scales(roots, spin):
    # Entire doublet coordinate boxes, before the optional central exchange.
    ctx.prec = 180
    ledger = spin_ledger(spin)
    assert len(ledger) == 5132
    for j, seq in enumerate(roots, 1):
        assert (
            sha256(seq.encode()).hexdigest()
            == [
                "83b2f19a59cde1b6b2d993b760bdaf9d04b62ea60ea73b91a658e51e8f70ef1d",
                "5eceb7d1cb5268ee24e32af7457492dfc4a6731dccafc906caed6bcd1697068d",
            ][j - 1]
        )
        y = [A(t) + A(0, ".00171") for t in seq.split()]
        assert len(y) == 178 and all(x > A(".14") for x in y)
        for t in [A(13), A("13.5"), A("16.375"), A("22")]:
            value, x, diff = compare_window(y, ledger, j, t)
            print(
                "window",
                j,
                float(t),
                float(value.mid()),
                float(diff.lower()),
                float(diff.upper()),
                flush=True,
            )
            if t == 13:
                assert diff.contains(0)
            if t == A("13.5"):
                assert A(".038") < diff < A(".058")
            if t == A("16.375"):
                assert A(".054") < diff < A(".079")
            if t == 22:
                assert A("-.403") < diff < A("-.237")
        for scale in [A("1e-34") / 4, A(".01")]:
            assert (
                2 * sum(res(scale, u) for u in y) + A("1e-3") * scale**4
                < 100000 * scale**4
            )
    eps = F(1, 10**34)
    x = eps / 4
    assert res(x, eps) == F(1, 85)
    print("calibration", -1 + 2 * res(x, eps), flush=True)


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


JOIN = ((0, 1, 1, 2, 1), (0, 1, 1, 4, 3), (0, 2, 2, 4, 3))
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
        if v in JOIN:
            kinds[(JOIN.index(v), *sorted([len(h), len(k)]))] += 1
        else:
            # C supplied by J or by X+Y. Remaining P0 and T are whole.
            a, b, c = v[1], v[3], v[4]
            l = max(0, b - a)
            assert min(b - 2 * l, a - b + l, c - 2 * l) >= 0
    assert len(subs) == 59 and len(counter) == 28 and sum(counter.values()) == 3481
    print("census", kinds, [counter[v] for v in JOIN], flush=True)
    assert sum(counter[v] for v in JOIN) == 240
    return [counter[v] for v in JOIN]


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


def norm(x):
    return sha256(json.dumps(x).encode()).hexdigest()


TAB = {
    136: "bf451c2c08829e5bace5669cbf57689e5f7b9f5d3093a0e7cec055ffee38a591",
    536: "74a874f2d3298dfbb4b512a64c2602e187ac2d73aa859cdad278046e53e853e2",
    41959: "75d807b53c05e9b72b7d7e164f147f87e6a9741dedcc7ccae06ea1c78094889e",
}
COEF = {
    136: "0667005dfd833ac6a1f5d57fc33d3fe7b0e4ecc1976ff45b7ea5b01c7fd72d0d",
    536: "4cc6c3abaf57da22a74b6c15145f05ea922edb6ee3f7840a9e41e87fd47f6042",
}
BLOCK = {
    136: "6af9adf28af1749dac6c07d597148e13ed67a9d0852e37c0da54dfdf7da1263f",
    536: "ffad0dfa3278e1a6e1dc860159c3d23e72c715237370b91e0adaf53063432839",
}
WAVE = "5149bec7beb62ba9facf73cd5c5f3e764a4df8697b877460e324d7c925d02705"


# Absolute power traces, including the signs used to recover the local factors.
def logcoef(kind, j):
    if kind == 0:
        return 0
    if kind == 4:
        return 2 * (-1) ** j
    return (0, 6, -2, 0, 0, 1)[kind // gcd(j, kind)]


def verify_local(t, k, coeff):
    return k * coeff == sum(logcoef(t, j) * local(t, k - j) for j in range(1, k + 1))


def cone_data(v):
    m, x, y, z, w = v
    p = x + y
    b = m + z
    j = p + z
    d = b + w
    excess = p + 4 * z + 3 * w
    assert excess == 3 * (d - m) + j == 4 * d - 3 * m - (m + w - p)
    if m == 1:
        assert (excess < 0) == (d == 0 and j in (1, 2))
        assert (excess < 0) == (b == w == 0 and 2 <= p <= 3)
    return excess


def line_algebra():
    assert census() == [150, 30, 60]
    for h in (W1, W2, (1, 1, 2, -1, 0), (1, 2, 1, -1, 0)):
        D, S, T = matrices(h)
        assert cone5(h) and copositive(D) and copositive(S) and cone_data(h) < 0
        print("witness", h, cone_data(h), [str(x)[:10] for x in T])
    V = (1, -1, -1, 0, 1)
    D, _, T = matrices(V)
    assert [int(x.unique_fmpz()) for x in T] == [0, 4, 0, 0, 0]
    assert [dot(v, V) for v in D] == [4 * x for x in V]
    assert dot(V, W1) == -1
    assert dot(V, (1, 2, 1, -1, 0)) == -2
    assert dot(V, (3, 1, 1, -2, 1)) == 2
    u = 0
    for v in product(range(5), range(-5, 8), range(-5, 8), range(-5, 6), range(6)):
        if cone5(v):
            u += 1
            assert cone_data(v) >= -2 * v[0]
    print("cone checks", u, flush=True)
    return u


def compact_bound(indices):
    s = A("1.5")
    q = arb_series([s, 1], prec=2).zeta()
    k = 1 / s + 1 / (s - 1) + (s / 2).digamma() / 2 - A.pi().log() / 2 + q[1] / q[0]
    return 2 * (1 + A("1e-18")) * k - sum(
        4 / (1 + C.zeta_zero(i).imag ** 2) for i in indices
    )


def mass():
    for marks, b in [
        (range(1, 12), ".036815"),
        (range(1, 10), ".039854"),
        ((3, 5, 15, 64), ".081122"),
    ]:
        v = compact_bound(marks)
        print("mass bound", v.str(17))
        assert 0 < v < A(b)
    x = A("0.08")
    assert 33 * 4 * (x**2 + A("2.25")) / (A("1.5") * x**4) < 5_000_000
    x = A(".036")
    assert 50 * 4 * (x**2 + A("2.25")) * A("1e-8") / (A("1.5") * x**4) < A("1.95")
    assert 33 + A(41959).log() + (A("1.5").digamma() - A.pi().log()) + 4 < 50


def square_series(n):
    return {j * j: F((-1) ** sum(factors(j)), j) for j in range(1, isqrt(n) + 1)}


def factors(n):
    d = 2
    while d * d <= n:
        while n % d == 0:
            yield 1
            n //= d
        d += 1
    if n > 1:
        yield 1


def prod_trunc(a, b, n):
    acc = {}
    for j, x in a.items():
        for k, y in b.items():
            if j + k <= n:
                acc[j + k] = acc.get(j + k, 0) + x * y
    return {k: v for k, v in acc.items() if v}


def p_series(p):
    # Invert l([p])=p*l degree by degree.
    n = p * p
    log = square_series(n)
    poly = {}
    for k in range(1, n + 1):
        t = p * log.get(k, 0)
        power = poly
        for j in range(2, isqrt(k) ** 2 + 1):
            power = prod_trunc(power, poly, k)
            if j in log:
                t -= log[j] * power.get(k, 0)
        if t:
            poly[k] = t

    def red(a):
        a = F(a)
        return a.numerator * pow(a.denominator, -1, p) % p

    return {j: red(a) for j, a in poly.items() if red(a)}


def euler_checks():
    for t in range(6):
        for k in range(1, 29):
            assert verify_local(t, k, local(t, k))
    for p in (2, 3, 5, 7):
        assert p_series(p) == {p * p: p - 1}
    assert A(".5").zeta() < 0
    assert A(1) / 4 / A(".5").zeta() < 0
    # The signed pair shift response at t=x and the symmetrized derivative.
    assert -1 + 2 * (F(1, 10) + F(1, 26)) == F(-47, 65)
    assert F(8, 3) * (1 - F(1, 4)) == 2
    print("formal p-series and Euler traces OK")


def shift_operator(f, d=4, a=1, b=F(4, 3)):
    return [d * y - a * f[(j + 1) % len(f)] - b * f[j - 1] for j, y in enumerate(f)]


def inverse_orbit(v):
    # Rational inverse with both tails wrapped cyclically.
    # Use a rational model with r+=6, r-=1/3.
    n = len(v)
    u = sum((F(1, 6)) ** i for i in range(n))
    assert u > 0
    return [
        sum(
            F(1, 6) ** a * F(1, 3) ** b * v[(j + a - b) % n]
            for a in range(n)
            for b in range(n)
        )
        / (6 * (1 - F(1, 6) ** n) * (1 - F(1, 3) ** n))
        for j in range(n)
    ]


def truncated_germ(j, L, order):
    # First j terms of exp(Lw) times a regularized germ of order j.
    # order counts derivatives of the unregularized function.
    t = [
        F(
            (-1) ** k * (k + 1) * prod(range(j - k, j - k + order)),
            prod(range(j, j + order)),
        )
        for k in range(j)
    ]
    t += [F(0)] * order
    v = [
        sum(t[k] * F(L ** (i - k), factorial(i - k)) for k in range(i + 1))
        for i in range(j + order)
    ]
    return t, v


def unscale(v, L):
    return [
        sum(v[k] * F((-L) ** (i - k), factorial(i - k)) for k in range(i + 1))
        for i in range(len(v))
    ]


def transport():
    z = [F(1, 2), F(13, 8), F(13, 8)]
    assert z[0] * shift_operator(z)[0] == -F(43, 48) < F(5, 12)
    for n in range(1, 14):
        f = [F((-1) ** j * (3 * j + 1), j + 2) for j in range(n)]
        assert inverse_orbit(shift_operator(f, F(19, 3), 1, 2)) == f
    for j in range(1, 10):
        for order in range(5):
            t, v = truncated_germ(j, 73, order)
            assert unscale(v, 73) == t
    a = 3 - A("2.4") * (-A(".26096") / 8).exp()
    b = (12 - a) / 14
    assert A(".80878393") < b < A(".80878394")
    assert A(".12297510") < A(".8") - a < A(".12297511")
    print("split costs", a.str(16), b.str(16), (5 * (1 - a)).str(16))


def controls():
    reject = []

    def plant(label, ok):
        assert not ok, label
        reject.append(label)

    for t in range(6):
        for k in (1, 2, 3, 5):
            plant(("factor", t, k), verify_local(t, k, local(t, k) + 1))
    for i in range(5):
        v = list(JOIN[1])
        v[i] += 1
        rows = [W1, W2, (1, 1, 2, -1, 0), (1, 2, 1, -1, 0), (1, 0, 0, 1, 0)]
        plant(("37 multiplicity", i), all(dot(v, w) == cone_data(w) for w in rows))
    for j in range(1, 7):
        for order in (0, 1, 2):
            t, v = truncated_germ(j, 37, order)
            v[-1] = 0
            plant(("lost leading coefficient", j, order), unscale(v, 37) == t)
    for n in range(2, 10):
        f = [F(i + 1, i + 2) for i in range(n)]
        bad = shift_operator(f, F(19, 3), 1, -2)
        plant(("wrong inverse sign", n), inverse_orbit(bad) == f)
    for p in [2, 3, 5, 7]:
        plant(("height one", p), p_series(p) == {p: 1})
    for k in (0, 1, 2, 3, 5):
        x = F(1, 4)
        plant(
            ("bad scale coefficient", k),
            (k * x**2 / (x**2 + 1) - (2 * x) ** 2 / ((2 * x) ** 2 + 1)) / 3
            == res(x, F(1)),
        )
    for h, seq in enumerate(ROOTS):
        plant(
            ("first atom missing", h),
            sha256(seq.split("\n", 1)[1].encode()).hexdigest()
            == sha256(seq.encode()).hexdigest(),
        )
    for i in [0, 1, 2, 127, 512, 1023, 5000]:
        plant(
            ("spin code", i),
            good_data(SPIN[:i] + str((int(SPIN[i]) + 1) % 9) + SPIN[i + 1 :]),
        )
    assert len(set(reject)) == len(reject) == 73
    print("REJECT", len(reject), reject, flush=True)
    return len(reject)


def main():
    global RESUME
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selftest", action="store_true")
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--resume", action="store_true")
    p.add_argument(
        "--base", type=Path, help="optional authentic two-million prime trace CSV"
    )
    args = p.parse_args()
    RESUME = args.resume
    save = args.checkpoint
    assert not RESUME or save
    if save:
        save.mkdir(exist_ok=True, parents=True)
    print("flint", flint.__version__, "numpy", np.__version__, flush=True)
    if args.base:
        assert (
            sha256(args.base.read_bytes()).hexdigest()
            == "beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b"
        )
        p, o, t, x, y = np.loadtxt(args.base, delimiter=",", dtype="i8").T
        c = np.where(y == 0, x, np.where(x == 0, y * 3, -y * 4))
        assert "".join(str(int(v) + 4) for v in c[p <= 50000]) == SPIN
        assert list(
            zip(
                p[(p <= 50000) & (p != 41959)],
                c[(p <= 50000) & (p != 41959)],
                strict=True,
            )
        ) == spin_ledger(SPIN)
    ctx.prec = 348
    line_algebra()
    euler_checks()
    transport()
    mass()
    scales(ROOTS, SPIN)
    cnt = controls() if args.selftest else 0
    for h, num, height in [(136, 11, 56), (536, 9, 49)]:
        ctx.prec = 348
        ps, tab = order_table(h, save)
        a = generate(h, ps, tab)
        envelope(h, ps, tab, a)
        rows = saved_moments(h, a, save)
        assert (
            A(height).zeta_nzeros() == num
            and C.zeta_zero(num).imag < height < C.zeta_zero(num + 1).imag
        )
        g = grid(h, rows)
        for i in range(1, num + 1):
            evaluate(h, g, i)
        a = None
    ctx.prec = 115
    vals = waves(*order_table(41959, save), save)
    assert norm(vals) == WAVE
    for i, row, b in zip(
        TARGETS,
        vals,
        [
            "2.973103",
            "2.622494",
            "1.562360",
            "3.268258",
            "1.919608",
            "2.113774",
            "1.414529",
            "1.806447",
        ],
        strict=True,
    ):
        assert abs(shifted_weil(i, row) - A(b)) < A(".000001")
    print("PASS", cnt, "rejected", flush=True)


# Pinned spin observations, in the order a then b.
ROOTS = (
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
SPIN = (
    "8387054541331105738144343234038523575584153583404045117714104404744437304744311300754804"
    "4331444443573505404434443331300545503085057815404484341541533305805373188750585445040138"
    "4241815714331445771815031510454130143545858568055841334455456505083335163144331744330044"
    "0464443734480708473445708034133434434530753234455414314047315844188815571380044543804811"
    "3143334083343034417458835744400538051343544178515447143534164545043001188345887443551043"
    "1075735134144343843314743411384034350330004480510418174544101754318845548115007544355078"
    "3380857713543087741580358483113711444330745440571040334514558811418503154345540760814384"
    "7418854808470554487780437350743348371442315543341540344784774331444324745501547415470780"
    "4434351434407314340841077843040441184484457845555774330475443444334044313485513305400473"
    "8514884544351834315434054470445523044730330784410465445451555601136257137454385454337785"
    "7370537558430034315011013458554737545341114434154444710370570558484483807474447873554288"
    "3154443371834341407371555834544133384175844018701514038451754043040453405144814814830541"
    "0354474735445583380455107113385547841345700031387081141144554341215083454530345447447855"
    "1810112113341480741534844150507144154345214157343308884834045075174455514430138517470334"
    "1748435345350337444715445845374488118104441743385815754484854845037015881445010473550648"
    "3511453634088034811408347085453175453877335683573444744371124558441745040843848784504154"
    "3848503704344305533343145353088804014533154334453134584103054534073575040854443743777513"
    "7458568087543447584140405471743344331554750831483436444443103544844034438507314451588144"
    "4834544085357455751748483583000751444358178333483445451575553354187138344441704417413318"
    "5045041347383543347433348813814744854854718344340481504345150477053003514451145588087344"
    "3145305513544783143105577343473538775088683110175341547485800801014438430417731810433481"
    "5744040354410021046837434574737554153488884544183555658848855553437380355807750117477445"
    "5417753404474543185304585744841437845743437441755340555458714157706747005840485734537547"
    "5341437844410551438430438335443055481113338480834056380543745578448457844440451463733340"
    "4740071831374801330444345531373753444434443844537571753055433773043343481384044411743584"
    "3554114061773434147584581540504538545541438384440334503143714303473403407543374408030415"
    "5057740417410451555144053734783054853377451808445541031148034158838412348348004735307114"
    "4704544803471585800804470443406485500543755433350751558335343334443385034350451733471443"
    "3548858533437048435114003051015343434144848310384815038347443373107341444518517458444343"
    "3745046874537403014355573445555341455174477050850433454331337588513755758048055314178574"
    "4374553357374425340405753448547335404704554344430453746313773773545583155650348845534508"
    "1054433557784500834470144844487344455356053353547014744541400138523504701083553443335145"
    "8703073834757484405403513585407535587104554308413045353400142074385830105470350885814031"
    "1181555433773730442540054853454431733440437153870504600484141414133444153383573404403144"
    "3158114445755544583370148835533545834157355848253755047343457534154450153474445844701251"
    "4444174844614145317845750035347301340734842488313347304381117582454033403478583635540028"
    "7144343881537044518473547755555454545413374334447440740037384444434444444477135040474304"
    "5471874464584885567303054047417444555487434747048137404177504434785135533088758373735313"
    "8357435754874433358415543464350004853380040433850053404740018445003745555444445116404303"
    "4533743441578148747438545531384085445545584348838440473540083833348444858304083511544314"
    "3557301744558343370470433514341510515534344834858437438554878844434033357351454325414344"
    "4800153055380821447888874445704347354444303476553107444547453346331045543453444350747835"
    "6138078443440573141344557174443453435405518354451043445474344444444138545547453370854544"
    "4340503073434388443430371814383758314033050184451410433041451150543044154334063454447747"
    "7555508854715553851454504033755811741177504183133471552447118743744444831543431710314884"
    "3308005838378375335153844001833547374737044105713417740618345443444835118370113474504445"
    "8134135441455578043384454555757303814515551651785084438415554387354715884055850147441370"
    "3035483444501811354435454736113107351356385748545500175313853148821504044735421538654124"
    "4750434444414414585436445503451154185377113407585744874508453458578584044077454343534804"
    "0344474351380874550354353408630101480500055084355408045745474333305584144373344508835467"
    "1777545024744755377147404780515808544083438803414344453431110844530580504831234443875346"
    "1355142304418453338451414314481413701080135038513344373800445401105104577303455143830845"
    "8544444151045750440545371731887100837071814718730444031006352507778301154055343434474545"
    "3747483140587743374444504471044355345754458775534183357707014458480833546154088383404341"
    "3343137454474088343553558473055145304343754787041538853337431715741047545048474344041404"
    "3551534143584404070834343845558554427550330166573133003335300513458551851080141170311444"
    "1054063480841754183783581344805145455557445458585335584477880053884844454405443035754453"
    "4444054884503074831444541185428104385455815504455258747101437114331053870343365708315553"
    "51304043418437554147447748450"
)

if __name__ == "__main__":
    main()
