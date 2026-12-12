#!/usr/bin/env python3
"""One-colour interpolation, integer spectra and Euler continuations at 41959.
Run unoptimized with numpy, scipy and python-flint. No project imports.
"""

import argparse
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt, gcd, factorial
from pathlib import Path
import numpy as np
from flint import arb as A, acb as C, ctx, arb_mat
from scipy.linalg import svd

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


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def margins(a, d, x, theta):
    return (
        a > F(2, 3)
        and 0 < x < 1
        and max(0, 10 * d - 1, 3 * d - F(1, 2)) < theta
        and theta < x - 1 + a
        and 3 * (1 - a) < 2 * x - 1
    )


def rank(rows, q):
    M = [row[:] for row in rows]
    pos = 0
    for j in range(len(M[0])):
        pivot = next((k for k in range(pos, len(M)) if M[k][j] % q), None)
        if pivot is None:
            continue
        M[pos], M[pivot] = M[pivot], M[pos]
        u = pow(M[pos][j], -1, q)
        for k in range(pos + 1, len(M)):
            t = M[k][j] * u
            M[k] = [(a - t * b) % q for a, b in zip(M[k], M[pos], strict=True)]
        pos += 1
    return pos


def products():
    # Exact CRT average via cyclotomic divisibility, plus local recurrence.
    from flint import fmpz_poly
    from itertools import combinations
    from math import prod

    for k in range(4):
        for S in combinations([3, 5, 7], k):
            v = prod(S)
            phi = fmpz_poly.cyclotomic(v)
            units = [a for a in range(v) if gcd(a, v) == 1]
            for n in range(1, v + 1):
                u = [0] * v
                for t in units:
                    u[(-n * t) % v] += 1
                y = prod(1 if n % p == 0 else F(-1, p - 1) for p in S)
                assert fmpz_poly(u) % phi == int(y * len(units)) and (y * len(units)).denominator == 1
    for a, d, p in [(0, 1, 3), (1, -1, 5), (-2, 1, 7)]:
        # Formal X = p^(-s). Multiplying by (1-aX+dX^2) gives
        # the numerator before division by p-1 and multiplication by p^(2s-1).
        v = [1, a]
        for _ in range(9):
            v.append(a * v[-1] - d * v[-2])
        w = [-1] + [(p - 1) * x for x in v[1:]]
        reduced = [
            w[j] - (a * w[j - 1] if j else 0) + (d * w[j - 2] if j >= 2 else 0) for j in range(len(w))
        ]
        assert reduced == [-1, p * a, -p * d] + [0] * 8
    # A denominator existing in a power really must divide its valuation.
    assert all(
        (m * k) % n for n in range(2, 64) for m in range(1, n) if gcd(m, n) == 1 for k in range(1, n)
    )


def endpoint():
    # R. Li (56), continued by the Fouvry envelope up to 5/7.
    b = 3 - A("2.321") * (-A(".0007") / 8).exp()
    beta = (9 - b) / 10
    print("Li (56)", b, beta)
    return beta


# Endpoints and tabulated constants as exact fractions.
BT_DATA = """
5103/10000 51107/50000 319/625 25559/25000 1021/2000 10227/10000 5107/10000 102297/100000
5109/10000 102349/100000 5111/10000 20473/20000 639/1250 20477/20000 5113/10000 51207/50000
2557/5000 102441/100000 1023/2000 102623/100000 10231/20000 102639/100000 1279/2500 3208/3125
5119/10000 102757/100000 64/125 51573/50000 5121/10000 2063/2000 21/41 103169/100000
1281/2500 103763/100000 2563/5000 105089/100000 5127/10000 52889/50000 641/1250 2663/2500
513/1000 107887/100000 1283/2500 109167/100000 1027/2000 111171/100000 257/500 114303/100000
1029/2000 117429/100000 103/200 121983/100000 322/625 24777/20000 1031/2000 507/400
129/250 32997/25000 5161/10000 132981/100000 16/31 6663/5000 5163/10000 77989/50000
1291/2500 156181/100000 1033/2000 78193/50000 2583/5000 39151/25000 5167/10000 78389/50000
323/625 156977/100000 5169/10000 7859/5000 517/1000 39349/25000 1293/2500 631/400
207/400 79181/50000 2589/5000 79503/50000 259/500 39869/25000 2591/5000 159927/100000
1037/2000 32063/20000 14/27 80179/50000 2593/5000 160737/100000 1297/2500 80443/50000
519/1000 32271/20000 1039/2000 32497/20000 13/25 204/125 1041/2000 164649/100000
651/1250 165321/100000 5211/10000 83123/50000 1043/2000 167861/100000 261/500 168723/100000
209/400 85023/50000 523/1000 171379/100000 327/625 6877/4000 2617/5000 86241/50000
1309/2500 3461/2000 5237/10000 17337/10000 11/21 2777/1600 21/40 7/4
53/100 91/50 17/32 11733/6400 1329/2500 18603/10000 333/625 93231/50000
533/1000 186571/100000 5333/10000 93417/50000 1067/2000 187103/100000 267/500 93899/50000
5341/10000 37577/20000 2671/5000 37597/20000 5343/10000 94503/50000 1069/2000 189323/100000
1337/2500 18991/10000 5349/10000 23769/12500 107/200 209/100 5351/10000 190373/100000
669/1250 47631/25000 5353/10000 190671/100000 1071/2000 191223/100000 2679/5000 191673/100000
67/125 95999/50000 5363/10000 192343/100000 1073/2000 192673/100000 537/1000 96381/50000
5373/10000 48309/25000 2687/5000 193399/100000 336/625 48411/25000 5377/10000 193829/100000
2689/5000 194163/100000 5381/10000 97431/50000 673/1250 194911/100000 1077/2000 195009/100000
1347/2500 195279/100000 539/1000 195677/100000 337/625 48979/25000 1079/2000 196639/100000
2699/5000 993/500 27/50 199921/100000 2701/5000 50089/25000 1081/2000 2023/1000
338/625 40797/20000 541/1000 41163/20000 1353/2500 206933/100000 1083/2000 4157/2000
271/500 207929/100000 2711/5000 208389/100000 217/400 210289/100000 1357/2500 210903/100000
543/1000 212223/100000 679/1250 106119/50000 1087/2000 213851/100000 2719/5000 53827/25000
68/125 43207/20000 2721/5000 108067/50000 1089/2000 13663/6250 681/1250 110239/50000
109/200 22179/10000 1363/2500 111277/50000 2727/5000 222589/100000 273/500 233807/100000
547/1000 235981/100000 549/1000 23809/10000 11/20 47991/20000 551/1000 121589/50000
553/1000 244031/100000 111/200 61349/25000 139/250 250757/100000 279/500 251193/100000
14/25 253449/100000 561/1000 67237/25000 281/500 135717/50000 563/1000 70133/25000
141/250 287871/100000 113/200 295471/100000
"""


def tabulated():
    # Upper Darboux sum with the use of Harman's affine envelope.
    def asarb(x):
        return A(x.numerator) / x.denominator

    def pr(x):
        return x * (A(4) / 3).log() - (1 - x) * (1 - x).log() - x * x.log()

    data = list(map(F, BT_DATA.split()))
    rows = list(zip(data[::2], data[1::2], strict=True))
    z = F(".01005")
    a = F(".51")
    for i, (u, _) in enumerate(rows):
        v = min(t for _, t in rows[i:])
        assert a < u
        part = (u - a) * v
        if F(11, 21) < u <= F(17, 32):
            x = min(u, F(".523") + (v - F("1.725")) / F("13.125"))
            if x > a:
                part += (x - a) * (F("1.725") + F("13.125") * ((x + a) / 2 - F(".523")) - v)
        z += part
        a = u
    assert a == F(".565")
    f = asarb(a)
    cost = asarb(z) + A(14) / 13 * ((12 - 13 * f) / A("4.2")).log() - pr(A(4) / 7) + pr(f)
    b = 3 - A("2.4") * ((cost - A(".5")) / 8).exp()
    print("table", len(rows), z, cost, b, (9 - b) / 10)
    assert cost + 8 * (A("2.4") / A("2.321")).log() < A(".4993")
    assert A(".83207811533") < (9 - b) / 10 < A(".83207811534")
    return cost


def terminal(u, v, N0):
    assert u > 0 and v > 0 and gcd(u, v) == 1
    while True:
        if u >= v and u != v:
            u = 1 + (u - 1) % v
        elif v > N0 * u:
            v = 1 + (v - 1) % (N0 * u)
        else:
            return u, v


def endpoint_model(N0=307, cap=35):
    # All tested variables are exact. Newly assigned terminal values never
    # occur in earlier equations, including the other congruence charts.
    from collections import Counter

    assert N0 >= 300
    free = {}
    used = set()
    tasks = []
    for v in range(1, cap + 1):
        L = [terminal(u, v, N0) for u in range(1, v + 1) if gcd(u, v) == 1]
        tasks.append((v, 0, 0, L, (max(v - 1, 1), v), F(3 * v + 1, v + 2)))
    for u in range(3, cap // 2 + 1):
        if gcd(u, N0) != 1:
            continue
        for t in range(1, N0):
            if gcd(t, N0) != 1:
                continue
            cells = [t + k * N0 for k in range(u) if gcd(t + k * N0, u) == 1]
            L = [terminal(u, v, N0) for v in cells]
            assert max(cells) > 2 * u
            tasks.append((2 * u, 1, t, L, (u, max(cells)), F(u + t, t + 1)))
    for _, _, _, L, e, target in sorted(tasks):
        mult = Counter(L)
        assert e not in used and mult[e] > 0
        free[e] = (target * len(L) - sum(free.get(i, 0) for i in L)) / mult[e]
        used.update(L)
    for _, _, _, L, e, target in tasks:
        assert sum(free.get(i, 0) for i in L) == target * len(L)
    for u in range(1, 50):
        for v in range(1, 100):
            if gcd(u, v) > 1:
                continue
            assert terminal(u, v, N0) == terminal(u + v, v, N0) == terminal(u, v + N0 * u, N0)
    print("simultaneous rows", len(tasks))
    return len(tasks)


def arithmetic():
    first = endpoint()
    assert A(".83207969213") < first < A(".83207969214")
    cost = tabulated()
    for m in (7, 30, 60):
        e = F(1, 10**m)
        a = F(".6792188")
        assert margins(a, (1 + a) / 10 - e, 1 - e, a - 2 * e)
    # A missing log residue on every cofactor fiber hides the mean.
    q, r, D = 83, 41, 2
    assert prime(q) and prime(r) and q - 1 == r * D
    z = pow(2, D, q)
    assert len({pow(z, i, q) for i in range(r)}) == r
    mask = [j for j in range(q - 1) if j % r != 1]
    mat = [[pow(z, i * j, q) for i in range(r)] for j in mask]
    assert rank(mat, q) == r - 1 and rank(mat + [[pow(z, i, q) for i in range(r)]], q) == r
    assert all(
        sum(pow(z, (j - 1) * i, q) for i in range(r)) % q == (r if j % r == 1 else 0)
        for j in range(q - 1)
    )
    # Complex fourth moment by orthogonality (additive energy of the mask).
    from collections import Counter

    sizes = Counter((i + j) % (q - 1) for i in mask for j in mask)
    assert F((q - 1) * sum(v**2 for v in sizes.values()), len(mask) ** 4) - 1 == F(1, (r - 1) ** 3)
    assert all(((-1) % n) != 1 for n in range(3, 200))
    products()
    endpoint_model()
    return cost


def tensor():
    # Traces over Z[phi]. Theta = (psi^5 a)^2 = 2 + A + B - C.
    def add(x, y):
        return x[0] + y[0], x[1] + y[1]

    def neg(x):
        return -x[0], -x[1]

    def mul(x, y):
        return x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1]

    table = []
    for t in [(2, 0), (-2, 0), (-1, 0), (0, 0), (1, 0), (0, 1), (1, -1), (0, -1), (-1, 1)]:
        b = (t[0] + t[1], -t[1])
        u, v = (2, 0), t
        for _ in range(4):
            u, v = v, add(mul(v, t), neg(u))
        theta = mul(v, v)
        assert theta == add(add(mul(t, t), mul(b, b)), neg(mul(t, b)))
        table.append(theta[0])
    assert table == [4, 4, 1, 0, 1, 4, 4, 4, 4] and (table[0] + 2 * table[2]) // 3 == 2
    assert all(
        coupled(g, 1, g + 1, g + 1, 3, True)
        and coupled(g, 1, g - 1, g + 1, 1, True)
        and coupled(g, 1, g + 1, g - 1, 1, True)
        for g in [1, 3, 5]
    )
    assert all(coupled(*r) for r in [(1, 0, 1, 1, 0), (0, 0, 1, 0, 1), (0, 0, 0, 1, 1), (0, 1, 0, 0, 1)])
    print("ordinary tensor and additive spin generators", table)


def constants():
    # Elementary psi upper bound, followed by the independent K0 bulk bounds.
    assert [j - j // 2 - j // 3 - j // 5 + j // 30 for j in range(1, 6)] == [1] * 5
    assert min(j - j // 2 - j // 3 - j // 5 + j // 30 for j in range(30)) == 0
    k = sum(A(j).log() / j for j in (2, 3, 5)) - A(30).log() / 30
    assert 6 * k / 5 + 5 * (1 + A(N + 1).log()) * (1 + A(N).log() / A(6).log()) / N < A("1.107")
    rho = A(3) / 2
    assert 2 * (-A(1) / 6).exp() * (A(5) / 6).cos() > 1
    # The entire ellipse is in |u|<4.5 by the Euclidean bound.
    assert (A(25) / 6) ** 2 + (A(5) / 6) ** 2 < A("4.5") ** 2
    assert 4 * 256 * A(27).exp() * 2 * 10 < 10**18
    assert 16 * 10**18 * rho ** (-288) / (1 - 1 / rho) < A("1e-20")
    assert 1024 * 2 * 49**2 * (-A(98)).exp() < A("1e-30")
    assert 1024 * 2 * (A(24) - 2 * A(4).exp()).exp() < A("1e-30")


def coupled(g, h, u, v, q, center=False):
    return (
        all(type(t) == int and t >= 0 for t in (g, h, u, v, q))
        and u + v + h == q + 2 * g
        and (not center or (h == 1 and g in (1, 3, 5, 7) and q % 2 == 1 and u % 2 == v % 2 == 0))
    )


WLIST = [(2.5, t) for t in SHIFTS] + [(1.5, t) for t in range(7, 12)]


def powrows(p, c):
    # Signed coefficients G, a, b. For k=1 group by class.
    save = ctx.prec
    ctx.prec = 100
    t0 = range(7, 12)
    result = [[A(0) for t in t0] for _ in range(3)]

    def accumulate(vals, rows):
        for r, u in zip(result, rows, strict=True):
            if u != 0:
                for j, v in enumerate(vals):
                    r[j] -= u * v

    def terms(l, k):
        q = l**k
        h = A(l).log()
        w = h / q**2
        x = k * h
        # cos(7x..11x)
        a = (7 * x).cos()
        b = (8 * x).cos()
        d = 2 * x.cos()
        y = [w * a, w * b]
        for _ in range(3):
            y.append(d * y[-1] - y[-2])
        return y

    tab = [[A(0) for t in t0] for _ in range(9)]
    for l, t in zip(p, c, strict=True):
        b = tab[int(t)]
        for j, v in enumerate(terms(int(l), 1)):
            b[j] += v
    for t in range(-4, 5):
        g, _, a, b = local(t, 1)
        accumulate(tab[t], [g, a, b])
    for l, t in [(P, None)] + [
        (int(u), int(v)) for u, v in zip(p[:2000], c[:2000], strict=True) if u * u <= N
    ]:
        k = 1 if t is None else 2
        while l**k <= N:
            g, _, a, b = local(t, k)
            accumulate(terms(l, k), [g, a, b])
            k += 1
    ctx.prec = save
    for r, (f, D) in zip(result, [(3, 10), (1, 2), (1, 2)], strict=True):
        for j, t in enumerate(t0):
            r[j] += f * A(P).log() + D // 2 * (C(1.5, A(t) / 2).digamma().real - A.pi().log())
    return result


def parameters(typ):
    D, f = (10, 3) if typ == 0 else (2, 1)
    pi = A.pi()
    return A(D) / (2 * pi), (f * A(P).log() - A(D) / 2 * (2 * pi).log()) / pi


def karc(n, params):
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
    for c, h in WLIST:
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
        854807811951,
        1621615573788,
        1449761826636,
        1215092703088,
        973180650752,
        755752004652,
        572440769973,
        426514677513,
        314162419122,
        229204751097,
        166341832226,
        120353215967,
        86863674482,
        62707409190,
        45360203276,
        32895433575,
        23947117859,
        17510462187,
        12859077497,
        9481821009,
        7012653134,
        5191959738,
        3838892694,
        2831005787,
        2078005750,
        1513993598,
        1094049592,
        781506691,
        549506183,
        381121047,
        259342494,
        171529915,
        111107134,
        69712942,
        41540594,
        24260655,
        12937629,
        5741831,
        3178753,
        35000000000,
    ],
    [
        3654348055958,
        6602671694668,
        5998804297208,
        5088020040184,
        4200647298395,
        3456080124252,
        2822693737323,
        2324686471267,
        1934709748541,
        1620621372570,
        1371667533702,
        1167636036491,
        993641630449,
        844200269202,
        713639038788,
        598502348118,
        497346588660,
        408810834118,
        332110240928,
        266445619258,
        210904532352,
        164620636181,
        126594376160,
        95874258522,
        71488407988,
        52418459904,
        37788215935,
        26750329930,
        18546253801,
        12601750761,
        8365839577,
        5389064311,
        3381153587,
        2051369784,
        1183043570,
        659739028,
        336603857,
        144539890,
        71493659,
        250000000000,
    ],
]


def reject_seven(obs, duals=DUALS):
    # Exclude the first orbit in a closed box. Then test the complementary domain.
    a = A(".45")
    for k, row in enumerate(duals):
        *c, u = [A(v) / 10**13 for v in row]
        lim = [3, 36][k]
        assert sum(abs(t) * (A(j) / 4).cosh() for j, t in enumerate(c)) < lim and 0 < u < A(".1")
        cost = sum(t * (v - 7) for t, v in zip(c, obs[:39], strict=True)) + u * (33 - A(14) / 3)
        assert cost < (A(".943") if k == 0 else A("-.954"))
        assert 2 * lim * (A(4) / 30) ** 8 * (4 + 30**2) < u
        # Second derivative from the exponential type, and from Cauchy outside.
        bound = lim * 21**2 * (A(1) / 8).cosh() ** 8 + 2 * u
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
        count = segment(C(0.5, a), C(0.5, 10), 0, bound) + segment(C(0.5, 10), C(0.5, 30), 0, far)
        count += segment(i * a, C(0.5, a), A(".25") if k == 0 else 0, bound)
        if k == 0:
            count += segment(C(0.5), C(0.5, a), A(".25"), bound)
            count += segment(C(0), i * a, A(".5"), bound)
            count += segment(C(0), C(0.5), A(".5"), bound)
        print("g=7 branch", k, "cost upper", cost.upper(), "segments", count)


# x, y and total mass for the complete list of orbits below 48.
SEEDS = [
    """
0.12193684029197094 0.33596585151015756 4
0.07030321050086372 0.6721650020302702 4
0.19047757482002695 0.9855386081322581 4
0.21169599634766031 1.2385038420764107 4
0.19037406573474758 1.4795852120873636 4
0 1.7228519890560647 2
0 1.77453601351521 2
0 1.9055933620395866 2
0.13709219258608418 2.159202112819076 4
0 2.3499108406182647 2
0 2.4608646676355996 2
0 2.501004887244288 2
0 2.551953303969475 2
0.1271105920373956 2.785831232973412 4
0 2.8680413107982 2
0 3.0600240101419702 2
0.031231409885500654 3.1010883200865775 4
0.1398931717518025 3.4765449030174738 4
0 3.6665009250207876 2
0.16441123712307615 3.733385278209895 4
0.1497326181078123 4.001202145995318 4
0 4.1527573775974025 2
0 4.250547623275028 2
0 4.309316970775426 2
0.023059220448293182 4.487990129933069 4
0.09058747459473902 4.716369776708577 4
0 4.947737419063421 2
0.03854561425350554 4.9513606136426 4
0 5.148036484142321 2
0 5.278936753875614 2
0 5.355428580649532 2
0 5.392438834822037 2
0 5.561235862652586 2
0 5.651462650982675 2
0 5.70303195553917 2
0 5.7855557369797825 2
0 6.081299759585607 2
0 6.21785919327565 2
0 6.23012281330995 2
0 6.39650441340686 2
0 6.458560180812064 2
0.007068589537733904 6.464189314461552 4
0 6.728340504586331 2
0 6.757923229168136 2
0 6.766795687072343 2
0 6.893439028399884 2
0 7.156936703458444 2
0 7.18608725730538 2
0 7.206150595701814 2
0 7.280864862651556 2
0 7.5286787067569625 2
0 7.5881955626340405 2
0 7.6704628418826 2
0 7.724049298837588 2
0 7.795599742517692 2
0 7.892696722040783 2
0 7.984045319403134 2
0 8.102851353127319 2
0 8.211144104113199 2
0 8.309381300760432 2
0 8.401050471201051 2
0 8.489648052540813 2
0 8.576519503250147 2
0 8.665547653504312 2
0 8.754339016450652 2
0 8.844384513382947 2
0 8.936454809352632 2
0 9.030515292974744 2
0 9.125500953516505 2
0 9.220511614714079 2
0 9.3135792674778 2
0 9.405560173094294 2
0 9.496904853452431 2
0 9.58654016904196 2
0 9.676499766831993 2
0 9.76909014364338 2
0 9.859218258386965 2
0 9.951731258460118 2
0 10.04973367048137 2
0 10.139468884882898 2
0 10.228053625943852 2
0 10.321396050689668 2
0 10.40592897429801 2
0 10.487010249867582 2
0 10.575735531263229 2
0 10.6576841498491 2
0 10.749997175414345 2
0 10.838150995028604 2
0 10.937261517130276 2
0 11.03270885933916 2
0 11.134351711343287 2
0 11.237285405032978 2
0 11.340430957025402 2
0 11.43798846595197 2
0 11.536050924357692 2
0 11.628791783873492 2
0 11.724250494497943 2
0 11.813105178974212 2
0 11.90360412225353 2
0 11.988512597544531 2
0 12.075940296567087 2
0 12.157983353605733 2
0 12.239794826474952 2
0 12.326104713290142 2
0 12.4077363234257 2
0 12.49364582322707 2
0 12.575971791133902 2
0 12.66179112292117 2
0 12.745052094511568 2
0 12.82896579549302 2
0 12.917387664550285 2
0 13.002873108894033 2
0 13.088976570542107 2
0 13.174099944697495 2
0 13.260975367673657 2
0 13.347847838517554 2
0 13.433951119511576 2
0 13.52001801885277 2
0 13.605902157566893 2
0 13.691593042302122 2
0 13.776985234474182 2
0 13.862177823926597 2
0 14.00001272702725 2
0 14.085167769054129 2
0 14.170216575630896 2
0 14.255235571101466 2
0 14.340313218712547 2
0 14.425547313351757 2
0 14.511041800428622 2
0 14.596903167078068 2
0 14.683236471536176 2
0 14.77014109729402 2
0 14.857706325520796 2
0 14.946006836904733 2
0 15.03509830254122 2
0 15.125013251369687 2
0 15.215757401030379 2
0 15.307306696524632 2
0 15.399605364899935 2
0 15.49256523189598 2
0 15.58606649497217 2
0 15.679960184065763 2
0 15.774072378658827 2
0 15.868209979865465 2
0 15.962167826082874 2
0 16.0557368334811 2
0 16.148712488556605 2
0 16.24090305077092 2
0 16.332137003570214 2
0 16.42226915647734 2
0 16.51118499545096 2
0 16.598803260224262 2
0 16.685076602501184 2
0 16.76999037225664 2
0 16.85356018899289 2
0 16.93582861412768 2
0 17.016860734006876 2
0 17.096739292486482 2
0 17.17556045638297 2
0 17.25343002402936 2
0 17.33045943377372 2
0 17.40676231681166 2
0 17.482452468099662 2
0 17.55764246694859 2
0 17.632442268306416 2
0 17.706958668783866 2
0 17.781295768729738 2
0 17.855554785698516 2
0 17.929833349570266 2
0 18.004226867195484 2
0 18.078831692819815 2
0 18.153745771555677 2
0 18.229065529804906 2
0 18.304883977909938 2
0 18.381293242535868 2
0 18.458387412453913 2
0 18.536260974348338 2
0 18.615004417744714 2
0 18.69470067509739 2
0 18.775422643273888 2
0 18.857231725325605 2
0 18.9401789984853 2
0 19.024306124720987 2
0 19.109638982330292 2
0 19.196175910993578 2
0 19.28388350166181 2
0 19.372703968992955 2
0 19.462560146374184 2
0 19.55334900848567 2
0 19.64493569893233 2
0 19.737159790346674 2
0 19.82984578603245 2
0 19.922807367834626 2
0 20.01584989702279 2
0 20.10877778541257 2
0 20.201403233325138 2
0 20.2935519810697 2
0 20.38506766899522 2
0 20.475816297366453 2
0 20.56568939700993 2
0 20.65460520610132 2
0 20.742508565870033 2
0 20.829369862856154 2
0 20.91518295179873 2
0 20.999962324533808 2
0 21.08373991776969 2
0 21.166561778565043 2
0 21.248484745276123 2
0 21.329573320053957 2
0 21.409896861146184 2
0 21.489527156344646 2
0 21.568536404043297 2
0 21.64699560528569 2
0 21.724973345712492 2
0 21.80253492790777 2
0 21.879741807067294 2
0 21.956651283382065 2
0 22.033316405496603 2
0 22.10978603883523 2
0 22.186105057212444 2
0 22.262314626407246 2
0 22.338452554969667 2
0 22.414553688412248 2
0 22.490650326044864 2
0 22.56677264656438 2
0 22.6429491323159 2
0 22.719206981479996 2
0 22.795572497475266 2
0 22.872071446751118 2
0 22.94872937637844 2
0 23.025571880849075 2
0 23.102624805897516 2
0 23.179914376625256 2
0 23.257467236462016 2
0 23.33531038260442 2
0 23.41347098384612 2
0 23.49197606863393 2
0 23.570852074553486 2
0 23.650124255487825 2
0 23.729815949872965 2
0 23.809947722800427 2
0 23.890536405777762 2
0 23.971594070172852 2
0 24.053126982891367 2
0 24.13513460442255 2
0 24.21760869850606 2
0 24.30053262767844 2
0 24.383880908284638 2
0 24.467619090957804 2
0 24.551704017485452 2
0 24.636084482699825 2
0 24.7207023019191 2
0 24.80549375295489 2
0 24.89039133008032 2
0 24.975325719351353 2
0 25.060227883891827 2
0 25.145031137024663 2
0 25.229673081998218 2
0 25.31409730943727 2
0 25.398254765851828 2
0 25.482104735567304 2
0 25.56561541056337 2
0 25.64876405410719 2
0 25.731536791447652 2
0 25.813928081863033 2
0 25.895939939839224 2
0 25.977580979023088 2
0 26.058865351674918 2
0 26.139811650053463 2
0 26.220441826200947 2
0 26.300780174638085 2
0 26.380852410008096 2
0 26.460684859874885 2
0 26.54030378247346 2
0 26.61973481067428 2
0 26.69900251691073 2
0 26.778130089261243 2
0 26.85713910607223 2
0 26.936049395170922 2
0 27.014878963506728 2
0 27.09364398364823 2
0 27.172358824718913 2
0 27.251036116868075 2
0 27.32968683997085 2
0 27.4083204287549 2
0 27.486944888028535 2
0 27.565566913145275 2
0 27.64419201199209 2
0 27.722824625531032 2
0 27.801468244698736 2
0 27.880125522433648 2
0 27.958798380101683 2
0 28.037488107432498 2
0 28.11619545529602 2
0 28.194920721585916 2
0 28.273663830676142 2
0 28.352424405876377 2
0 28.43120183407844 2
0 28.509995323183038 2
0 28.58880395332732 2
0 28.667626721297196 2
0 28.746462576999033 2
0 28.825310452764274 2
0 28.90416928675029 2
0 28.98303803973173 2
0 29.061915704900194 2
0 29.140801313170996 2
0 29.2196939354769 2
0 29.298592679662725 2
0 29.377496682299647 2
0 29.4564051021717 2
0 29.535317117824764 2
0 29.614231920782082 2
0 29.693148701252582 2
0 29.772066639891094 2
0 29.850984913919508 2
0 29.9299027005303 2
0 30.008819162964592 2
0 30.087733440815846 2
0 30.166644670217817 2
0 30.245552009348106 2
0 30.324454624349663 2
0 30.40335165289952 2
0 30.48224221214112 2
0 30.56112545717923 2
0 30.64000061087783 2
0 30.71886692091095 2
0 30.79772360946964 2
0 30.87656988911316 2
0 30.955405014985907 2
0 31.03422830061224 2
0 31.11303909760142 2
0 31.191836785066535 2
0 31.27062076283079 2
0 31.349390420277036 2
0 31.42814512404713 2
0 31.50688428640931 2
0 31.585607457219087 2
0 31.66431430706677 2
0 31.743004499665798 2
0 31.821677617842656 2
0 31.900333244596606 2
0 31.97897108436869 2
0 32.05759095928166 2
0 32.136192698913646 2
0 32.214776080251326 2
0 32.29334087969373 2
0 32.37188694001449 2
0 32.4504141618065 2
0 32.52892245374127 2
0 32.6074117188666 2
0 32.68588187993788 2
0 32.76433289252912 2
0 32.842764728978246 2
0 32.921177362128404 2
0 32.99957076694899 2
0 33.077944925779995 2
0 33.15629982312192 2
0 33.23463543655673 2
0 33.31295173384682 2
0 33.39124867375191 2
0 33.46952620412812 2
0 33.54778425819522 2
0 33.626022753248805 2
0 33.70424159196235 2
0 33.78244066385745 2
0 33.86061984660312 2
0 33.93877900830167 2
0 34.016918010738884 2
0 34.09503671273899 2
0 34.1731349734534 2
0 34.25121265577979 2
0 34.32926962961479 2
0 34.40730577453784 2
0 34.48532098198847 2
0 34.56331515708554 2
0 34.641288219904155 2
0 34.71924010602038 2
0 34.797170766464035 2
0 34.87508016730282 2
0 35.04768164833633 2
0 35.125188623575205 2
0 35.202674510250326 2
0 35.28013937192818 2
0 35.35758327182282 2
0 35.435006272798624 2
0 35.51240843737316 2
0 35.58978982771992 2
0 35.6671505056711 2
0 35.7444905327203 2
0 35.821809970025214 2
0 35.89910887841032 2
0 35.97638731836948 2
0 36.053645350068585 2
0 36.13088303334809 2
0 36.208100427725626 2
0 36.28529759239849 2
0 36.362474586246144 2
0 36.439631467832726 2
0 36.51676829540947 2
0 36.59388512691715 2
0 36.670982019988465 2
0 36.748059031950454 2
0 36.8251162198268 2
0 36.90215364034021 2
0 36.97917134991467 2
0 37.05616940467778 2
0 37.13314786046298 2
0 37.21010677281179 2
0 37.28704619697606 2
0 37.36396618792013 2
0 37.440866800322986 2
0 37.517748088580475 2
0 37.59461010680738 2
0 37.671452908839534 2
0 37.74827654823594 2
0 37.825081078280796 2
0 37.90186655198557 2
0 37.978633022091024 2
0 38.055380541069205 2
0 38.13210916112547 2
0 38.208818934200416 2
0 38.28550991197182 2
0 38.36218214585664 2
0 38.43883568701286 2
0 38.51547058634138 2
0 38.59208689448795 2
0 38.66868466184499 2
0 38.74526393855343 2
0 38.82182477450453 2
0 38.898367219341694 2
0 38.97489132246228 2
0 39.05139713301932 2
0 39.12788469992332 2
0 39.20435407184398 2
0 39.28080529721191 2
0 39.35723842422035 2
0 39.433653500826864 2
0 39.51005057475496 2
0 39.58642969349585 2
0 39.66279090431001 2
0 39.73913425422881 2
0 39.815459790056174 2
0 39.89176755837017 2
0 39.968057605524535 2
0 40.04432997765032 2
0 40.12058472065739 2
0 40.196821880236 2
0 40.273041501858295 2
0 40.34924363077984 2
0 40.425428312041106 2
0 40.50159559046895 2
0 40.57774551067812 2
0 40.65387811707268 2
0 40.72999345384745 2
0 40.80609156498948 2
0 40.88217249427942 2
0 40.958236285292976 2
0 41.03428298140224 2
0 41.11031262577714 2
0 41.18632526138676 2
0 41.26232093100074 2
0 41.33829967719055 2
0 41.41426154233092 2
0 41.49020656860109 2
0 41.566134797986145 2
0 41.64204627227829 2
0 41.7179410330782 2
0 41.7938191217962 2
0 41.869680579653625 2
0 41.94552544768402 2
0 42.021353766734386 2
0 42.09716557746642 2
0 42.17296092035774 2
0 42.248739835703105 2
0 42.32450236361557 2
0 42.40024854402775 2
0 42.475978416692925 2
0 42.551692021186255 2
0 42.62738939690593 2
0 42.70307058307433 2
0 42.77873561873912 2
0 42.854384542774454 2
0 42.93001739388202 2
0 43.005634210592206 2
0 43.081235031265166 2
0 43.15681989409197 2
0 43.232388837095584 2
0 43.307941898132064 2
0 43.38347911489152 2
0 43.45900052489926 2
0 43.534506165516774 2
0 43.609996073942774 2
0 43.68547028721427 2
0 43.760928842207555 2
0 43.83637177563924 2
0 43.911799124067244 2
0 43.98721092389177 2
0 44.06260721135636 2
0 44.1379880225488 2
0 44.21335339340214 2
0 44.28870335969565 2
0 44.36403795705575 2
0 44.43935722095701 2
0 44.51466118672302 2
0 44.5899498895274 2
0 44.66522336439467 2
0 44.74048164620121 2
0 44.81572476967611 2
0 44.89095276940214 2
0 44.966165679816626 2
0 45.041363535212305 2
0 45.116546369738245 2
0 45.191714217400715 2
0 45.26686711206405 2
0 45.34200508745149 2
0 45.41712817714606 2
0 45.492236414591424 2
0 45.56732983309269 2
0 45.64240846581729 2
0 45.71747234579577 2
0 45.79252150592261 2
0 45.867555978957064 2
0 45.94257579752398 2
0 46.01758099411456 2
0 46.09257160108715 2
0 46.1675476506681 2
0 46.24250917495247 2
0 46.31745620590483 2
0 46.39238877536009 2
0 46.467306915024146 2
0 46.54221065647477 2
0 46.617100031162245 2
0 46.691975070410216 2
0 46.76683580541634 2
0 46.841682267253105 2
0 46.9165144868685 2
0 46.99133249508677 2
0 47.06613632260912 2
0 47.14092600001444 2
0 47.215701557760006 2
0 47.290463026182195 2
0 47.365210435497154 2
0 47.43994381580155 2
0 47.51466319707316 2
0 47.58936860917168 2
0 47.66406008183928 2
0 47.738737644701374 2
0 47.81340132726721 2
0 47.888051158930566 2
0 47.96268716897043 2
""",
    """
0.11595688562269627 0.33625490171940203 4
0.053348212137508066 0.672913905498718 4
0.18537412426457467 0.9864019200275875 4
0.20668859184233093 1.238543449241515 4
0.1857415510190064 1.478268825775763 4
0 1.7144015184879375 2
0 1.7698764434856193 2
0 1.91866303905629 2
0.13137473937869648 2.1597870540784654 4
0 2.3400487647281802 2
0 2.454261701521228 2
0 2.5079316452818383 2
0 2.558857079790908 2
0.12293395286411461 2.784896796809449 4
0 2.870917918690428 2
0 3.0407906138213674 2
0.029641535386515056 3.1087432167179196 4
0.1381954728562827 3.475845030353728 4
0 3.675252155830345 2
0.16175999647171865 3.7306671132309606 4
0.14849685471022206 3.998957572363188 4
0 4.1609856856487015 2
0 4.2447351937692455 2
0 4.304369988633488 2
0.02492972839914254 4.491578588146973 4
0.08579897185035966 4.7158094192947475 4
0.03992226927962452 4.947992269293037 4
0 4.949958804091179 2
0 5.151800685459169 2
0 5.28336921761143 2
0 5.34881532384995 2
0 5.387304117491568 2
0 5.586026580521632 2
0 5.637897661786995 2
0 5.680618310232048 2
0 5.810564478534795 2
0 6.0547288990528925 2
0 6.2361319850233805 2
0 6.247937008274768 2
0 6.38004738115097 2
0 6.4544668255579705 2
0.006562767198644106 6.462873923000967 4
0 6.729896428829085 2
0 6.763022087425588 2
0 6.772145591073388 2
0 6.888690821055174 2
0 7.151546598172952 2
0 7.181088863049921 2
0 7.21026532907672 2
0 7.2850713044599145 2
0 7.534124957756957 2
0 7.592798970089542 2
0 7.663314211053954 2
0 7.717046943073489 2
0 7.792563584780984 2
0 7.897977838359701 2
0 7.990151213256706 2
0 8.101165998915421 2
0 8.2094334147659 2
0 8.309211889590914 2
0 8.400904415863522 2
0 8.489200422724169 2
0 8.576138668723798 2
0 8.665620426412431 2
0 8.754517762999232 2
0 8.844615046924961 2
0 8.936759179398885 2
0 9.030783475499819 2
0 9.12566583482726 2
0 9.220475755671476 2
0 9.313475087370575 2
0 9.405453733700218 2
0 9.496864498804232 2
0 9.586544632615583 2
0 9.6764568337754 2
0 9.769097286989624 2
0 9.859232949899166 2
0 9.951685500517309 2
0 10.049684674195388 2
0 10.139399779895776 2
0 10.227961269545684 2
0 10.321311203355965 2
0 10.405857192539214 2
0 10.48698124486214 2
0 10.575747397504765 2
0 10.657748405721147 2
0 10.750095636990219 2
0 10.838275928164968 2
0 10.93737906603397 2
0 11.032810588860814 2
0 11.134410442946072 2
0 11.2373034745418 2
0 11.340403925885068 2
0 11.437932296499262 2
0 11.535975771215405 2
0 11.628711315720343 2
0 11.724178108555698 2
0 11.813044886372811 2
0 11.903566558482106 2
0 11.988491693487838 2
0 12.075943452407655 2
0 12.157998340293377 2
0 12.239830495506345 2
0 12.326145435906358 2
0 12.407776220409966 2
0 12.493690243227618 2
0 12.576008457062134 2
0 12.661825730532923 2
0 12.745075281339394 2
0 12.8289728744207 2
0 12.917395805936232 2
0 13.002870178336416 2
0 13.088967511783068 2
0 13.174082926154236 2
0 13.26093949809763 2
0 13.347822108000416 2
0 13.433923293960854 2
0 13.519955500671418 2
0 13.605865379476022 2
0 13.69158719360814 2
0 13.776960645141301 2
0 13.862158684661749 2
0 13.999981556340721 2
0 14.085143657648498 2
0 14.170199661116158 2
0 14.255225767192526 2
0 14.340310236129966 2
0 14.425550682871048 2
0 14.511050896808669 2
0 14.596917235486892 2
0 14.683254657963618 2
0 14.770162479409203 2
0 14.85772994263858 2
0 14.946031725135533 2
0 15.035123533087592 2
0 15.125037960633353 2
0 15.215780818878741 2
0 15.307328184693214 2
0 15.399624447424916 2
0 15.492581607906285 2
0 15.586080060055075 2
0 15.679971048326397 2
0 15.774080845602752 2
0 15.86821652243083 2
0 15.962173084458218 2
0 16.05574158093949 2
0 16.148717572920685 2
0 16.240909356880408 2
0 16.332145403121004 2
0 16.422280451930483 2
0 16.511199896794597 2
0 16.59882233459565 2
0 16.685100216479576 2
0 16.77001873447742 2
0 16.853593373094753 2
0 16.935866432281195 2
0 17.016902703700275 2
0 17.096784841942593 2
0 17.17560902674562 2
0 17.253480904381608 2
0 17.330511685831066 2
0 17.40681491978287 2
0 17.482504392283712 2
0 17.55769268207741 2
0 17.632489868751517 2
0 17.70700282888037 2
0 17.781335441224677 2
0 17.85558888961254 2
0 17.92986153343188 2
0 18.00424938535407 2
0 18.07884793149184 2
0 18.153753677139623 2
0 18.229063463876614 2
0 18.304872573943875 2
0 18.381274429031215 2
0 18.458362173819705 2
0 18.536229174419425 2
0 18.614966154369597 2
0 18.694656341445377 2
0 18.775372121493948 2
0 18.8571751770014 2
0 18.940118199423594 2
0 19.024243268157353 2
0 19.10957425461029 2
0 19.196108064518125 2
0 19.283812815697363 2
0 19.372632726467724 2
0 19.462490090323872 2
0 19.55328024442151 2
0 19.644868262972597 2
0 19.737094512955007 2
0 19.829783368772755 2
0 19.92274794503677 2
0 20.01579362007616 2
0 20.108724986429213 2
0 20.20135408749768 2
0 20.293506499407833 2
0 20.385025874598547 2
0 20.475778177076187 2
0 20.565654826850885 2
0 20.654574017670264 2
0 20.742480595475914 2
0 20.82934492428246 2
0 20.91516082538594 2
0 20.999942779860778 2
0 21.083722727233493 2
0 21.16654671875306 2
0 21.248471601479068 2
0 21.32956189269299 2
0 21.40988696949774 2
0 21.48951864072022 2
0 21.568529127483707 2
0 21.646989454369375 2
0 21.724968230216252 2
0 21.802530779462295 2
0 21.87973857757259 2
0 21.956648943441895 2
0 22.03331494184969 2
0 22.109785450646804 2
0 22.18610535288569 2
0 22.262315821581925 2
0 22.338454670331846 2
0 22.41455674664902 2
0 22.49065434908506 2
0 22.566777653789 2
0 22.6429551390045 2
0 22.71921399701867 2
0 22.795580523831735 2
0 22.872080477533277 2
0 22.948739396110078 2
0 23.02558286420208 2
0 23.102636717053326 2
0 23.179927168883598 2
0 23.25748085196718 2
0 23.335324752108484 2
0 23.413486026584824 2
0 23.491991692375002 2
0 23.570868175801888 2
0 23.650140719851066 2
0 23.729832652640024 2
0 23.809964529792012 2
0 23.89055317450864 2
0 23.971610651361058 2
0 24.053143222342854 2
0 24.13515034530271 2
0 24.217623783987012 2
0 24.300546903923365 2
0 24.383894227698995 2
0 24.467631315604393 2
0 24.551715022529724 2
0 24.636094159727012 2
0 24.720710561949932 2
0 24.805500528986123 2
0 24.890396578991275 2
0 24.975329423050017 2
0 25.060230049619996 2
0 25.14503179679783 2
0 25.22967229121534 2
0 25.314095144751278 2
0 25.398251322437396 2
0 25.4821001239531 2
0 25.56560975320993 2
0 25.648757481908262 2
0 25.731529440316383 2
0 25.813920089536737 2
0 25.895931443004045 2
0 25.977572110825545 2
0 26.058856239655164 2
0 26.139802414507187 2
0 26.220432578954554 2
0 26.300771018205896 2
0 26.38084343708953 2
0 26.460676153144462 2
0 26.540295414615183 2
0 26.619726844613545 2
0 26.69899500619975 2
0 26.77812307858125 2
0 26.857132631823625 2
0 26.936043486122834 2
0 27.01487364147487 2
0 27.093639264185608 2
0 27.17235471782325 2
0 27.2510326276946 2
0 27.329683969513667 2
0 27.40831817449302 2
0 27.486943244577958 2
0 27.565565872904347 2
0 27.64419156569283 2
0 27.722824762698565 2
0 27.80146895414318 2
0 27.880126792763985 2
0 27.958800200062388 2
0 28.037490466066686 2
0 28.116198342232618 2
0 28.194924127459487 2
0 28.27366774722103 2
0 28.352428825588152 2
0 28.43120675003366 2
0 28.51000072927859 2
0 28.588809844322366 2
0 28.667633092321328 2
0 28.74646942313427 2
0 28.825317768984107 2
0 28.9041770676062 2
0 28.983046278781615 2
0 29.061924394691694 2
0 29.14081044537312 2
0 29.219703499945332 2
0 29.298602663567102 2
0 29.377507071536858 2
0 29.45641588310426 2
0 29.535328275095893 2
0 29.614243433503052 2
0 29.693160544956548 2
0 29.77207879310415 2
0 29.85099735852877 2
0 29.92991541419445 2
0 30.00883211702104 2
0 30.087746609283545 2
0 30.166658034416734 2
0 30.245565547928653 2
0 30.3244683063399 2
0 30.403365450830663 2
0 30.482256116206898 2
0 30.561139461849073 2
0 30.640014688625115 2
0 30.71888102554904 2
0 30.797737710604032 2
0 30.876583990292662 2
0 30.955419131940058 2
0 31.034242434938637 2
0 31.113053240194876 2
0 31.191850930695484 2
0 31.270634906136213 2
0 31.34940454764722 2
0 31.42815922871334 2
0 31.50689838831481 2
0 31.585621588966003 2
0 31.664328477682886 2
0 31.743018688494868 2
0 31.821691809833844 2
0 31.900347457348495 2
0 31.978985351546978 2
0 32.057605299021155 2
0 32.136207110599926 2
0 32.21479056499267 2
0 32.2933554494321 2
0 32.371901606594584 2
0 32.45042892833635 2
0 32.528937320213515 2
0 32.60742668916009 2
0 32.6858969591435 2
0 32.7643480816485 2
0 32.842780026063295 2
0 32.921192766209366 2
0 32.99958627758785 2
0 33.07796053990996 2
0 33.156315534883284 2
0 33.23465123994264 2
0 33.312967623819866 2
0 33.391264644924846 2
0 33.46954224979165 2
0 33.54780037097088 2
0 33.62603892594289 2
0 33.704257817588754 2
0 33.782456935432286 2
0 33.86063615730082 2
0 33.93879535169427 2
0 34.01693438083574 2
0 34.09505310399653 2
0 34.173151380865896 2
0 34.25122907491144 2
0 34.329286056543815 2
0 34.40732220584863 2
0 34.4853374148175 2
0 34.56333158909135 2
0 34.64130464915294 2
0 34.71925653090677 2
0 34.79718718570107 2
0 34.87509657990027 2
0 35.04768164833633 2
0 35.125188623575205 2
0 35.202674510250326 2
0 35.28013937192818 2
0 35.35758327182282 2
0 35.435006272798624 2
0 35.51240843737316 2
0 35.58978982771992 2
0 35.6671505056711 2
0 35.7444905327203 2
0 35.821809970025214 2
0 35.89910887841032 2
0 35.97638731836948 2
0 36.053645350068585 2
0 36.13088303334809 2
0 36.208100427725626 2
0 36.28529759239849 2
0 36.362474586246144 2
0 36.439631467832726 2
0 36.51676829540947 2
0 36.59388512691715 2
0 36.670982019988465 2
0 36.748059031950454 2
0 36.8251162198268 2
0 36.90215364034021 2
0 36.97917134991467 2
0 37.05616940467778 2
0 37.13314786046298 2
0 37.21010677281179 2
0 37.28704619697606 2
0 37.36396618792013 2
0 37.440866800322986 2
0 37.517748088580475 2
0 37.59461010680738 2
0 37.671452908839534 2
0 37.74827654823594 2
0 37.825081078280796 2
0 37.90186655198557 2
0 37.978633022091024 2
0 38.055380541069205 2
0 38.13210916112547 2
0 38.208818934200416 2
0 38.28550991197182 2
0 38.36218214585664 2
0 38.43883568701286 2
0 38.51547058634138 2
0 38.59208689448795 2
0 38.66868466184499 2
0 38.74526393855343 2
0 38.82182477450453 2
0 38.898367219341694 2
0 38.97489132246228 2
0 39.05139713301932 2
0 39.12788469992332 2
0 39.20435407184398 2
0 39.28080529721191 2
0 39.35723842422035 2
0 39.433653500826864 2
0 39.51005057475496 2
0 39.58642969349585 2
0 39.66279090431001 2
0 39.73913425422881 2
0 39.815459790056174 2
0 39.89176755837017 2
0 39.968057605524535 2
0 40.04432997765032 2
0 40.12058472065739 2
0 40.196821880236 2
0 40.273041501858295 2
0 40.34924363077984 2
0 40.425428312041106 2
0 40.50159559046895 2
0 40.57774551067812 2
0 40.65387811707268 2
0 40.72999345384745 2
0 40.80609156498948 2
0 40.88217249427942 2
0 40.958236285292976 2
0 41.03428298140224 2
0 41.11031262577714 2
0 41.18632526138676 2
0 41.26232093100074 2
0 41.33829967719055 2
0 41.41426154233092 2
0 41.49020656860109 2
0 41.566134797986145 2
0 41.64204627227829 2
0 41.7179410330782 2
0 41.7938191217962 2
0 41.869680579653625 2
0 41.94552544768402 2
0 42.021353766734386 2
0 42.09716557746642 2
0 42.17296092035774 2
0 42.248739835703105 2
0 42.32450236361557 2
0 42.40024854402775 2
0 42.475978416692925 2
0 42.551692021186255 2
0 42.62738939690593 2
0 42.70307058307433 2
0 42.77873561873912 2
0 42.854384542774454 2
0 42.93001739388202 2
0 43.005634210592206 2
0 43.081235031265166 2
0 43.15681989409197 2
0 43.232388837095584 2
0 43.307941898132064 2
0 43.38347911489152 2
0 43.45900052489926 2
0 43.534506165516774 2
0 43.609996073942774 2
0 43.68547028721427 2
0 43.760928842207555 2
0 43.83637177563924 2
0 43.911799124067244 2
0 43.98721092389177 2
0 44.06260721135636 2
0 44.1379880225488 2
0 44.21335339340214 2
0 44.28870335969565 2
0 44.36403795705575 2
0 44.43935722095701 2
0 44.51466118672302 2
0 44.5899498895274 2
0 44.66522336439467 2
0 44.74048164620121 2
0 44.81572476967611 2
0 44.89095276940214 2
0 44.966165679816626 2
0 45.041363535212305 2
0 45.116546369738245 2
0 45.191714217400715 2
0 45.26686711206405 2
0 45.34200508745149 2
0 45.41712817714606 2
0 45.492236414591424 2
0 45.56732983309269 2
0 45.64240846581729 2
0 45.71747234579577 2
0 45.79252150592261 2
0 45.867555978957064 2
0 45.94257579752398 2
0 46.01758099411456 2
0 46.09257160108715 2
0 46.1675476506681 2
0 46.24250917495247 2
0 46.31745620590483 2
0 46.39238877536009 2
0 46.467306915024146 2
0 46.54221065647477 2
0 46.617100031162245 2
0 46.691975070410216 2
0 46.76683580541634 2
0 46.841682267253105 2
0 46.9165144868685 2
0 46.99133249508677 2
0 47.06613632260912 2
0 47.14092600001444 2
0 47.215701557760006 2
0 47.290463026182195 2
0 47.365210435497154 2
0 47.43994381580155 2
0 47.51466319707316 2
0 47.58936860917168 2
0 47.66406008183928 2
0 47.738737644701374 2
0 47.81340132726721 2
0 47.888051158930566 2
0 47.96268716897043 2
""",
    """
0.26593665843472947 0.4228068929483305 4
0.3439313805802015 0.7541884885453395 4
0.41333350469645896 1.0385036807895511 4
0.45048523467475926 1.3052419787185934 4
0.46379482446732306 1.5726864456419791 4
0.4683428091502177 1.8492284472120217 4
0.4736517659607504 2.121019927784278 4
0.4655597902320785 2.381827523041858 4
0.43664593469707663 2.6388143549794987 4
0.3750130169044655 2.895015290195115 4
0 3.100607511824987 2
0.21727797361278772 3.1967176337538885 4
0.060813913834366 3.208757499805858 4
0.2342927354302867 3.609614765485988 4
0 3.7420082637192538 2
0 3.8148476193495373 2
0.2090868676679791 3.951832863084563 4
0.10119117935776424 4.284230940267159 4
0.054741738953227495 4.337055337164355 4
0 4.406274527283156 2
0.23112349939882604 4.674547654896641 4
0.2313476490236162 4.94260366414047 4
0.023722865324781812 5.138223414774073 4
0.17362807241410855 5.269191143972165 4
0 5.575268066314141 2
0.09673003554351725 5.583447714889078 4
0 5.703403840168346 2
0 5.789779687221128 2
0.06848896498560449 6.1477042778471835 4
0 6.195175598657354 2
0 6.437146197030832 2
0.04897633364390644 6.464848130667996 4
0 6.483096591605276 2
0.021295751394880578 6.699302150870239 4
0 6.790534294671987 2
0.020173152071039164 7.11495640163343 4
0.02064678006157619 7.115194016832818 4
0 7.211221384623827 2
0 7.6821285327769715 2
0 7.711280644171594 2
0.006162630154744897 7.74032047798969 4
0.00817630009912726 7.740348586139199 4
0 7.81549481391304 2
0 8.186173021952465 2
0 8.2491287040338 2
0 8.309460868560464 2
0 8.442410017591339 2
0 8.497253739187801 2
0 8.55004075862844 2
0 8.625013813915633 2
0 8.74467328357865 2
0 8.845320521661428 2
0 8.943132697630961 2
0 9.034714070340911 2
0 9.128116455377734 2
0 9.224728971557404 2
0 9.317811434802856 2
0 9.407587027787859 2
0 9.494732415693383 2
0 9.585188706797606 2
0 9.674122377138275 2
0 9.762513385725168 2
0 9.854843242016873 2
0 9.963487304963694 2
0 10.047967456750817 2
0 10.136737761054798 2
0 10.23532693276712 2
0 10.311531858169943 2
0 10.411112878860768 2
0 10.486504114684715 2
0 10.582940135612173 2
0 10.653691915414482 2
0 10.754135332088635 2
0 10.83129920875226 2
0 10.926829219554028 2
0 11.03979423638941 2
0 11.1302528291856 2
0 11.245552947850666 2
0 11.343871092910817 2
0 11.435393646517642 2
0 11.540210571371526 2
0 11.628212688910807 2
0 11.722837055124122 2
0 11.807452522873808 2
0 11.90189349610454 2
0 11.98646936387982 2
0 12.074789478931883 2
0 12.154084944243705 2
0 12.244916857884428 2
0 12.324597259553233 2
0 12.412050299131868 2
0 12.492038972461383 2
0 12.58073414284543 2
0 12.666304113625818 2
0 12.754194630188247 2
0 12.833656968828679 2
0 12.915914848668889 2
0 13.005683605681183 2
0 13.08602327853296 2
0 13.166294327444884 2
0 13.251811682379245 2
0 13.34467408967214 2
0 13.419376208644024 2
0 13.517224177523183 2
0 13.600715106534377 2
0 13.69275782975073 2
0 13.775056382331984 2
0 13.858439730595718 2
0 14.009330224126382 2
0 14.093479923702581 2
0 14.177499043871197 2
0 14.261482879879791 2
0 14.345536760223245 2
0 14.42977343628453 2
0 14.514310013656118 2
0 14.599264458459054 2
0 14.684751730371433 2
0 14.770879613498995 2
0 14.857744338025547 2
0 14.945426111265375 2
0 15.033984707340583 2
0 15.123455300192557 2
0 15.2138447622898 2
0 15.305128685843846 2
0 15.397249406488156 2
0 15.490115309093202 2
0 15.583601664531347 2
0 15.677553186576278 2
0 15.771788386877096 2
0 15.866105605377836 2
0 15.960290378062131 2
0 16.054123730446708 2
0 16.14739097043262 2
0 16.23989035176795 2
0 16.331440801925844 2
0 16.42188818392127 2
0 16.511109926331955 2
0 16.59901773553264 2
0 16.6855581162545 2
0 16.77071120951787 2
0 16.854488816003386 2
0 16.936931413638302 2
0 17.018103376785795 2
0 17.0980872057486 2
0 17.176978903390335 2
0 17.254884826140408 2
0 17.33191819328817 2
0 17.408195014212684 2
0 17.48383155016465 2
0 17.558943632760645 2
0 17.63364558777818 2
0 17.708048627394035 2
0 17.782260700185347 2
0 17.85638623988207 2
0 17.93052320185556 2
0 18.0047630570125 2
0 18.07920150804356 2
0 18.153950238465832 2
0 18.22912788829303 2
0 18.304832754737035 2
0 18.381133529768675 2
0 18.458098880184565 2
0 18.535830883853045 2
0 18.614453467471847 2
0 18.694065916138403 2
0 18.774721769224648 2
0 18.856458673797093 2
0 18.93933371012268 2
0 19.023413585267058 2
0 19.108733179055733 2
0 19.19527507846988 2
0 19.282988185980994 2
0 19.371812702395786 2
0 19.461679604489976 2
0 19.55249206880308 2
0 19.644115793606133 2
0 19.736387114834567 2
0 19.829126088112023 2
0 19.922143512883736 2
0 20.01524432100655 2
0 20.1082330164012 2
0 20.20092087846951 2
0 20.293132241238194 2
0 20.384709585681275 2
0 20.47551795284305 2
0 20.56544799081395 2
0 20.65441715082777 2
0 20.742369592466286 2
0 20.82927523222839 2
0 20.91512776646444 2
0 20.99994171796033 2
0 21.083749062716333 2
0 21.166595900841948 2
0 21.2485392411971 2
0 21.32964388916649 2
0 21.40997957797336 2
0 21.489618502082287 2
0 21.568633289353027 2
0 21.64709537920391 2
0 21.725073784545447 2
0 21.802634215043668 2
0 21.8798385120083 2
0 21.95674433526982 2
0 22.03340505584931 2
0 22.109869817890406 2
0 22.186183732080764 2
0 22.262388163416443 2
0 22.338521083386087 2
0 22.41461746444744 2
0 22.490709699290065 2
0 22.56682803016756 2
0 22.643000975979277 2
0 22.719255746642652 2
0 22.795618635313918 2
0 22.8721153792651 2
0 22.948771479858756 2
0 23.025612471213645 2
0 23.102664126012087 2
0 23.179952585690607 2
0 23.25750440125865 2
0 23.335346470521625 2
0 23.41350585790688 2
0 23.492009484761592 2
0 23.57088368126355 2
0 23.650153596237445 2
0 23.729842468368023 2
0 23.809970771528334 2
0 23.89055525793643 2
0 23.97160793504761 2
0 24.05313502458006 2
0 24.135135963617486 2
0 24.21760251683003 2
0 24.30051807385831 2
0 24.38385720525022 2
0 24.467585542798112 2
0 24.55166003510074 2
0 24.63602960697068 2
0 24.72063622328237 2
0 24.805416326429476 2
0 24.89030258501342 2
0 24.975225863438745 2
0 25.0601173013395 2
0 25.144910381037068 2
0 25.22954286207431 2
0 25.313958474206675 2
0 25.39810828237433 2
0 25.481951666138524 2
0 25.565456888115545 2
0 25.648601257269252 2
0 25.731370920242547 2
0 25.81376033488459 2
0 25.89577149358187 2
0 25.977412969851304 2
0 26.058698860731354 2
0 26.13964769122831 2
0 26.220281337130857 2
0 26.300624010578016 2
0 26.380701340325437 2
0 26.460539566853814 2
0 26.540164862084822 2
0 26.619602774957958 2
0 26.698877797627848 2
0 26.778013042501588 2
0 26.85703001753916 2
0 26.9359484858966 2
0 27.01478639578143 2
0 27.093559867001378 2
0 27.17228322184172 2
0 27.25096904936989 2
0 27.329628293853588 2
0 27.408270359557633 2
0 27.486903225662687 2
0 27.56553356637267 2
0 27.644166872421707 2
0 27.722807571149914 2
0 27.801459143099425 2
0 27.880124233704 2
0 27.95880475912009 2
0 28.03750200560372 2
0 28.116216722138624 2
0 28.194949206251835 2
0 28.273699382959865 2
0 28.352466876578823 2
0 28.43125107515364 2
0 28.51005118777984 2
0 28.588866295402973 2
0 28.66769539502136 2
0 28.746537436495892 2
0 28.82539135189298 2
0 28.90425607845006 2
0 28.98313057547476 2
0 29.062013834114826 2
0 29.14090488095881 2
0 29.21980277997584 2
0 29.29870663489736 2
0 29.377615586771334 2
0 29.456528801812034 2
0 29.53544545621681 2
0 29.614364729782082 2
0 29.693285807391163 2
0 29.772207875898886 2
0 29.851130114489585 2
0 29.93005169177342 2
0 30.008971773753597 2
0 30.087889528580682 2
0 30.16680412231134 2
0 30.245714718184143 2
0 30.324620476404004 2
0 30.40352053070622 2
0 30.48241396230626 2
0 30.561299853210194 2
0 30.640177430744476 2
0 30.719046137112574 2
0 30.797905450062746 2
0 30.876754579959425 2
0 30.955592427010355 2
0 31.03441795433846 2
0 31.11323059234944 2
0 31.192030156693534 2
0 31.270816323033902 2
0 31.349588285194024 2
0 31.428345030405954 2
0 31.507085898616655 2
0 31.585810743187356 2
0 31.664519526046288 2
0 31.743211869981234 2
0 31.82188708274363 2
0 31.90054455118968 2
0 31.97918400785891 2
0 32.057805422019335 2
0 32.136408731900666 2
0 32.21499373208488 2
0 32.29356016014578 2
0 32.37210781019699 2
0 32.45063655397285 2
0 32.52914630226698 2
0 32.607636979502026 2
0 32.686108524065446 2
0 32.76456088944536 2
0 32.84299403847638 2
0 32.921407940408 2
0 32.999802571887685 2
0 33.07817791431393 2
0 33.15653394726364 2
0 33.23487064457395 2
0 33.31318797437062 2
0 33.39148589787916 2
0 33.46976436478903 2
0 33.54802330894341 2
0 33.6262626477761 2
0 33.70448228433747 2
0 33.78268210919815 2
0 33.86086200176513 2
0 33.93902183218009 2
0 34.017161464243166 2
0 34.095280758771814 2
0 34.173379576919864 2
0 34.25145778346002 2
0 34.32951524998945 2
0 34.40755185776542 2
0 34.48556749993643 2
0 34.5635620831755 2
0 34.641535528803786 2
0 34.719487773416155 2
0 34.79741876898013 2
0 34.87532848243044 2
0 35.04768164833633 2
0 35.125188623575205 2
0 35.202674510250326 2
0 35.28013937192818 2
0 35.35758327182282 2
0 35.435006272798624 2
0 35.51240843737316 2
0 35.58978982771992 2
0 35.6671505056711 2
0 35.7444905327203 2
0 35.821809970025214 2
0 35.89910887841032 2
0 35.97638731836948 2
0 36.053645350068585 2
0 36.13088303334809 2
0 36.208100427725626 2
0 36.28529759239849 2
0 36.362474586246144 2
0 36.439631467832726 2
0 36.51676829540947 2
0 36.59388512691715 2
0 36.670982019988465 2
0 36.748059031950454 2
0 36.8251162198268 2
0 36.90215364034021 2
0 36.97917134991467 2
0 37.05616940467778 2
0 37.13314786046298 2
0 37.21010677281179 2
0 37.28704619697606 2
0 37.36396618792013 2
0 37.440866800322986 2
0 37.517748088580475 2
0 37.59461010680738 2
0 37.671452908839534 2
0 37.74827654823594 2
0 37.825081078280796 2
0 37.90186655198557 2
0 37.978633022091024 2
0 38.055380541069205 2
0 38.13210916112547 2
0 38.208818934200416 2
0 38.28550991197182 2
0 38.36218214585664 2
0 38.43883568701286 2
0 38.51547058634138 2
0 38.59208689448795 2
0 38.66868466184499 2
0 38.74526393855343 2
0 38.82182477450453 2
0 38.898367219341694 2
0 38.97489132246228 2
0 39.05139713301932 2
0 39.12788469992332 2
0 39.20435407184398 2
0 39.28080529721191 2
0 39.35723842422035 2
0 39.433653500826864 2
0 39.51005057475496 2
0 39.58642969349585 2
0 39.66279090431001 2
0 39.73913425422881 2
0 39.815459790056174 2
0 39.89176755837017 2
0 39.968057605524535 2
0 40.04432997765032 2
0 40.12058472065739 2
0 40.196821880236 2
0 40.273041501858295 2
0 40.34924363077984 2
0 40.425428312041106 2
0 40.50159559046895 2
0 40.57774551067812 2
0 40.65387811707268 2
0 40.72999345384745 2
0 40.80609156498948 2
0 40.88217249427942 2
0 40.958236285292976 2
0 41.03428298140224 2
0 41.11031262577714 2
0 41.18632526138676 2
0 41.26232093100074 2
0 41.33829967719055 2
0 41.41426154233092 2
0 41.49020656860109 2
0 41.566134797986145 2
0 41.64204627227829 2
0 41.7179410330782 2
0 41.7938191217962 2
0 41.869680579653625 2
0 41.94552544768402 2
0 42.021353766734386 2
0 42.09716557746642 2
0 42.17296092035774 2
0 42.248739835703105 2
0 42.32450236361557 2
0 42.40024854402775 2
0 42.475978416692925 2
0 42.551692021186255 2
0 42.62738939690593 2
0 42.70307058307433 2
0 42.77873561873912 2
0 42.854384542774454 2
0 42.93001739388202 2
0 43.005634210592206 2
0 43.081235031265166 2
0 43.15681989409197 2
0 43.232388837095584 2
0 43.307941898132064 2
0 43.38347911489152 2
0 43.45900052489926 2
0 43.534506165516774 2
0 43.609996073942774 2
0 43.68547028721427 2
0 43.760928842207555 2
0 43.83637177563924 2
0 43.911799124067244 2
0 43.98721092389177 2
0 44.06260721135636 2
0 44.1379880225488 2
0 44.21335339340214 2
0 44.28870335969565 2
0 44.36403795705575 2
0 44.43935722095701 2
0 44.51466118672302 2
0 44.5899498895274 2
0 44.66522336439467 2
0 44.74048164620121 2
0 44.81572476967611 2
0 44.89095276940214 2
0 44.966165679816626 2
0 45.041363535212305 2
0 45.116546369738245 2
0 45.191714217400715 2
0 45.26686711206405 2
0 45.34200508745149 2
0 45.41712817714606 2
0 45.492236414591424 2
0 45.56732983309269 2
0 45.64240846581729 2
0 45.71747234579577 2
0 45.79252150592261 2
0 45.867555978957064 2
0 45.94257579752398 2
0 46.01758099411456 2
0 46.09257160108715 2
0 46.1675476506681 2
0 46.24250917495247 2
0 46.31745620590483 2
0 46.39238877536009 2
0 46.467306915024146 2
0 46.54221065647477 2
0 46.617100031162245 2
0 46.691975070410216 2
0 46.76683580541634 2
0 46.841682267253105 2
0 46.9165144868685 2
0 46.99133249508677 2
0 47.06613632260912 2
0 47.14092600001444 2
0 47.215701557760006 2
0 47.290463026182195 2
0 47.365210435497154 2
0 47.43994381580155 2
0 47.51466319707316 2
0 47.58936860917168 2
0 47.66406008183928 2
0 47.738737644701374 2
0 47.81340132726721 2
0 47.888051158930566 2
0 47.96268716897043 2
""",
    """
0 0.14215985127620423 2
0 0.7362172709055851 2
0 1.0809611437163869 2
0 1.4594775510811269 2
0 1.5460082964360224 2
0 1.7853713930562216 2
0 2.2485453844699173 2
0 2.770587367027256 2
0 3.2383996529655885 2
0 3.4740257332334803 2
0 3.884281394613785 2
0 3.9921829105160356 2
0 4.290429185524303 2
0 4.685202601482436 2
0 4.997039560275272 2
0 5.3465389927458125 2
0.015405387020230801 5.543965146511851 4
0 5.9961173178133595 2
0 6.457374473139016 2
0 6.841979379084055 2
0.1251688597799155 7.175546947793837 4
0 7.638842754793368 2
0.004966748182883022 8.112337794313271 4
0 8.391155604324426 2
0.03045163033110653 8.862542447925152 4
0 9.134304475455728 2
0 9.644194529051058 2
0 9.948875684126381 2
0 10.11463408607754 2
0 10.780796744233466 2
0.029721137044573777 10.802169271699352 4
0 11.17173430896677 2
0 11.621433003682661 2
0 11.888358275990837 2
0 11.985423487295826 2
0 12.138149225442552 2
0 12.481405259240374 2
0 12.944876305378452 2
0 13.333454280122115 2
0 13.624531884950986 2
0 13.874368831519602 2
0 14.084929496710954 2
0 14.284120459919691 2
0 14.392671974343141 2
0 14.865607513798743 2
0 14.935013193017832 2
0 15.706795136928328 2
0 15.989216226002412 2
0 16.0215309054613 2
0 16.44967582565244 2
0 16.58554925288416 2
0 16.796281074530235 2
0 16.980759830087514 2
0 17.19555400409178 2
0 17.432558444105272 2
0 17.696801527156182 2
0 17.9895147855089 2
0 18.30406644217331 2
0 18.619495796847097 2
0 18.946253704944294 2
0 19.262918671336617 2
0 19.58013398738979 2
0 19.888708441027564 2
0 20.186608786963788 2
0 20.470592391670362 2
0 20.739273973611553 2
0 20.991212271578515 2
0 21.233397232032477 2
0 21.461932400089108 2
0 21.698273445910534 2
0 21.919108376039727 2
0 22.12307923485536 2
0 22.375393544863563 2
0 22.574300831290852 2
0 22.804033171946518 2
0 23.02123740729599 2
0 23.24590843278406 2
0 23.483644854180433 2
0 23.73343903718178 2
0 23.998651332364023 2
0 24.2821429510279 2
0 24.583541746745084 2
0 24.897434283035373 2
0 25.213850851628663 2
0 25.52225006071686 2
0 25.81611943568448 2
0 26.094154032486358 2
0 26.358746061960947 2
0 26.613327941908278 2
0 26.861802722681873 2
0 27.104094911429083 2
0 27.346853419502665 2
0 27.59079709486535 2
0 27.831862987480935 2
0 28.0816550542495 2
0 28.32226354714297 2
0 28.569978826495326 2
0 28.817008442219088 2
0 29.065033628906445 2
0 29.31404269131492 2
0 29.564346294701465 2
0 29.815939428967837 2
0 30.06883524984021 2
0 30.322979941876945 2
0 30.578212568686627 2
0 30.834307037643732 2
0 31.090722597599704 2
0 31.34750739850577 2
0 31.60399629426287 2
0 31.86033545782436 2
0 32.11621567099977 2
0 32.37174396972968 2
0 32.6269912902065 2
0 32.88208930655362 2
0 33.13722912501303 2
0 33.39232459722578 2
0 33.64778023699837 2
0 33.903068816144504 2
0 34.159310437091 2
0 34.414145472750164 2
0 34.670359395709426 2
0 35.08686047253632 2
0 35.34087004505408 2
0 35.59473213213308 2
0 35.848448039532414 2
0 36.1020190514155 2
0 36.355446430870145 2
0 36.60873142041222 2
0 36.86187524247356 2
0 37.11487909987479 2
0 37.367744176283516 2
0 37.620471636658564 2
0 37.87306262768067 2
0 38.12551827817032 2
0 38.37783969949294 2
0 38.63002798595215 2
0 38.882084215171425 2
0 39.13400944846452 2
0 39.38580473119517 2
0 39.637471093126436 2
0 39.889009548759965 2
0 40.14042109766563 2
0 40.39170672480185 2
0 40.64286740082692 2
0 40.893904082401626 2
0 41.14481771248351 2
0 41.395609220612975 2
0 41.64627952319168 2
0 41.89682952375325 2
0 42.147260113226736 2
0 42.39757217019302 2
0 42.64776656113438 2
0 42.897844140677414 2
0 43.14780575182963 2
0 43.39765222620982 2
0 43.647384384272456 2
0 43.89700303552628 2
0 44.14650897874734 2
0 44.395903002186486 2
0 44.64518588377175 2
0 44.894358391305516 2
0 45.14342128265681 2
0 45.39237530594878 2
0 45.64122119974155 2
0 45.889959693210585 2
0 46.138591506320694 2
0 46.38711734999577 2
0 46.6355379262845 2
0 46.883853928522015 2
0 47.132066041487754 2
0 47.38017494155951 2
0 47.628181296863914 2
0 47.87608576742332 2
""",
    """
0 0.2439363745257972 2
0 0.8948847478911802 2
0 1.1627211426597288 2
0 1.4939807808619603 2
0 1.921572304827883 2
0 2.203335606482073 2
0 2.528621158372817 2
0 2.9555996257366894 2
0 3.0871013538488405 2
0 3.201938641447627 2
0 3.7426215328243484 2
0 4.160048758910617 2
0 4.306244810634266 2
0 4.882420874914124 2
0 5.11103927706929 2
0 5.2650260687478045 2
0 5.557913282791741 2
0 5.7113216428973015 2
0 5.846584881307891 2
0 6.445519550513694 2
0 6.445550005513959 2
0 6.795926573815569 2
0 6.9509807379770345 2
0 7.397688326265283 2
0 7.83051388565203 2
0 8.107499688287037 2
0 8.389740245981585 2
0 8.747982892570308 2
0 9.26330812996515 2
0 9.301885106656796 2
0 9.759120451993647 2
0 9.925549571593832 2
0 10.260896951381236 2
0 10.491845228632219 2
0 10.841264822329903 2
0 11.074987515318652 2
0 11.431674165240887 2
0 11.6829506827926 2
0 11.887873583780115 2
0 12.107576830241346 2
0 12.37681440387199 2
0 12.687137445223765 2
0 12.999105152116051 2
0 13.283463195584009 2
0 13.53541044036312 2
0 13.763096285475662 2
0 14.026689082197642 2
0 14.250735432469746 2
0 14.479445570685943 2
0 14.742543708671912 2
0 15.030921972487413 2
0 15.371565097042247 2
0 15.710310947640789 2
0 16.018795563626075 2
0 16.325572290038682 2
0 16.573025762925674 2
0 16.816662132596935 2
0 17.01121687908052 2
0 17.24129360832394 2
0 17.48391375727218 2
0 17.731382687185114 2
0 17.999800382352554 2
0 18.286014194799442 2
0 18.588634837579193 2
0 18.898739271703835 2
0 19.212275407098574 2
0 19.52269803066354 2
0 19.827889519623398 2
0 20.12694444746963 2
0 20.41996632781509 2
0 20.70169449192799 2
0 20.96743655206384 2
0 21.227574564090848 2
0 21.474281299452098 2
0 21.713255351107303 2
0 21.942768233980136 2
0 22.169100486827244 2
0 22.392132749138813 2
0 22.615178665175698 2
0 22.838688597644158 2
0 23.06536075075124 2
0 23.29798407161657 2
0 23.538902100719252 2
0 23.790894776192868 2
0 24.05652855987321 2
0 24.3367854749746 2
0 24.630173524622542 2
0 24.93187277826135 2
0 25.23457655918887 2
0 25.531006228867312 2
0 25.81648123413738 2
0 26.089764743126274 2
0 26.352213501917525 2
0 26.606407779075845 2
0 26.85517417651608 2
0 27.100771437106552 2
0 27.345098796666814 2
0 27.58924252711217 2
0 27.83418325858834 2
0 28.079900148223906 2
0 28.32670702358639 2
0 28.574297392249395 2
0 28.823042302639614 2
0 29.07234663771936 2
0 29.322659334315947 2
0 29.573428161359278 2
0 29.82536155685417 2
0 30.078456303919932 2
0 30.332303459264015 2
0 30.587014780940553 2
0 30.842387589578088 2
0 31.098241614206454 2
0 31.35430055738729 2
0 31.610371512217 2
0 31.866290536672057 2
0 32.121959514102535 2
0 32.377389106641374 2
0 32.632625279465834 2
0 32.8878035607343 2
0 33.14293266808121 2
0 33.39796369584996 2
0 33.65327255208798 2
0 33.90861135208399 2
0 34.16407956904415 2
0 34.41950304708271 2
0 34.6749295162797 2
0 35.08686047253632 2
0 35.34087004505408 2
0 35.59473213213308 2
0 35.848448039532414 2
0 36.1020190514155 2
0 36.355446430870145 2
0 36.60873142041222 2
0 36.86187524247356 2
0 37.11487909987479 2
0 37.367744176283516 2
0 37.620471636658564 2
0 37.87306262768067 2
0 38.12551827817032 2
0 38.37783969949294 2
0 38.63002798595215 2
0 38.882084215171425 2
0 39.13400944846452 2
0 39.38580473119517 2
0 39.637471093126436 2
0 39.889009548759965 2
0 40.14042109766563 2
0 40.39170672480185 2
0 40.64286740082692 2
0 40.893904082401626 2
0 41.14481771248351 2
0 41.395609220612975 2
0 41.64627952319168 2
0 41.89682952375325 2
0 42.147260113226736 2
0 42.39757217019302 2
0 42.64776656113438 2
0 42.897844140677414 2
0 43.14780575182963 2
0 43.39765222620982 2
0 43.647384384272456 2
0 43.89700303552628 2
0 44.14650897874734 2
0 44.395903002186486 2
0 44.64518588377175 2
0 44.894358391305516 2
0 45.14342128265681 2
0 45.39237530594878 2
0 45.64122119974155 2
0 45.889959693210585 2
0 46.138591506320694 2
0 46.38711734999577 2
0 46.6355379262845 2
0 46.883853928522015 2
0 47.132066041487754 2
0 47.38017494155951 2
0 47.628181296863914 2
0 47.87608576742332 2
""",
]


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
            v = (1 / a**2 - 1 / a.sinh() ** 2) / 2
        L = []
        for j in range(n):
            d = A(j) / 2
            c = (d * z).cosh()
            if deriv == 0:
                L.append(h * c)
            elif deriv == 1:
                L.append(h * (u * c + d * (d * z).sinh()))
            else:
                L.append(h * ((v + u * u + d * d) * c + 2 * u * d * (d * z).sinh()))
    for c0, t in WLIST:

        def term(w):
            a = w * w - z * z
            if deriv == 0:
                return w / a
            if deriv == 1:
                return 2 * w * z / a**2
            return 2 * w * (w * w + 3 * z * z) / a**3

        L.append((term(C(c0, t)) + term(C(c0, -t))) / 2)
    return L


def ksum(points, w):
    return sum(
        k * (w / (w * w - z * z) + w.conjugate() / (w.conjugate() ** 2 - z * z)).real / 2
        for z, k in points
    )


def atom_tests(obs, label, center, real, raw, verbose=True):
    n = len(obs) - 15
    points = [(C(A(x), A(y)), int(k)) for x, y, k in (r.split() for r in raw.splitlines() if r.strip())]
    assert all(
        0 <= z.real < A(".5") and z.imag > 0 and k > 0 and k % (2 if z.real == 0 else 4) == 0
        for z, k in points
    )
    assert n in (25, 39) and center in (1, 3, 5)
    charges = [(C(0), center)] + ([(C(A(".04")), 2)] if real else [])
    assert n != 39 or (center == 1) == bool(real)
    assert not real or real == 4
    defect = obs[:]
    for z, k in points + charges:
        v = col(z, n, 0)
        defect = [a - k * b.real for a, b in zip(defect, v, strict=True)]
    # Freeze the far tail. Vary y for every other point and x only off the axis.
    js = []
    moving = []
    for l, (z, k) in enumerate(points):
        if z.imag > 35:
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
    assert max(radii) < A("4.4e-5")
    rem = [A(0) for _ in js]
    boxes = points[:]
    seconds = []
    weights = []
    for l, ix, iy in moving:
        z, k = points[l]
        a, b = (radii[ix] if ix is not None else A(0)), radii[iy]
        w = z + C(A(0, a), A(0, b))
        assert w.imag > 0 and w.real < A(".5") and (w.real > 0 if ix is not None else w.real == 0)
        boxes[l] = w, k
        seconds.append(col(w, n, 2))
        weights.append(k * (a**2 + b**2) / 2)
    br = B * arb_mat([[y.real for y in x] for x in seconds]).transpose()
    bi = B * arb_mat([[y.imag for y in x] for x in seconds]).transpose()
    for j in range(len(js)):
        rem[j] = sum((aa(br[j, k]) + aa(bi[j, k])) * w for k, w in enumerate(weights))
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
    assert margin < A(".073")
    assert all(z.imag < 48 and k == (2 if z.real == 0 else 4) for z, k in boxes)
    if n == 39:
        assert boxes[0][0].real > A(".08") and boxes[0][0].imag < 2
    return boxes, charges


def local_cap(typ, T):
    D, f = (10, 3) if typ == 0 else (2, 1)
    return (
        A(5) / 2 * (f * A(P).log() + D * A(".6") + A(D) / 2 * ((3 + T) / (2 * A.pi())).log() + A(D) / 2)
    )


def all_windows(typ, boxes, charges):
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
    v = [-u for u in positive[::-1]] + [A(0)] * sum(k for _, k in charges) + positive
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
        assert len(small) == (6 if charges[0][1] == 5 else 8)
        assert sum(k for z, k in small if z.real > A(".08")) == (24 if charges[0][1] == 5 else 16)
        s = ksum(charges + boxes, C(1.5))
        upper = s + 3 * ((density(A(48)) + a) / 48 + A(1) / 48**2)
        assert 22 < s < upper < 33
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


def finite(p, c, n):
    keep = ctx.prec
    ctx.prec = 120
    tab = [[A(0) for _ in range(n)] for _ in range(9)]
    psi = A(0)
    for l, t in zip(p, c, strict=True):
        a = tab[int(t)]
        l = int(l)
        z = 3 * A(l).log()
        psi += z / 3
        v = A(1) / l**2
        for j in range(n):
            a[j] += v
            v *= z
    assert psi > A(".99") * N
    ls = [[A(0) for _ in range(n)] for _ in range(4)]

    def consume(poly, t, k):
        vals = [poly[0]] + [
            sum((-1) ** h * comb(j - 1, h - 1) * poly[h] / factorial(h) for h in range(1, j + 1))
            for j in range(1, n)
        ]
        for row, b in zip(ls, local(t, k), strict=True):
            for j, u in enumerate(vals):
                row[j] += u * b

    for t in range(-4, 5):
        consume(tab[t], t, 1)
    for l, t in [(P, None)] + [
        (int(z), int(r)) for z, r in zip(p[:2000], c[:2000], strict=True) if z * z <= N
    ]:
        k = 1 if t is None else 2
        while (m := l**k) <= N:
            consume([(3 * A(m).log()) ** j / (k * m**2) for j in range(n)], t, k)
            k += 1
    assert p[1999] ** 2 > N
    ctx.prec = keep
    print("log jets", ls, flush=True)
    return ls


def bulk_seeds(p, c, n, nodes=144, cap=48):
    # Log Gamma and opposite half integral, one set per embedding.
    gamma = [2 * A(1.5).lgamma()] + [
        sum(
            2 * C(1.5).polygamma(k - 1).real * A(1.5) ** k * comb(j - 1, k - 1) / factorial(k)
            for k in range(1, j + 1)
        )
        for j in range(1, n)
    ]
    B = [[A(0)] * n for _ in range(2)]
    table = [[A(0), A(1)] + [A(0)] * (cap - 1) for _ in range(2)]
    for l, t in zip(p, c, strict=True):
        if l > cap:
            break
        l = int(l)
        for arr, b in zip(table, local(int(t), 1)[2:], strict=True):
            for m in range(l, cap + 1, l):
                arr[m] = arr[m // l] * b - (arr[m // l**2] if m % l**2 == 0 else 0)
    for i in range(nodes):
        X, W = A.legendre_p_root(nodes, i, weight=True)
        t = 2 * (X + 1)
        e = t.exp()
        vals = [m * (2 * m * e).bessel_k(0) for m in range(1, cap + 1)]
        h = [8 * W * e**3 * sum(vals[m - 1] * a[m] for m in range(1, cap + 1)) for a in table]
        u, v = A(0), A(1)
        for j in range(n):
            for k in range(2):
                B[k][j] += h[k] * v
            u, v = v, ((2 * j + 3 * t) * v - (j - 1) * u) / (j + 1)
    return gamma, B


def tails():
    # Polynomial in log(m), sign chosen to be positive above the cutoff.
    out = []
    t = A(N).log()
    for i in range(8):
        a = (
            [A(1)]
            if not i
            else [A(0)]
            + [A((-1) ** (i + j) * 3**j * comb(i - 1, j - 1)) / factorial(j) for j in range(1, i + 1)]
        )
        b = [sum(a[j] * comb(j, k) * t ** (j - k) for j in range(k, i + 1)) for k in range(i + 1)]
        assert all(v > 0 for v in b) and all(2 * b[k] > (k + 1) * b[k + 1] for k in range(i))
        out.append(
            18
            * (A("0.117") * b[0] + A("1.107") * sum(v * factorial(k) for k, v in enumerate(b)))
            / (t * N)
        )
    return out


def aj(L, amp):
    d = [L[0].exp()]
    for i in range(1, len(L)):
        d.append(sum((j * L[j] - amp) * d[i - j] for j in range(1, i + 1)) / i)
    return d


def tri(U, n):
    return arb_mat([[U[i - j] if i >= j else A(0) for j in range(n)] for i in range(n)])


def positive(S):
    return all(
        arb_mat([[S[i, j] for i in range(k)] for j in range(k)]).det() > 0
        for k in range(1, S.nrows() + 1)
    )


def certify(ls, gamma, bulk):
    e = aj(tails(), 0)
    e[0] -= 1
    assert max(e) < A("3.9")
    print("majorant", list(map(float, e)))
    g, h, a, b = ls
    for n in [5, 6, 7, 8]:
        tau = A(n) ** (-A(1) / 3)
        low = [2, 2, 3, 3][n - 5]
        for mate, ot in enumerate((b, a)):
            v = [x + y + z for x, y, z in zip(g, h, ot, strict=True)]
            blocks = [tri(aj(L, 10), n) for L in (g, v)]
            Y = np.vstack([np.array(K.tolist(), float) for K in blocks])
            _, s, vt = svd(Y, full_matrices=False)
            bounds = []
            for which in (0, 1):
                # Low columns orthonormal, high scaled by nominal inverse singular values.
                V = arb_mat((vt[-low:].T if not which else vt[:-low].T / s[:-low]).tolist())
                W = V.transpose() * V
                assert positive(W)
                R = [K * V for K in blocks]
                Z = sum((K.transpose() * K for K in R), arb_mat(W.nrows(), W.nrows()))
                err = A(0)
                for block in R:
                    B = tri(e, n) * arb_mat([[abs(y) for y in x] for x in block.tolist()])
                    err += sum(z * z for z in B.entries())
                err = err.sqrt()
                if which == 0:
                    assert positive(A("1.000001") * W - arb_mat(np.eye(low).tolist()))
                    cap = A(str(round(s[-low] + 0.0002, 7)))
                    assert positive(W * (cap * cap) - Z)
                    value = cap + A("1.000001") * err
                    assert value < tau
                    basis = V
                    upper = value
                else:
                    assert positive(Z - A(".999999") * arb_mat(np.eye(n - low).tolist()))
                    cap = A(str(round(s[-low - 1] - 0.0002, 7)))
                    assert positive(Z - W * (cap * cap))
                    value = cap * (1 - A("1.000001") * err)
                    assert value > tau
                bounds.append(float(value))
            # Test (IV) through its right-space identity. No analytic continuation assumed for b.
            main = aj([v + x for v, x in zip(gamma[:n], (a, b)[mate][:n], strict=True)], 0)
            tail = aj([x / 9 for x in tails()], 0)
            tail[0] -= 1
            delta = [
                sum(tail[i - j] * abs(main[j]) for j in range(i + 1)) + A("1e-14") for i in range(n)
            ]
            b0 = arb_mat([[main[j] - bulk[mate][j]] for j in range(n)])

            def norm(C):
                return sum(t * t for t in C.entries()).sqrt()

            bv = basis.transpose() * b0
            length = (bv.transpose() * (basis.transpose() * basis).inv() * bv)[0, 0].sqrt()
            size = sum((abs(t) + d) ** 2 for t, d in zip(b0.entries(), delta, strict=True)).sqrt()
            angle = upper / value
            err = sum(v * v for v in delta).sqrt() + angle * size
            lower = max(A(0), (length - err).lower())
            if n == 8:
                R = vt[-3:].copy()
                for row in R:
                    row *= np.sign(row[0])  # signs fixed below
                v0 = A(".55" if mate else "-.06")
                v = arb_mat(
                    [
                        [
                            v0 * A(float(f))
                            + (1 if not mate else -1)
                            * (A(float(g0)) + A(".30" if mate else ".43") * A(float(h0)))
                        ]
                        for f, g0, h0 in R.T
                    ]
                )
                lim = (v.transpose() * b0)[0, 0] - sum(
                    abs(y) * t for y, t in zip(v.entries(), delta, strict=True)
                )

                def loss(W):
                    return norm(tri(e, n) * arb_mat([[abs(x)] for x in W.entries()]))

                norm_tv = (
                    sum(norm(K * v) ** 2 for K in blocks).sqrt()
                    + sum(loss(K * v) ** 2 for K in blocks).sqrt()
                )
                lower = (lim - size * norm_tv / value) / norm(v)
                assert lower > A(".46" if mate else ".04")
            high = (length + err) ** 2 / n
            lo, hi = [
                [(0.023, 0.030), (0.219, 0.300)],
                [(0.027, 0.037), (0.378, 0.532)],
                [(0.009, 0.026), (0.363, 0.724)],
                [(0.00027, 0.024), (0.027, 0.561)],
            ][n - 5][mate]
            assert lower > 0 and lower**2 / n > A(str(lo)) and high < A(str(hi))
            print(
                "true",
                n,
                mate,
                low,
                bounds,
                "angle",
                float(angle),
                "score",
                float(lower**2 / n),
                float(high),
            )


from flint import arb_series


def primejet(p, n):
    save = ctx.prec
    cap = ctx.cap
    ctx.cap = n
    ctx.prec = 200
    s = arb_series([A(2)] + [A(3)] * (n - 1))
    acc = 0 * s
    for k in range(1, 80):
        mu = 1
        v = k
        for i in range(2, k + 1):
            if v % i == 0:
                mu = -mu
                v //= i
                if v % i == 0:
                    mu = 0
                    break
        if mu:
            acc += mu * (k * s).zeta().log() / k
    ctx.prec = 135
    r = [A(0) for _ in range(n)]
    for l in p:
        l = int(l)
        t = A(3) * A(l).log()
        a = A(1) / l**2
        for j in range(n):
            r[j] += a
            a *= t
    t = A(3) * A(P).log()
    for j in range(n):
        r[j] += t**j / P**2
    coeff = [r[0]] + [
        sum((-1) ** h * comb(j - 1, h - 1) * r[h] / factorial(h) for h in range(1, j + 1))
        for j in range(1, n)
    ]
    ctx.prec = save
    ctx.cap = cap
    return [acc[j] - coeff[j] + A(0, "1e-16") for j in range(n)]


def highpowers(p, c, n):
    # All omitted prime powers p^k through N^2, k>=2, hence p<=N.
    save = ctx.prec
    ctx.prec = 130
    tab = [[A(0) for _ in range(n)] for _ in range(9)]
    for l, t in zip(p, c, strict=True):
        l = int(l)
        if l * l <= N:
            continue
        a = tab[int(t)]
        v = A(1) / (2 * l**4)
        z = 6 * A(l).log()
        for j in range(n):
            a[j] += v
            v *= z
    logs = [[A(0)] * n for _ in range(4)]

    def consume(row, t, k):
        coeff = [row[0]] + [
            sum((-1) ** h * comb(j - 1, h - 1) * row[h] / factorial(h) for h in range(1, j + 1))
            for j in range(1, n)
        ]
        for terms, b in zip(logs, local(t, k), strict=True):
            for j, f in enumerate(coeff):
                terms[j] += f * b

    for t in range(-4, 5):
        consume(tab[t], t, 2)

    def add(l, t, k):
        while (m := l**k) <= N**2:
            if m > N:
                consume([(3 * A(m).log()) ** j / (k * m * m) for j in range(n)], t, k)
            k += 1

    add(P, None, 2)
    for l, t in zip(p, c, strict=True):
        if int(l) ** 3 > N**2:
            break
        add(int(l), int(t), 3)
    ctx.prec = save
    return logs


def remainder9():
    t = A(2) * A(N).log()
    y = t + A(2).log()

    def polylog(v):
        return sum(comb(7, k - 1) * (3 * v) ** k / factorial(k) for k in range(1, 9))

    r = A(2) ** (-A(3) / 2) * (1 + A(2).log() / y) ** 9
    assert r < A(".42")
    # All powers beyond N^2, degree unit.
    eps = polylog(y) * (y / A(2).log()) * A(2).sqrt() / N**3 / (1 - r)
    assert eps < A("2e-10")
    # Prime overrides past N^3. Two choices for every trace.
    t = 3 * A(N).log()
    eps += 2 * polylog(t) * t / (t - 8) / N**3
    assert eps < A("2.8e-10")
    assert 3 * A(2) ** (-80) * 4**8 < A("1e-16")
    return eps


def score9(ls, gamma, bulk, pj, pw, t):
    n = 9
    eps = remainder9()
    rows = [
        [v + a * b + z + A(0, eps * d) for v, a, z in zip(row[:n], pj, hp, strict=True)]
        for row, b, hp, d in zip(ls, local(t, 1), pw, (10, 6, 2, 2), strict=True)
    ]
    g, h, a, b = rows
    ret = []
    for i, other in enumerate([b, a]):
        blocks = [
            tri(aj(L, 10), n) for L in (g, [x + y + z for x, y, z in zip(g, h, other, strict=True)])
        ]
        T = arb_mat(blocks[0].tolist() + blocks[1].tolist())
        u, s, vt = svd(np.array(T.tolist(), float), full_matrices=False)
        V = arb_mat(vt[-3:].T.tolist())
        U = arb_mat(u[:, -3:].tolist())
        D = arb_mat(np.diag(s[-3:]).tolist())
        I = arb_mat(np.eye(3).tolist())
        W = V.transpose() * V
        assert positive(W - I * A(".999999"))
        Y = T * V
        assert positive(W * A(".07") ** 2 - Y.transpose() * Y)
        H0 = arb_mat((vt[:-3].T / s[:-3]).tolist())
        Z = T * H0
        assert positive(H0.transpose() * H0)
        assert positive(Z.transpose() * Z - H0.transpose() * H0 * A(".55") ** 2)
        assert A(".07") < A(n) ** (-A(1) / 3) < A(".55") and max(s[-3:]) < 0.07

        def norm(M):
            return sum(abs(x).upper() ** 2 for x in M.entries()).sqrt()

        angle = A("1.000001") * (norm(T * V - U * D) + norm(T.transpose() * U - V * D)) / A(".48")
        v = aj([x + y for x, y in zip(gamma[:n], (a, b)[i], strict=True)], 0)
        r = arb_mat([[x - y + A(0, "1e-14")] for x, y in zip(v, bulk[i][:n], strict=True)])
        z = V.transpose() * r
        proj = (z.transpose() * W.inv() * z)[0, 0].sqrt()
        val = (proj + A(0, angle * norm(r))) ** 2 / n
        print("tail extension", t, i, "angle", float(angle), "E9", val)
        ret.append(val)
    return ret


def observations(p, c, x, y, h, sup):
    old = [moments(p, c, sup) + poisson(p, c)] + companion(p, x, y)
    reject_seven(old[0])
    weights = [10, 2, 2]
    goals = []
    for i, obs in enumerate(old):
        error = A("1.224") * weights[i] / N
        ext = [a + A(0, error) for a in h[i]]
        print("new totals", i, ext, "differences", [v - u for u, v in zip(ext, ext[1:])])
        if i == 0:
            assert A("33.9419125") < ext[2] < A("33.9419129")
        goals.append(obs + ext)
    return goals


def spectra(goals):
    kat = [karc(n, parameters(i)) for i, n in enumerate((39, 25))]
    obs = [[a - b for a, b in zip(g, kat[int(i > 0)], strict=True)] for i, g in enumerate(goals)]
    for l, (i, cen) in enumerate([(0, 1), (0, 3), (0, 5), (1, 1), (2, 1)]):
        boxes, charges = atom_tests(obs[i], l, cen, 4 if l == 0 else 0, SEEDS[l])
        all_windows(int(i > 0), boxes, charges)
        if i > 0:
            # The signed -1 and the tiny positive pair have net central weight 1
            # in every unit window reaching the center, up to an endpoint loss.
            tiny = C(0, A("1e-16"))
            g = [
                a + 2 * (x.real - y.real)
                for a, x, y in zip(obs[i], col(C(0), 25, 0), col(tiny, 25, 0), strict=True)
            ]
            boxes, _ = atom_tests(g, "recenter " + str(i), 1, 0, SEEDS[l])
            all_windows(1, boxes, [(C(0), 2)])
    return obs


def bands(ls, gamma, bulk, pj, pw):
    bands = {
        0: [(".0007", ".0009"), (".068", ".070")],
        -1: [(".0166", ".0170"), (".0092", ".0095")],
        3: [(".0323", ".0328"), (".0123", ".0128")],
    }
    for t, bounds in bands.items():
        v = score9(ls, gamma, bulk, pj, pw, t)
        assert all(A(lo) < x < A(hi) for (lo, hi), x in zip(bounds, v, strict=True))
    return bands


def mutations(raw, obs, ls, gamma, bulk, pj, pw, base, sup, cost):
    names = []

    def reject(name, accepted):
        assert name not in names and not accepted, name
        names.append(name)

    def fail(name, fn):
        try:
            fn()
        except (AssertionError, ValueError, ZeroDivisionError):
            reject(name, False)
        else:
            raise AssertionError(name + " survived")

    a = F(".6792188")
    eps = F(1, 10**8)
    d = (1 + a) / 10 - eps
    x = 1 - eps
    theta = a - 2 * eps
    assert margins(a, d, x, theta)
    for tag, pars in [
        ("same scale", (a, d, 1, theta)),
        ("threshold equality", (a, (1 + a) / 10, x, theta)),
        ("short sampler", (a, d, F(".999"), theta)),
        ("cofactor boundary", (F(2, 3), F(".1"), x, F(".1"))),
        ("degree-ten exponent equality", (a, d, x, 10 * d - 1)),
        ("cap equals projection", (a, d, x, a)),
        ("claim .82", (a, F(".18"), x, theta)),
        ("endpoint at full budget", (1, F(".2"), x, F(".999"))),
    ]:
        reject(tag, margins(*pars))
    reject("round exponent outward", cost + 8 * (A("2.4") / A("2.3207811")).log() < A(".5"))
    reject("wrong little interval", cost < A(".23148"))
    reject("missing logarithm factor", cost + 8 * (A("2.4") / A("2.321")).log() < A(".49"))
    reject("prime minor for composite", rank([[1, 1], [1, pow(3, 6, 7)]], 7) == 2)
    reject("vanishing column ignored", rank([[1, 1], [1, -1]], 2) == 2)
    reject("forget denominator two exception", (-1) % 2 != 1)
    reject("cubic radical central", (-1) % 3 == 1)
    reject("false CRT unit mean", F(-1, 4) * F(-1, 2) == F(-1, 8))
    reject("omit determinant at trace zero", F(-1 - 5, 4) == F(-1, 4))
    fail("nonprimitive reduction", lambda: terminal(2, 4, 307))
    reject("second period missing conductor", terminal(8, 13, 307) == terminal(8, 21, 307))
    reject("mix terminal rows", terminal(8, 13, 307) == terminal(8, 15, 307))
    reject("forget first transvection", terminal(16, 13, 307) == (16, 13))
    reject("bad base bytes", sha256(base.read_bytes() + b" ").hexdigest() == BASE)
    reject("bad bin receipt", sha256(sup.read_bytes()[1:]).hexdigest() == SUPPLEMENT)
    fail("duplicate chart at small level", lambda: endpoint_model(2, 12))
    reject("ignore ramified ten", local(None, 1)[0] == 0)
    reject("use ramified six for ten", local(None, 1)[0] == local(None, 1)[1])
    reject("drop trace zero squares", power(0, 2) == 0)
    reject("constant order-ten lift", power(3, 5) == power(-3, 5))
    reject("drop tensor invariants", (4 + 1 + 1) // 3 == 0)
    for tag, v in [
        ("center even", (2, 1, 2, 2, 1, True)),
        ("no central six", (3, 0, 4, 4, 2, True)),
        ("odd twelve", (3, 1, 3, 3, 1, True)),
        ("unpaid quartet", (1, 0, 1, 0, 0, False)),
        ("two copies of Q", (1, 0, 1, 1, 1, False)),
        ("fractional pair", (0.5, 0, 0.5, 0.5, 0, False)),
        ("negative mass", (1, 0, -1, 3, 0, False)),
        ("excess center", (9, 1, 10, 10, 3, True)),
    ]:
        reject(tag, coupled(*v))
    fail("dual loses positive offset", lambda: reject_seven(raw[0], [DUALS[0][:-1] + [0]]))
    fail(
        "dual coefficient sign flipped",
        lambda: reject_seven(raw[0], [[-u for u in DUALS[0][:-1]] + [DUALS[0][-1]]]),
    )
    fail("bad spline observation", lambda: reject_seven([raw[0][0] + 1] + raw[0][1:]))
    fail("dual norm overflow", lambda: reject_seven(raw[0], [[10**15] + DUALS[0][1:]]))
    for tag, j, val in [
        ("strip edge", 0, ".5"),
        ("negative abscissa", 0, "-.12"),
        ("quartet collapsed", 0, "0"),
        ("wrong height sign", 1, "-.33"),
        ("extra real", 1, "0"),
        ("omit reflection", 2, "3"),
        ("negative mass in first orbit", 2, "-4"),
        ("fractional quartet", 2, "3.5"),
        ("missing quartet", 2, "0"),
        ("double escape", 2, "8"),
        ("forced .66", 4, ".66"),
        ("higher orbit moved", 13, "1.55"),
        ("late unpaid mass", -1, "4"),
        ("shift last ordinate", -2, "38.0"),
    ]:
        tokens = SEEDS[1].split()
        tokens[j] = val
        body = "\n".join(" ".join(tokens[k : k + 3]) for k in range(0, len(tokens), 3))
        fail(tag, lambda: atom_tests(obs[0], 1, 3, 0, body, False))
    fail("wrong center five", lambda: atom_tests(obs[0], 2, 3, 0, SEEDS[2], False))
    fail("swap signed companions", lambda: atom_tests(obs[1], 4, 1, 0, SEEDS[4], False))
    fail("erase real pair", lambda: atom_tests(obs[0], 0, 1, 0, SEEDS[0], False))
    fail(
        "flip last spline",
        lambda: atom_tests(obs[0][:38] + [-obs[0][38]] + obs[0][39:], 1, 3, 0, SEEDS[1], False),
    )
    fail(
        "shift 9 suppressed",
        lambda: atom_tests(obs[0][:-3] + [A(0)] + obs[0][-2:], 1, 3, 0, SEEDS[1], False),
    )
    fail(
        "reverse new Poisson sequence",
        lambda: atom_tests(obs[1][:-5] + obs[1][-5:][::-1], 3, 1, 0, SEEDS[3], False),
    )
    fail("unbounded window cluster", lambda: all_windows(1, [(C(0, 1), 2)], [(C(0), 120)]))
    fail("out of order ordinates", lambda: all_windows(1, [(C(0, 2), 2), (C(0, 1), 2)], [(C(0), 1)]))
    reject("omit inverse quantile scale", parameters(0)[0] == parameters(1)[0])
    reject("midpoint sign", (A(2) ** (-1) - 1) * A.bernoulli(2) / 2 > 0)
    reject("crossed sign in K", ksum([(C(0), 1)], C(1.5, 9)) < 0)
    reject("damping sign", aj([A(0), A(0)], 10)[1] == 10)
    reject("truncate exponential", aj([A(0), A(1), A(0), A(0)], 0)[3].contains(0))
    reject("transpose stack", tri([A(1), A(4)], 2)[0, 1] == 4)
    reject("indefinite Gram", positive(arb_mat([[1, 2], [2, 1]])))
    reject("drop upper log tail", tails()[-1] < 1)
    reject("neglect prime squares", abs(pw[2][-1]) < A("1e-6"))
    reject("zero first-prime tail", pj[-1].contains(0))
    reject("opposite gamma half", abs((gamma[0] + ls[2][0]).exp() - 2 * bulk[0][0]) < A("1e-4"))
    wrong = [r[:] for r in ls]
    wrong[0][2] += 8
    fail("corrupt shared G", lambda: certify(wrong, gamma, bulk))
    fail("swap bulk", lambda: certify(ls, gamma, bulk[::-1]))
    fail("wrong tail orientation", lambda: bands(ls, gamma, bulk, [-x for x in pj], pw))
    fail(
        "omit all prime powers and first primes",
        lambda: bands(ls, gamma, bulk, [A(0)] * 9, [[A(0)] * 9] * 4),
    )
    assert len(names) >= 50
    print("NEGATIVE CONTROLS", len(names), "rejected", names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("shards", type=Path)
    parser.add_argument("supplement", type=Path)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    cost = arithmetic()
    constants()
    tensor()
    p, _, c, x, y = ledger(args.base)
    primes, cls = extend(args.base, args.shards)
    logs = finite(primes, cls, 9)
    h = powrows(primes, cls)
    raw = observations(p, c, x, y, h, args.supplement)
    obs = spectra(raw)
    ctx.prec = 480
    gamma, bulk = bulk_seeds(primes, cls, 9)
    ctx.prec = 240
    certify(logs, gamma, bulk)
    pw = highpowers(primes, cls, 9)
    pj = primejet(primes, 9)
    print("class-independent first-prime jet", pj)
    bands(logs, gamma, bulk, pj, pw)
    if args.selftest:
        mutations(raw, obs, logs, gamma, bulk, pj, pw, args.base, args.supplement, cost)
    print("PASS")


if __name__ == "__main__":
    main()
