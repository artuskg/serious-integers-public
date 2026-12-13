#!/usr/bin/env python3
"""Wave 20. Exact small-level replay: uv run --offline --with sympy python3 -B FILE [--selftest]."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path

import sympy as s
from sympy import Matrix as Mat
from sympy import eye, zeros
from sympy.matrices.normalforms import hermite_normal_form as hnf

if not __debug__:
    raise RuntimeError("all assertions must be enabled")


def guard(n):
    if not isinstance(n, int) or not 1 <= n < 120 or not s.mobius(n):
        raise ValueError("outside the squarefree calibration domain")


@cache
def params(n):
    guard(n)
    ps = list(s.factorint(n))
    index = prod(p + 1 for p in ps)
    e2, e3 = (prod(1 + int(s.kronecker_symbol(a, p)) for p in ps) for a in (-4, -3))
    g12 = 12 + index - 3 * e2 - 4 * e3 - 6 * 2 ** len(ps)
    assert g12 >= 0 and g12 % 12 == 0
    d, b = g12 // 12, index // 6
    m = max(2 * b, 4 * d)
    k = (isqrt(max(0, m - 1)) + 2) // 2 if m else 0
    return ps, index, d, b, m, k, ((2 * n - 1).bit_length()) ** 2


LEVELS = [n for n in range(1, 120) if s.mobius(n) and params(n)[2]]


def ker(a):
    return Mat.hstack(*a.nullspace()) if a.rows else eye(a.cols)


def coords(v):
    # A left inverse of a full column rank matrix
    i = list(v.T.rref()[1])
    return v[i, :].inv() * eye(v.rows)[i, :]


def manin(n):
    ps, index, dim, *_ = params(n)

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
    a = s.MutableSparseMatrix(len(rel), index, {})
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
    cusps = s.divisors(n)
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
        img = project * s.SparseMatrix(index, len(free), counts) * cusp
        t = left * img
        assert cusp * t == img
        return t

    return tp


def primitive(n, length):
    ps, _index, dim, b, *_ = params(n)
    tp = manin(n)
    z = ker(Mat.vstack(*(tp(p) ** 2 - eye(dim) for p in ps)))
    if not z.cols:
        return []
    lz = coords(z)
    tt = {}
    for p in s.primerange(2, length + 1):
        image = tp(p) * z
        tt[p] = lz * image
        assert z * tt[p] == image
    # A separating, integral linear combination on the primitive space.
    for base in range(1, 128):
        sep = sum((base**i * t for i, (p, t) in enumerate(tt.items()) if p <= b), zeros(z.cols))
        cp = sep.charpoly().as_poly()
        if cp.is_sqf:
            break
    assert cp.is_sqf and all(sep * t == t * sep for t in tt.values())
    out = []
    for poly, ex in cp.factor_list()[1]:
        d = poly.degree()
        mat = zeros(z.cols)
        for v in poly.all_coeffs():
            mat = mat * sep + v * eye(z.cols)
        orb = ker(mat)
        assert ex == 1 and orb.cols == d
        co = coords(orb)
        ops = {1: eye(d)}
        for j in range(2, length + 1):
            p = int(next(iter(s.factorint(j))))
            r = j // p
            if r == 1:
                ops[p] = co * tt[p] * orb
                assert orb * ops[p] == tt[p] * orb
            else:
                ops[j] = ops[p] * ops[r]
                if n % p and not r % p:
                    ops[j] -= p * ops[r // p]
        for p in ps:
            assert p <= length
            assert ops[p] in (eye(d), -eye(d))
        # First vector of the simple module identifies its field with Q^d.
        c = Mat.hstack(*(t[:, 0] for t in ops.values()))
        assert c[:, :b].rank() == d
        out.append((c, ops))
    return sorted(out, key=lambda t: (t[0].rows, list(t[0][0, :])))


def sources(levels):
    lengths = {}
    for n in levels:
        m, _k, window = params(n)[4:]
        for a in LEVELS:
            if not n % a:
                lengths[a] = max(lengths.get(a, 0), m, window, max(params(a)[0]))
    return {a: primitive(a, r) for a, r in sorted(lengths.items())}


def packets(n, src):
    _ps, _index, dim, b, m, *_ = params(n)
    blocks = {}
    for a, orbs in src.items():
        if n % a:
            continue
        for j, (c, ops) in enumerate(orbs):
            rows = []
            for t in s.divisors(n // a):
                r = zeros(c.rows, m)
                for i in range(1, m // t + 1):
                    r[:, t * i - 1] = c[:, i - 1]
                rows.append(r)
            blocks[a, j] = Mat.vstack(*rows)
    full = Mat.vstack(*blocks.values())
    assert full.rows == full[:, :b].rank() == dim
    return blocks


# Lattices. All matrix columns are vectors, except the lists of rows used by LLL.
def clear(a):
    if not a.rows or not a.cols:
        return a, 1
    q = lcm(*(int(s.denom(x)) for x in a))
    return Mat((a * q).tolist()), q


def image(a):
    b, q = clear(a)
    return hnf(b[:, ::-1]) / q


def span(c):
    # R = C0^-1 C. Representatives of R Z^M / Z^D and a triangular kernel.
    d, m = c.shape
    r = c[:, :d].inv() * c
    a, den = clear(r)
    cols = [tuple(map(int, v)) for v in a.T.tolist()]
    reps = {(0,) * d: (0,) * m}
    basis = []
    for i in range(d, m):
        b = cols[i]
        k = 1
        while (res := tuple(k * x % den for x in b)) not in reps:
            k += 1
        u = [-x for x in reps[res]]
        u[i] = k
        for j in range(d):
            u[j] += (res[j] - k * b[j]) // den
        basis.append(u)
        if k > 1:
            old = list(reps.items())
            for h in range(1, k):
                for y, t in old:
                    z = [s0 + h * x for s0, x in zip(y, b)]
                    v = list(t)
                    v[i] = h
                    for j in range(d):
                        v[j] -= z[j] // den
                    reps[tuple(x % den for x in z)] = tuple(v)
    assert c * Mat(basis).T == zeros(d, m - d)
    return Mat(basis), reps, den


def fit(v, base, depth=12):
    # A bounded search heuristic ONLY; failure raises, never implies a lower bound.
    if max(map(abs, v)) <= 1:
        return v
    cur = [tuple(v)]
    seen = set(cur)
    for _ in range(depth):
        new = set()
        for w in cur:
            i = max(range(len(w)), key=lambda i: abs(w[i]))
            for b in base:
                if not b[i]:
                    continue
                sign = 1 if b[i] * w[i] < 0 else -1
                a = tuple(x + sign * y for x, y in zip(w, b))
                if a not in seen:
                    if max(map(abs, a)) <= 1:
                        return list(a)
                    new.add(a)
        if not new:
            break
        seen.update(new)
        cur = sorted(
            new, key=lambda a: (sum((abs(x) - 1) ** 2 for x in a if abs(x) > 1), sum(x * x for x in a), a)
        )[:20]
    raise ArithmeticError("unresolved, not an obstruction")


def descend(v, base):
    lens = [sum(y * y for y in b) for b in base]
    while max(map(abs, v)) > 1:
        moves = []
        for b, norm in zip(base, lens):
            dot = sum(x * y for x, y in zip(v, b))
            if 2 * abs(dot) > norm:
                moves.append(
                    ((abs(dot) + norm // 2) // norm * (1 if dot > 0 else -1), b, abs(dot) * 2 - norm)
                )
        if not moves:
            break
        a, b, _ = max(moves, key=lambda t: t[-1])
        v = [x - a * y for x, y in zip(v, b)]
    return fit(v, base)


def bounded(u, k):
    assert all(x.is_Integer and abs(x) <= k for x in u)


def verify_frame(c, u, k):
    d, m = c.shape
    assert u.shape == (m, m - d)
    bounded(u, k)
    assert c * u == zeros(d, m - d)
    j = c.rref()[1]
    assert len(j) == d
    minor = u[[i for i in range(m) if i not in j], :].det(method="domain-ge")
    assert minor
    return abs(int(minor))


def stacked(blocks, keys, m):
    return Mat.vstack(*(blocks[i] for i in keys)) if keys else zeros(0, m)


def frames(n, blocks, emit=None):
    # Work in the full kernel first, then lift saturated sublattices of the image.
    _ps, _index, d, b, m, _k, _window = params(n)
    c = Mat.vstack(*blocks.values())
    h = image(c[:, :b])
    assert h == image(c)
    base = c[:, :d].inv()
    start, reps, den = span(c)
    rows = [list(map(int, v)) for v in start.lll(delta=s.Rational(9, 10)).tolist()]
    for i, r in enumerate(rows):
        rows[i] = fit(r, rows[:i] + rows[i + 1 :])
    u0 = Mat(rows).T
    idx = verify_frame(c, u0, 1)
    assert idx == len(reps) and abs((base * h).det()) * idx == 1
    proj = c.T * (c * c.T).inv()
    tail = u0[d:, :].inv()
    hinv = h.inv()

    def lift(y):
        # Target has coordinates y in h. Find an integral representative,
        # reduce around the orthogonal projection, then fit in the unit box.
        q = h * y
        v = base * q
        key = tuple(int(x * den) % den for x in v)
        w = list(reps[key])
        for i, x in enumerate(v):
            w[i] += int(s.floor(x))
        z = tail * (Mat(w[d:]) - (proj * q)[d:, :])
        w = Mat(w) - u0 * z.applyfunc(lambda x: s.floor(x + s.S.Half))
        return Mat(descend(list(map(int, w)), rows))

    # For each omitted block first take a basis of its saturated image subspace.
    # Use LLL only to propose small representatives; all certificates checked below.
    col = 0
    iso = {}
    for key, g in blocks.items():
        a, _ = clear(hinv[:, col : col + g.rows])
        col += g.rows
        x = a * hnf(a.T).T.inv()
        _, t = clear((proj * h * x).T)[0].lll_transform()
        iso[key] = x * t.T
    lifts = {}

    def one(y):
        key = tuple(y)
        if key not in lifts:
            lifts[key] = lift(y)
        return lifts[key]

    minors = []
    outputs = {}
    for r in range(len(blocks) + 1):
        for omit in combinations(blocks, r):
            keep = [i for i in blocks if i not in omit]
            w = stacked(blocks, keep, m)
            if omit:
                a = Mat.hstack(*(iso[i] for i in omit))
                t = hnf(Mat(a.T.tolist())).T.inv()
                if t != eye(t.rows):
                    _, change = clear(t.T)[0].lll_transform()
                    t = t * change.T
                x = a * t
                # X integral and primitive; U0 plus these lifts is a Z-basis.
                assert all(s.denom(v) == 1 for v in x)
                assert hnf(Mat(x.T.tolist())) == eye(x.cols)
                u1 = Mat.hstack(*(one(x[:, i]) for i in range(x.cols)))
                assert c * u1 == h * x
                if r == 1:
                    outputs[omit[0]] = blocks[omit[0]] * u1
            else:
                u1 = zeros(m, 0)
            u = u0.row_join(u1)
            assert u.shape == (m, m - w.rows)
            bounded(u, 1)
            assert clear(w)[0] * u == zeros(w.rows, u.cols)
            # Exact complementary minor via a Schur complement on the common tail.
            j = w[:, :d].rref()[1]
            assert len(j) == w.rows
            z = [i for i in range(d) if i not in j]
            minor = idx * abs((base * (c * u1))[z, :].det(method="domain-ge"))
            assert minor.is_Integer and minor > 0
            minors.append(int(minor))
            if emit:
                emit(omit, u, j, int(minor))
    return outputs, minors


# Congruences. Use Z-span of Fourier operators, not the normalization.
def order_at_f(c):
    # additive order of first coordinate axis modulo the column lattice
    return clear(image(c).inv()[:, 0])[1]


def content(ops):
    # Determinant of sum X_j * ops[j], by exterior powers. Monomials encoded
    # in base d+1; every exponent is <= d, so no collisions or carries.
    if not ops:
        return 0
    d = ops[0].rows
    assert all(t.shape == (d, d) and all(x.is_Integer for x in t) for t in ops)
    state = {0: {0: 1}}
    for i in range(d):
        nxt = defaultdict(lambda: defaultdict(int))
        for j in range(d):
            terms = [((d + 1) ** k, int(t[i, j])) for k, t in enumerate(ops) if t[i, j]]
            if not terms:
                continue
            for mask, pol in state.items():
                if mask >> j & 1:
                    continue
                sign = (-1) ** ((mask >> (j + 1)).bit_count())
                res = nxt[mask | (1 << j)]
                for e, x in terms:
                    for h, y in pol.items():
                        res[h + e] += sign * x * y
        state = nxt
    return gcd(*state[(1 << d) - 1].values())


def trace_norm(f, g, primes):
    # Shrink the list of differences to a Z-basis. Reconstruct multiplication
    # from evaluation on the cyclic vector. The determinant content, not an
    # order index or a gcd of point evaluations, gives the maximal-order norm.
    c, ops = g
    d = c.rows
    diff = Mat.hstack(*(f[0, p - 1] * eye(d)[:, 0] - c[:, p - 1] for p in primes))
    if not diff.todok():
        return 0
    generators = image(diff)
    ids = c.rref()[1]
    basis = c[:, list(ids)].inv() * generators
    matrices = [
        sum((basis[i, j] * ops[k + 1] for i, k in enumerate(ids)), zeros(d)) for j in range(basis.cols)
    ]
    assert all(x[:, 0] == generators[:, j] for j, x in enumerate(matrices))
    scale = lcm(*(int(s.denom(x)) for t in matrices for x in t))
    val = content([Mat((t * scale).tolist()) for t in matrices])
    assert val > 0 and val % scale**d == 0
    return val // scale**d


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def sign_cost(points):
    # Minimal positive integral multilinear value at all-plus subject to zero
    # on the forbidden sign vertices (Walsh evaluation, not normalization).
    if not points:
        return 1
    d = len(next(iter(points)))
    assert (1,) * d not in points
    pts = [(1,) * d] + sorted(points)
    walsh = Mat([[prod(x[i] for i in range(d) if mask >> i & 1) for mask in range(1 << d)] for x in pts])
    val = order_at_f(walsh)
    assert 2**d % val == 0
    return val


def hybrid(ps, f, src, costs):
    """Pair costs and partial signs only: no collective denominator or degree."""
    residual = 1
    points = set()
    for (a, j), c in costs.items():
        ops = src[a][j][1]
        signs = tuple(0 if a % p else int(f[0, p - 1] * ops[p][0, 0]) for p in ps)
        if -1 not in signs:
            residual *= c
        else:
            assert 2 % c == 0
            if c != 1:
                points.update(product(*[(-1, 1) if not x else (x,) for x in signs]))
    return sign_cost(points), residual


def comparisons(n, src, blocks, outputs):
    ps, _index, _d, b, m, k, window = params(n)
    primes = [p for p in s.primerange(2, window + 1) if n % p]
    new = [i for i in blocks if i[0] == n]
    results = []
    for i in new:
        if blocks[i].rows != 1:
            continue
        f = src[n][i[1]][0]
        assert all(x.is_Integer for x in f) and f[0, 0] == 1

        def order(others, i=i):
            c = stacked(blocks, [i] + others, m)
            val = order_at_f(c[:, :b])
            assert val == order_at_f(c)
            return val

        degree = order([j for j in blocks if i != j])
        q = abs(int(outputs[i][0, 0]))
        assert q == degree
        rn = order([j for j in new if i != j])
        pairs = {j: order([j]) for j in new if i != j}
        same = [
            j for j in pairs if all(src[n][j[1]][1][p] == f[0, p - 1] * eye(blocks[j].rows) for p in ps)
        ]
        # When N itself is prime and the Fourier window misses N, calculate
        # the sign using U_N as well (included in the primitive reconstruction).
        assert not pairs or max(ps) <= f.cols
        L, P = lcm(*pairs.values()), prod(pairs.values())
        A = len(ps) + sum(v2(pairs[j]) for j in same)
        assert rn % L == P % rn == degree % rn == 0 and v2(rn) <= A
        norms = {j: trace_norm(f, src[j[0]][j[1]], primes) for j in blocks if i != j}
        cb = prod(norms.values())
        assert cb > 0 and cb % degree == 0 and all(norms[j] % pairs[j] == 0 for j in pairs)
        old = [j for j in blocks if j[0] != n]
        opairs = {j: order([j]) for j in old}
        O, Po = order(old), prod(opairs.values())
        assert all(norms[j] % opairs[j] == 0 for j in old)
        assert degree % lcm(rn, O) == 0 and (rn * O) % degree == 0 and Po % O == 0
        assert all(2 % pairs[j] == 0 for j in pairs if j not in same)
        # Smallest bad-prime hitting set for different new sign vectors.
        mismatch = [
            {p for p in ps if src[n][j[1]][1][p] != f[0, p - 1] * eye(blocks[j].rows)}
            for j in pairs
            if j not in same
        ]
        tau = next(
            r
            for r in range(len(ps) + 1)
            if any(all(S.intersection(T) for S in mismatch) for T in combinations(ps, r))
        )
        sign_bound = 2**tau * prod(pairs[j] for j in same)
        assert sign_bound % rn == 0
        bn = hybrid(ps, f, src, pairs)
        bf = hybrid(ps, f, src, pairs | opairs)
        assert prod(bn) % rn == 0 and prod(bf) % degree == 0
        assert P % prod(bn) == 0 and (P * Po) % prod(bf) == 0
        w = stacked(blocks, [j for j in blocks if j != i], m)
        D, x, v, z = target(blocks[i], w, degree)
        assert degree <= D and degree <= k * D
        fingerprint = tuple(map(int, f[0, 1:5]))
        results.append(
            (
                n,
                i[1] + 1,
                fingerprint,
                degree,
                q,
                cb,
                L,
                rn,
                P,
                v2(rn),
                A,
                pairs,
                same,
                norms,
                O,
                Po,
                opairs,
                D,
                x,
                v,
                z,
                bn,
                bf,
                sign_bound,
            )
        )
    return results


# Haar and central signed Hessians. Store symmetric matrices by lower triangles.
HLEVELS = (11, 14, 15, 17, 19, 21, 23, 29, 31, 35, 37, 43)
SCALE = 10**22
GRID = 10**13


def moments(c, k):
    d, _m = c.shape
    state = {(0,) * d: (1, [], [])}
    for i, col in enumerate(c.T.tolist()):
        v = list(map(int, col))
        size = i * (i + 1) // 2
        out = defaultdict(lambda i=i, size=size: [0, [0] * (i + 1), [0] * (size + i + 1)])
        for z, (w, a, b) in state.items():
            for r in range(-k, k + 1):
                mult = k + 1 - abs(r)
                t = out[tuple(x + r * y for x, y in zip(z, v))]
                t[0] += mult * w
                x, y = t[1], t[2]
                for j, h in enumerate(a):
                    x[j] += mult * h
                    y[size + j] += mult * r * h
                x[i] += mult * r * w
                y[-1] += mult * r * r * w
                for j, h in enumerate(b):
                    y[j] += mult * h
        state = out
    return state


def sym(v, m):
    return Mat(m, m, lambda i, j: v[max(i, j) * (max(i, j) + 1) // 2 + min(i, j)])


def cell(c):
    # In coordinates t=(8KM)*x_pivot, clip the unit box by |C^T t|<=1.
    d, _m = c.shape
    if d == 1:
        return [(Q(1, max(abs(int(x)) for x in c)),)]
    assert d == 2
    poly = [(Q(i), Q(j)) for i, j in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
    for v in c.T.tolist():
        for sign in (1, -1):
            a, b = [sign * int(x) for x in v]
            res = []
            for p, q in zip(poly, poly[1:] + poly[:1]):
                s0 = 1 - a * p[0] - b * p[1]
                s1 = 1 - a * q[0] - b * q[1]
                if s0 >= 0:
                    res.append(p)
                if s0 * s1 < 0:
                    res.append(tuple(x + (y - x) * s0 / (s0 - s1) for x, y in zip(p, q)))
            poly = res
    return poly


@cache
def pi_bounds():
    # Machin, alternating series. Each rational endpoint is checked.
    def atan(q, n):
        return sum(Q((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(n))

    lo = Q(3141592653589793238462643, 10**24)
    hi = lo + Q(1, 10**24)
    assert lo < 16 * atan(5, 20) - 4 * atan(239, 21) < 16 * atan(5, 21) - 4 * atan(239, 20) < hi
    return lo, hi


def integrator(c, k):
    d, m = c.shape
    assert d in (1, 2) and all(v.is_Integer for v in c)
    assert len(c.rref()[1]) == d and c.rref()[0] == c
    size = 8 * k * m
    assert max(sum(abs(int(x)) for x in v) for v in c.T.tolist()) * 2 < size
    poly = cell(c)
    # Use integer vertices divided by L in the actual period coordinates.
    q = lcm(*(x.denominator for v in poly for x in v))
    L = size * q
    vs = [tuple(int(q * x) for x in v) for v in poly]
    if d == 2:
        det = [a * f - b * e for (a, b), (e, f) in zip(vs, vs[1:] + vs[:1])]
        assert min(det) > 0
    lo, hi = pi_bounds()

    # Lower uses cos at larger absolute argument, through term 14;
    # upper at smaller argument, through term 12. Round only outwards.
    def coefs(pi, r):
        return [
            (-1) ** (i // 2) * (2 * pi / L) ** i * Q(SCALE, L**d * factorial(i + d))
            for i in range(0, r + 1, 2)
        ]

    lower, upper = coefs(hi, 14), coefs(lo, 12)

    def integral(z):
        a = [sum(x * y for x, y in zip(v, z)) for v in vs]
        # |2*pi*z.v/L| <= pi/4 for exact pi; hi/4<1.
        assert max(map(abs, a)) * 8 <= L
        if d == 1:
            h = [2 * vs[0][0] * a[0] ** i for i in range(0, 15, 2)]
        else:
            h = [0] * 8
            for j, (x, y) in enumerate(zip(a, a[1:] + a[:1])):
                term = power = 1
                h[0] += det[j]
                for i in range(1, 15):
                    power *= x
                    term = term * y + power
                    if i % 2 == 0:
                        h[i // 2] += det[j] * term
        l = sum(x * y for x, y in zip(h, lower))
        u = sum(x * y for x, y in zip(h, upper))
        assert 0 < l <= u <= SCALE
        return l.__floor__(), u.__ceil__()

    return integral


def positive(a):
    # Strict Sylvester test on an integer matrix by fraction-free elimination.
    n = len(a)
    prev = 1
    for i in range(n):
        pivot = a[i][i]
        if pivot <= 0:
            return False
        for j in range(i + 1, n):
            for h in range(j, n):
                u = pivot * a[j][h] - a[i][j] * a[i][h]
                a[j][h], rem = divmod(u, prev)
                assert rem == 0
        prev = pivot
    return True


def least(a, gram, scale):
    # floor(GRID * generalized minimum), with an open left endpoint
    A, B = [
        [[int(x) * factor for x in row] for row in mat.tolist()]
        for mat, factor in ((a, GRID), (gram, scale))
    ]

    def above(k):
        return positive([[x - k * y for x, y in zip(r, t)] for r, t in zip(A, B)])

    l, u = -4 * GRID, 4 * GRID
    assert above(l) and not above(u)
    while l + 1 < u:
        k = (l + u) // 2
        if above(k):
            l = k
        else:
            u = k
    return l, u


def hessian(c, k):
    c = c.rref()[0]
    d, m = c.shape
    F = (k + 1) ** (2 * m)
    state = moments(c, k)
    intg = integrator(c, k)
    zero = (0,) * d
    H = sym(state[zero][2], m)
    assert not (c * H).todok() and H.rank() == m - d
    tot = [0] * (m * (m + 1) // 2)
    low, high = tot.copy(), tot.copy()
    assert sum(t[0] for t in state.values()) == F
    for z, (w, a, b) in state.items():
        if z < zero:
            continue
        lo, hi = intg(z)
        multi = 1 if z == zero else 2
        if multi == 2:
            assert state[tuple(-x for x in z)][2] == b
        for j, x in enumerate(b):
            tot[j] += multi * x
            low[j] += multi * x * lo
            high[j] += multi * x * hi
    assert 6 * sym(tot, m) == F * k * (k + 2) * eye(m)
    Ul, Uh = sym(low, m), sym(high, m)
    basis = ker(c)
    gram = basis.T * basis
    assert positive([[int(x) for x in row] for row in (basis.T * Ul * basis).tolist()])

    def compare(U):
        return least(basis.T * (2 * SCALE * H - U) * basis, gram, 2 * SCALE * F)

    l, u = compare(Uh)[0], compare(Ul)[1]
    assert 0 < l < u and u - l <= 3
    return l, u, H, Ul, Uh


# Targeted SF: exact primal-dual distance and an integral dual class.
def distance(a, w):
    """Bounded-variable simplex for max a*x, w*x=0, |x|<=1.

    Write x=p-m with each part in [0,1]. Maintain B^-1 [W,-W] and
    reduced costs with common denominator |det B|. Check both certificates
    outside the search, independently of pivot behavior.
    """
    m = a.cols
    n = 2 * m
    d = w.rows
    if not d:
        return Mat([int(s.sign(v)) for v in a]), zeros(1, m)
    W, _ = clear(w)
    basis = list(W.rref()[1])
    B = W[:, basis]
    scale = int(abs(B.det(method="domain-ge")))
    t = scale * B.inv() * W.row_join(-W)
    red = scale * a.row_join(-a) - a[:, basis] * t
    tab = [list(map(int, row)) for row in t.col_join(red).tolist()]
    x = [0] * n
    seen = set()
    bland = False
    while True:
        mark = tuple(basis), tuple(x)
        if mark in seen:
            assert not bland
            bland = True
            seen.clear()
        seen.add(mark)
        # Upper-bound entry is a slack (index n+j) in Bland's rule.
        moves = [
            (j + (n if x[j] else 0) if bland else -abs(r), j)
            for j, r in enumerate(tab[-1])
            if (x[j] == 0 and r > 0) or (x[j] == scale and r < 0)
        ]
        if not moves:
            break
        _, j = min(moves)
        sign = 1 if x[j] == 0 else -1
        options = [(Q(1), j + (n if sign > 0 else 0), None)]
        for i, var in enumerate(basis):
            q = sign * tab[i][j]
            if q > 0:
                options.append((Q(x[var], q), var, i))
            elif q < 0:
                options.append((Q(x[var] - scale, q), n + var, i))
        step, _, r = min(options)
        assert 0 <= step <= 1
        if r is None:
            x[j] += sign * scale
            for i, var in enumerate(basis):
                x[var] -= sign * tab[i][j]
        else:
            pivot = tab[r]
            new = abs(pivot[j])
            assert new % step.denominator == 0
            inc = sign * step.numerator * (new // step.denominator)
            delta = dict(zip(basis, (row[j] * inc for row in tab)))
            x = [(new * z - delta.get(i, 0)) // scale for i, z in enumerate(x)]
            x[j] += inc
            row = pivot if pivot[j] > 0 else [-y for y in pivot]
            for i, u in enumerate(tab):
                t0 = u[j]
                tab[i] = row if i == r else [(new * z - t0 * y) // scale for z, y in zip(u, row)]
            basis[r] = j
            scale = new
    return (Mat(x[:m]) - Mat(x[m:])) / scale, a - Mat([tab[-1][:m]]) / scale


def target(a, w, r):
    c = a.col_join(w)
    h = image(c)
    inv = h.inv()
    assert clear(inv[:, 0])[1] == r
    # Primitive image vector r h^{-1} e_1. Extended gcd gives its dual.
    y = r * inv[:, 0]
    assert all(x.is_Integer for x in y)
    coeff = []
    g = 0
    for x in y:
        b, t, g = s.gcdex(g, x)
        coeff = [b * v for v in coeff] + [t]
    assert g == 1
    z = Mat([coeff]) * inv * c
    assert all(x.is_Integer for x in z)
    proj = ker(w)
    assert (r * z - a) * proj == zeros(1, proj.cols)
    x, v = distance(a, w)
    assert max(map(abs, x)) == 1 and w * x == zeros(w.rows, 1)
    assert v * proj == zeros(1, proj.cols)
    D = sum(map(abs, a - v))
    assert D > 0 and (a * x)[0] == D and (z * x)[0] == D / r
    assert sum(map(abs, z - ((r * z - a) + v) / r)) == D / r
    return D, x, v, z


# Decoys (coefficient lengths only, no modular level parameter).
def obstruction(c, z, w, k):
    d, m = c.shape
    assert z.shape == w.shape == (1, m) and all(x.is_Integer for x in z)
    assert c.rank() == d and c.col_join(z).rank() == d + 1 and c.col_join(w).rank() == d
    assert k * sum(map(abs, z - w)) < 1


def chain(d, m):
    c = zeros(d, m)
    c[:, 0] = s.ones(d, 1)
    for i in range(d):
        c[i, i + 1] = -1
        if i:
            c[i, i] = 2
    return c


def formal(traces, m):
    # Formal unramified weight-two Euler recurrence on a finite window.
    a = [0, 1]
    for j in range(2, m + 1):
        p = int(next(iter(s.factorint(j))))
        r = j // p
        a.append(traces.get(p, 0) * a[r] - (p * a[r // p] if not r % p else 0))
        assert a[j] ** 2 <= j * s.divisor_count(j) ** 2
    for i in range(1, m + 1):
        for j in range(1, m // i + 1):
            assert a[i] * a[j] == sum(h * a[i * j // h**2] for h in s.divisors(gcd(i, j)))
    return Mat([a[1:]])


def decoys():
    for d in (4, 7, 12, 20):
        m = 4 * d
        k = (isqrt(m - 1) + 2) // 2
        c = chain(d, m)
        z = eye(m)[0, :]
        w = z - eye(m)[d, :] / (2**d - 1)
        obstruction(c, z, w, k)
        failed(obstruction, c, z, z, k)
        failed(obstruction, c, z, w, 2**d - 1)
        # All free columns plus a proposed missing direction: either not a
        # relation, or (after replacing that direction) outside the cap.
        fake = z.T.row_join(eye(m)[:, d + 1 :])
        failed(verify_frame, c, fake, k)
        fake[:, 0] = Mat([1] + [2**i - 1 for i in range(1, d + 1)] + [0] * (m - d - 1))
        failed(verify_frame, c, fake, k)
        assert verify_frame(c, fake, 2**d - 1) == 2**d - 1
    m = 116
    k = (isqrt(m - 1) + 2) // 2
    primes = list(s.primerange(m // 4 + 1, m // 2 + 1))
    assert len(primes) == 6 and k == 6
    base = formal({}, m)
    E = eye(m)[[p - 1 for p in primes], :]
    for mode in ("chain", "disjoint"):
        A = (
            chain(5, 6)
            if mode == "chain"
            else (k + 1) * eye(3).row_join(zeros(3)) - zeros(3).row_join(eye(3))
        )
        c = base
        for row in A.tolist():
            g = formal(dict(zip(primes, row)), m)
            assert g - base == Mat([row]) * E
            c = c.col_join(g)
        assert c[:, : m // 2].rank() == c.rows
        if mode == "chain":
            z = E[0, :]
            obstruction(c, z, z - E[-1, :] / 31, k)
            f = formal({primes[0]: 1}, m)
            assert f - base == z and order_at_f(f.col_join(c)[:, : m // 2]) == 1
            v = Mat([1, 1, 3, 7, 15, 31]).T * E
            assert not (c * v.T).todok() and (f * v.T)[0] == 1
        else:
            for i in range(3):
                obstruction(c, E[i, :], E[i, :] - E[i + 3, :] / (k + 1), k)
            assert c.col_join(E[:3, :]).rank() == c.rows + 3


def failed(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise AssertionError("negative control accepted")


def selftest():
    decoys()
    for bad in (0, 4, 120, 800):
        try:
            guard(bad)
        except ValueError:
            continue
        raise AssertionError("domain guard failed")
    c = packets(11, sources([11]))[11, 0]
    assert c == Mat([[1, -2, -1, 2]])
    u = Mat([[1, 0, 1], [0, 1, 1], [1, 0, -1], [0, 1, 0]])
    assert verify_frame(c, u, 1) == 1
    for change in ("kernel", "cap", "rank", "fraction"):
        v = u.copy()
        if change == "kernel":
            v[0, 0] = 0
        elif change == "cap":
            v[:, 0] *= 2
        elif change == "rank":
            v[:, 0] = u[:, 1]
        else:
            v[:, 0] /= 2
        failed(verify_frame, c, v, 1)
    # Tiny independent Haar enumeration, including every sign and multiplicity.
    h = zeros(4)
    for x in product(range(-1, 2), repeat=4):
        a = Mat(x)
        if (c * a)[0] == 0:
            h += prod(2 - abs(t) for t in x) * a * a.T
    assert h == hessian(c, 1)[2]
    assert content([s.diag(1, 0, 1), s.diag(0, 1, 1)]) == 1  # XY(X+Y): even values, primitive content
    # Multilinear costs versus a larger toy integral ring with the same signs.
    assert sign_cost({(1, -1), (-1, 1)}) == 2
    assert sign_cost({(1, -1), (-1, 1), (-1, -1)}) == 4
    assert order_at_f(s.ones(4, 1).row_join(2 * eye(4))) == 2
    g = primitive(11, 11)[0]
    assert trace_norm(g[0], g, [2, 3, 5, 7]) == 0
    assert target(Mat([[1, 0, 0]]), Mat([[7, -1, 0]]), 1)[0] == s.Rational(1, 7)
    failed(target, Mat([[1, 0, 0]]), Mat([[7, -1, 0]]), 2)
    print(
        "PASS: domain, frame mutations, strict dual threshold, chain and formal Hecke decoys, Haar, content, LP"
    )


def row(*items):
    return " | ".join(map(str, items))


def show(label, *items):
    print(label, *(x.tolist() if isinstance(x, s.MatrixBase) else x for x in items), flush=True)


def replay(levels, witnesses):
    src = sources(levels)
    level_rows, arith, lp, cells, allstats = [], [], [], [], []
    total = 0
    for n in levels:
        _, _, d, b, m, k, _ = params(n)
        blocks = packets(n, src)
        if witnesses:
            for key, g in blocks.items():
                show("BLOCK", n, key, g)

        def emit(omit, u, j, minor, n=n):
            show("FRAME", n, omit, "excluded rows", j, "abs minor", minor, "columns", u)

        outputs, minors = frames(n, blocks, emit if witnesses else None)
        assert len(minors) == 2 ** len(blocks) and min(minors) > 0
        total += len(minors)
        group = comparisons(n, src, blocks, outputs)
        allstats.extend(group)
        dims = "+".join(str(c.rows) for c, _ in src[n]) or "-"
        level_rows.append(row(n, d, b, m, k, dims, len(blocks), len(minors), len(group), 1, max(minors)))
        for (
            level,
            j,
            fp,
            degree,
            q,
            cb,
            L,
            rn,
            P,
            v,
            A,
            pairs,
            same,
            norms,
            O,
            Po,
            opairs,
            D,
            x,
            y,
            z,
            bn,
            bf,
            S,
        ) in group:
            ref = f"{level}.{j}"
            arith.append(
                row(
                    ref,
                    ",".join(map(str, fp)),
                    degree,
                    q,
                    cb,
                    cb // degree,
                    f"{L}/{rn}/{P}",
                    rn // L,
                    P // rn,
                    f"{v}<={A}",
                    O,
                    Po,
                    f"{bn[0]}*{bn[1]}",
                    f"{bf[0]}*{bf[1]}",
                )
            )
            lp.append(row(ref, degree, degree, D, degree / D, 1, D / degree, 1))
            if witnesses:
                show("CONGRUENCES", ref, pairs, same, norms, opairs, "sign bound", S)
                show("LP", ref, "x", x, "v", y, "z", z)
        if n in HLEVELS:
            for (a, j), g in blocks.items():
                if a != n:
                    continue
                l, u, H, Ul, Uh = hessian(g, k)
                cells.append(row(f"{n}.{j + 1}", g.rows, m, k, l, u))
                if witnesses:
                    show("HESSIAN", n, j, "H", H, "Ulo", Ul, "Uhi", Uh)
    if levels == LEVELS:
        assert sum(prod(t[-3]) == t[7] for t in allstats) == 73
        assert sum(prod(t[-2]) == t[3] for t in allstats) == 73
        assert (len(levels), max(levels), total, len(allstats), len(cells)) == (67, 119, 1410, 73, 15)
    print(
        "PASS: max N",
        max(levels),
        "levels",
        len(levels),
        "packets",
        total,
        "deleted",
        len(allstats),
        "targeted",
        len(lp),
        "signed cells",
        len(cells),
    )
    for name, fn in [
        ("C/m", lambda t: t[5] // t[3]),
        ("r/L", lambda t: t[7] // t[6]),
        ("P/r", lambda t: t[8] // t[7]),
        ("m/r", lambda t: t[3] // t[7]),
        ("P*Po/m", lambda t: t[8] * t[15] // t[3]),
        ("r*Po/m", lambda t: t[7] * t[15] // t[3]),
        ("r*O/m", lambda t: t[7] * t[14] // t[3]),
        ("S/r", lambda t: t[-1] // t[7]),
        ("gcd(P,S)/r", lambda t: gcd(t[8], t[-1]) // t[7]),
    ]:
        print(name, sorted(Counter(map(fn, allstats)).items()))
    for title, rows in [
        ("N | D | B | M | K | new degrees | blocks | packets | rational | Kmin | max minor", level_rows),
        ("f | a2,a3,a4,a5 | m | q | C | C/m | L/r/P | r/L | P/r | v2<=A | O | Po | Hnew | Hfull", arith),
        ("f | m | rM | Df | rM/Df | t | overhead | Kmin(del)", lp),
        ("orbit | d | M | K | lower | upper", cells),
    ]:
        yield "\n".join([title] + rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--selftest", action="store_true", help="quick positive and mutation controls only")
    ap.add_argument("--level", type=int, choices=LEVELS, help="restrict to one admissible level")
    ap.add_argument(
        "--witnesses", action="store_true", help="also print exact matrices and LP certificates"
    )
    ap.add_argument(
        "--check-report", action="store_true", help="compare every displayed data row with the report"
    )
    args = ap.parse_args()
    if args.check_report and (args.level or args.selftest):
        ap.error("report comparison requires a full run")
    selftest()
    if not args.selftest:
        tables = list(replay([args.level] if args.level else LEVELS, args.witnesses))
        for t in tables:
            print("```text\n" + t + "\n```")
        if args.check_report:
            report = Path(__file__).with_name("astra63_w20_short_hecke_frames_and_congruence_crucible.md")
            data = report.read_text(encoding="utf8")
            assert all(data.count("```text\n" + t + "\n```") == 1 for t in tables)
            print("PASS: four exact report tables")
