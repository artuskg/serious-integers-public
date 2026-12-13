#!/usr/bin/env python3
"""Exact Wave 20 round 3 replay. Offline Python + SymPy; --selftest adds mutations.

The three cohorts are disjoint from every sealed level. All searches verify their
certificates: no floating solver, modular-form database or generated input file.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import gcd, isqrt, lcm, prod

import sympy as s
from sympy import Matrix as Mat
from sympy import eye, zeros
from sympy.matrices.normalforms import hermite_normal_form as hnf
from sympy.matrices.normalforms import smith_normal_decomp

if not __debug__:
    raise RuntimeError("run with assertions enabled")


# Guarded weight-two reconstruction from the first-round Manin plus verifier.
def guard(n):
    if not isinstance(n, int) or not 1 <= n < 120 or not s.mobius(n):
        raise ValueError("outside the squarefree calibration domain")


@cache
def wt2_params(n):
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


WT2_LEVELS = [n for n in range(1, 120) if s.mobius(n) and wt2_params(n)[2]]


def ker(a):
    return Mat.hstack(*a.nullspace()) if a.rows else eye(a.cols)


def coords(v):
    # A left inverse of a full column rank matrix
    i = list(v.T.rref()[1])
    return v[i, :].inv() * eye(v.rows)[i, :]


def manin(n):
    ps, index, dim, *_ = wt2_params(n)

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
    ps, _index, dim, b, *_ = wt2_params(n)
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
        sep = sum(
            (base**i * t for i, (p, t) in enumerate(tt.items()) if p <= b),
            zeros(z.cols),
        )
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
        m = wt2_params(n)[4]
        for a in WT2_LEVELS:
            if not n % a:
                lengths[a] = max(lengths.get(a, 0), m, max(wt2_params(a)[0]))
    return {a: primitive(a, r) for a, r in sorted(lengths.items())}


def packets(n, src):
    _ps, _index, dim, b, m, *_ = wt2_params(n)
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


# Integral Eisenstein products, Sturm rank and rational Hecke lines.
LEVELS = [n for n in range(1, 21) if s.mobius(n)]


@cache
def params(n, k):
    assert n in LEVELS and 4 <= k <= 24 and k % 2 == 0
    ps = tuple(s.factorint(n))
    I = prod(p + 1 for p in ps)
    e2, e3 = (prod(1 + int(s.kronecker_symbol(a, p)) for p in ps) for a in (-4, -3))
    c = 2 ** len(ps)
    g = (12 + I - 3 * e2 - 4 * e3 - 6 * c) // 12
    d = (k - 1) * (g - 1) + (k // 2 - 1) * c + (k // 4) * e2 + (k // 3) * e3
    b = k * I // 12
    return ps, I, d, b, max(2 * b, 4 * d)


@cache
def series(k, length):
    const = Q(-s.bernoulli(k) / (2 * k))
    a = [const.numerator] + [0] * length
    for j in range(1, length + 1):
        t = const.denominator * j ** (k - 1)
        for i in range(j, length + 1, j):
            a[i] += t
    return a


@cache
def eisen(n, k, t, length):
    ps = tuple(s.factorint(n))
    assert 4 <= k or t
    src = series(k, length)
    a = [0] * (length + 1)
    for d in s.divisors(n):
        sign = (-1) ** sum((t >> i) & 1 for i, p in enumerate(ps) if d % p == 0)
        factor = sign * d ** (k // 2)
        for j in range(length // d + 1):
            a[d * j] += src[j] * factor
    return a


def conv(a, b):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(len(a))]


def seed(n, k, r, i, j, length):
    t = i ^ j
    m = n
    a = eisen(m, r, i, length)
    b = eisen(m, k - r, j, length)
    c = eisen(m, k, t, length)
    d = conv(a, b)
    v = [c[0] * x - d[0] * y for x, y in zip(d, c)]
    den = gcd(*v)
    return [x // den for x in v] if den else v


def hecke(h, n, k, m, length):
    return [0] + [
        sum(
            d ** (k - 1) * h[j * m // (d * d)]
            for d in s.divisors(gcd(j, m))
            if gcd(d, n) == 1
        )
        for j in range(1, length + 1)
    ]


def independent(a, piv):
    a = a[:]
    for j, b in sorted(piv.items()):
        if a[j]:
            a = [b[j] * x - a[j] * y for x, y in zip(a, b)]
            g = gcd(*a)
            if g:
                a = [x // g for x in a]
    for j, x in enumerate(a):
        if x:
            piv[j] = a
            return True
    return False


def build(n, k):
    _, _, d, b, _ = params(n, k)
    if not d:
        return []
    if k == 4 and n in (13, 17, 19):
        return None
    piv = {}
    choices = []
    lim = 2 ** len(s.factorint(n))
    for r in range(2, k // 2 + 1, 2):
        for i in range(int(r == 2), lim):
            for j in range(max(i if 2 * r == k else 0, int(k - r == 2)), lim):
                for t0 in (1, 4, 10, 20):
                    h = seed(n, k, r, i, j, t0 * b)
                    if not any(h):
                        break
                    ok = False
                    for t in range(1, t0 + 1):
                        if independent(hecke(h, n, k, t, b)[1:], piv):
                            choices.append((r, i, j, t))
                            ok = True
                            if len(choices) == d:
                                return choices
                    if t0 == 1 and not ok:
                        break
                    if t0 >= 4 and not ok:
                        break
    raise ValueError((n, k, d, len(piv)))


def basis(n, k, choices, length):
    _, _, d, b, _ = params(n, k)
    if choices is None:
        return small(n, length)
    assert len(choices) == d
    rows = []
    used = {}
    for r, i, j, t in choices:
        q = (r, i, j)
        if q not in used:
            L = length * max(u[-1] for u in choices if u[:3] == q)
            used[q] = seed(n, k, r, i, j, L)
        rows.append(hecke(used[q], n, k, t, length)[1:])
    H = Mat(rows)
    piv = H[:, :b].rref()[1]
    assert len(piv) == d
    return H[:, piv].inv() * H, piv


def tp(F, piv, n, k, p):
    return Mat.hstack(
        *(
            F[:, p * (j + 1) - 1]
            + (
                p ** (k - 1) * F[:, (j + 1) // p - 1]
                if n % p and not (j + 1) % p
                else zeros(F.rows, 1)
            )
            for j in piv
        )
    )


def rational(n, k, choices):
    ps, _, d, b, m = params(n, k)
    if not d:
        return []
    for last in (2, 3, 5, 7, 11, 13, 17, 19):
        F, piv = basis(n, k, choices, max(m, n, b * last))
        S = sum(
            (
                j * tp(F, piv, n, k, p)
                for j, p in enumerate(s.primerange(2, last + 1), 1)
            ),
            zeros(d),
        )
        cp = S.charpoly().as_poly()
        if cp.is_sqf:
            break
    if not cp.is_sqf:
        raise ValueError(n, k, "pencil")
    roots = cp.ground_roots()
    out = []
    for root in roots:
        diff = S - root * eye(d)
        a0 = diff.T.nullspace()[0].T
        a = a0 * F
        a = a / a[0]
        assert all(v.is_Integer for v in a)
        assert all(a[p - 1] ** 2 == p ** (k - 2) for p in ps)
        z = diff.nullspace()[0]
        z = z / (a[:, piv] * z)[0]
        assert a[:, piv] * F == a and a[:, piv].dot(z) == 1
        out.append((a[:, :m], z, F[:, :m]))
    return sorted(out, key=lambda r: list(r[0]))


def small(n, length):
    assert n in (13, 17, 19)
    k = 16
    _, _, d, b, _ = params(n, k)
    piv = {}
    choices = []
    for r in range(2, 9, 2):
        for i in range(int(r == 2), 2):
            for j in range(2):
                L = max(b, n, length + 1)
                h = seed(n, k, r, i, j, 5 * L)
                for t in range(1, 6):
                    row = hecke(h, n, k, t, L)[1:]
                    if independent(row[:b], piv):
                        choices.append((row, 1 - 2 * (i ^ j)))
    assert len(choices) == d, (n, len(choices), d)
    H = Mat([row for row, _ in choices])
    Z = Mat([[row[0]] + [sign * x for x in row[:n]] for row, sign in choices])
    H = Mat.hstack(*Z.T.nullspace()).T * H
    assert H.cols >= length + 1 and H.rows == params(n, 4)[2] and not any(H[:, 0])
    # Delta = q E where qE' = (E2-1)E
    den = [1]
    e = series(2, length)
    for j in range(1, length + 1):
        coeff, rem = divmod(sum(den[j - i] * e[i] for i in range(1, j + 1)), j * e[0])
        assert rem == 0
        den.append(coeff)
    rows = []
    for row in H.tolist():
        out = [0]
        for j in range(1, length + 1):
            out.append(row[j] - sum(den[j - i] * out[i] for i in range(1, j)))
        rows.append(out[1:])
    F = Mat(rows)
    piv = F[:, : params(n, 4)[3]].rref()[1]
    return F[:, piv].inv() * F, piv


def clear(a):
    if not a.rows or not a.cols:
        return a, 1
    q = lcm(*(int(s.denom(x)) for x in a))
    return Mat((a * q).tolist()), q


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
                tab[i] = (
                    row
                    if i == r
                    else [(new * z - t0 * y) // scale for z, y in zip(u, row)]
                )
            basis[r] = j
            scale = new
    return (Mat(x[:m]) - Mat(x[m:])) / scale, a - Mat([tab[-1][:m]]) / scale


def ceiling(x):
    return -int((-x) // 1)


def norm(v):
    return max(abs(int(x)) for x in v)


def lats(z, F):
    d, m = F.shape
    h, den = clear(F)
    r = clear(hnf(h).inv() * z * den)[1]
    piv = F.rref()[1]
    free = [i for i in range(m) if i not in piv]
    if den == 1:
        P = eye(m)[:, piv]
        B = eye(m)[:, free] - P * F[:, free]
        u = P * z * r
    else:
        D, P, Q = smith_normal_decomp(h, domain=s.ZZ)
        assert P * h * Q == D and abs(Q.det()) == abs(P.det()) == 1
        B = Q[:, d:]
        u = Q[:, :d] * D[:, :d].inv() * P * z * r * den
    assert all(x.is_Integer for x in u) and F * u == r * z and not any(F * B)
    return r, u, B


def reduce(B):
    if B.cols == 0:
        return B
    T, U = B.T.lll_transform(delta=Q(9, 10))
    assert T == U * B.T and abs(U.det(method="domain-ge")) == 1
    return T.T


def check_lp(a, z, F, C, x, v):
    piv = F.rref()[1]
    D = a.dot(x)
    assert F[:, piv] == eye(F.rows) and v[:, piv] * F == v and v[:, piv].dot(z) == 0
    assert C.rows == F.rows - 1 and C * x == zeros(C.rows, 1) and max(map(abs, x)) == 1
    assert sum(map(abs, a - v)) == D > 0
    return D


def lp(a, z, F):
    w = F - z * a
    C = w[list(w.T.rref()[1]), :]
    x, v = distance(a, C)
    D = check_lp(a, z, F, C, x, v)
    return D, x, v, C


def check_lift(a, z, F, r, u, b, j=None):
    assert u.shape == (a.cols, 1) and all(x.is_Integer for x in u) and norm(u) == b
    val = a.dot(u)
    assert val > 0 and val % r == 0 and F * u == z * val
    if j is not None:
        assert val == r * j
    return int(val // r)


def covering(B, loss):
    # Projection-volume bound for a *basis* and the centered parallelepiped bound.
    ell = B.cols
    if not ell:
        assert not loss
        return 0, 0
    J = list(B.T.rref()[1])
    T = B[J, :]
    while True:
        Z = B * T.inv()
        val, i, j = max((abs(Z[i, j]), i, j) for i in range(B.rows) for j in range(ell))
        if val <= 1:
            break
        J[j] = i
        T = B[J, :]
    determinant = abs(int(T.det(method="domain-ge")))
    root = int(s.integer_nthroot(determinant, ell)[0])
    assert root**ell <= determinant < (root + 1) ** ell
    low = max(
        loss,
        s.Rational(root, 2),
        s.Rational(max(gcd(*map(int, row)) for row in B.tolist()), 2),
    )
    high = s.Rational(max(sum(map(abs, row)) for row in B.tolist()), 2)
    assert low <= high and (ell != 1 or low == high)
    return low, high


# Small-rank affine branch and bound. Every negative leaf replays its dual
# in the original variables, independently of the integer simplex pivots.
class Tree:
    def __init__(self, B, y):
        m, l = B.shape
        self.b = B
        self.y = y
        self.nodes = 0
        self.steps = 0
        c = B.row_join(-s.ones(m, 1))
        A = c.col_join((-B).row_join(-s.ones(m, 1)))
        self.k = 2 * m
        extra = eye(l).col_join(B)
        self.n = extra.rows
        A = A.col_join(extra.row_join(zeros(self.n, 1)))
        v = y.col_join(-y).col_join(zeros(l, 1)).col_join(y)
        J = list(B.T.rref()[1])
        J += [m + J[0]]
        H = A[J, :]
        det = int(abs(H.det(method="domain-ge")))
        inv = H.inv() * det
        T = A * inv
        co = -inv[-1, :]
        assert min(co) >= 0
        costs = T.row_join(v * det - T * v[J, :]).col_join(co.row_join(co * v[J, :]))
        self.A = A
        self.v = v
        self.table = (det, [list(map(int, row)) for row in costs.tolist()], J)

    def solve(self, K, limit):
        def dfs(scale, t, basis, cuts):
            def originals(i):
                if i < self.k + self.n:
                    return self.A[i, :], self.v[i]
                return cuts[i - self.k - self.n]

            def certify(weights, rhs):
                combined = zeros(1, self.b.cols + 1)
                bound = 0
                for ii, weight in weights:
                    assert weight >= 0
                    if weight:
                        vec, bias = originals(ii)
                        combined += weight * vec
                        bound += weight * bias
                assert (
                    combined == (-rhs) * eye(self.b.cols + 1)[-1, :] and bound > K * rhs
                )

            self.nodes += 1
            if self.nodes > limit:
                raise OverflowError
            bland = False
            seen = set()
            while True:
                co = t[-1]
                if co[-1] > K * scale:
                    return certify(zip(basis, co), scale)
                bad = [
                    i
                    for i, r in enumerate(t[:-1])
                    if r[-1] > 0 and (i < self.k or i >= self.k + self.n)
                ]
                if not bad:
                    break
                self.steps += 1
                if tuple(basis) in seen:
                    bland = True
                seen.add(tuple(basis))
                i = bad[0] if bland else max(bad, key=lambda i: t[i][-1])
                p = t[i]
                j = None
                for h, v in enumerate(p[:-1]):
                    if v > 0 and (
                        j is None or (co[h] * p[j], basis[h]) < (co[j] * v, basis[j])
                    ):
                        j = h
                if j is None:
                    return certify(
                        [(i, scale)] + [(k, -t0) for k, t0 in zip(basis, p)], 0
                    )
                # pivot: any row row_new=row-row[j]/p[j]*p, but column j is row[j]/p[j].
                # reduced objective val increases, not decreases, so update it separately below.
                new = p[j]
                P = p.copy()
                P[j] = 0
                out = []

                for h, row in enumerate(t):
                    x = row[j]
                    R = [(new * z - x * y) // scale for z, y in zip(row, P)]
                    R[j] = x
                    if h == len(t) - 1:
                        R[-1] = (new * row[-1] + x * P[-1]) // scale
                    out.append(R)
                t = out
                basis = basis.copy()
                basis[j] = i
                scale = new
            choice = None
            for i, row in enumerate(t[self.k : self.k + self.n]):
                f = row[-1] % scale
                if not f:
                    continue
                left = right = None
                for h, u in enumerate(row[:-1]):
                    if u > 0 and (left is None or co[h] * row[left] < co[left] * u):
                        left = h
                    if u < 0 and (right is None or co[h] * row[right] > co[right] * u):
                        right = h
                aa = f * co[left] // row[left] if left is not None else (K + 1) * scale
                bb = (
                    (scale - f) * co[right] // -row[right]
                    if right is not None
                    else (K + 1) * scale
                )
                key = (min(aa, bb), max(aa, bb), min(f, scale - f))
                if choice is None or key > choice[0]:
                    choice = (key, row, f, aa > bb, i)
            if choice is None:
                sol = self.y + self.b * Mat(
                    [r[-1] // scale for r in t[self.k : self.k + self.b.cols]]
                )
                assert norm(sol) <= K, (sol, K)
                return sol
            _, row, f, flip, index = choice
            rows = [row[:-1] + [f], [-x for x in row[:-1]] + [scale - f]]
            linear, bias = originals(index + self.k)
            floor = row[-1] // scale
            split = [(linear, bias - floor), (-linear, floor + 1 - bias)]
            assert (
                all(v.is_Integer for v in linear)
                and bias.is_Integer
                and linear[-1] == 0
            )
            if flip:
                rows.reverse()
                split.reverse()
            for krow, cut in zip(rows, split):
                res = dfs(scale, t[:-1] + [krow, t[-1]], basis, cuts + [cut])
                if res is not None:
                    return res
            return None

        return dfs(*self.table, [])


def gs(B):
    stack = []
    norms = []
    for j in range(B.cols):
        v = B[:, j]
        for h, t in zip(stack, norms):
            v -= h * (v.dot(h) / t)
        v, _ = clear(v)
        v = v / gcd(*map(int, v))
        stack.append(v)
        norms.append(v.dot(v))
    return stack, norms


def scal(a, b):
    return sum(x * y for x, y in zip(a, b))


def near(B, u):
    gs0, norms = gs(B)
    v = u
    for j in reversed(range(B.cols)):
        v = v - B[:, j] * round(v.dot(gs0[j]) / norms[j])
    return v


class Enum:
    def __init__(self, B, offset):
        self.nodes = 0
        self.m = B.rows
        gs0, norms = gs(B)
        self.info = []
        y = offset.copy()
        for j in range(B.cols):
            y -= gs0[j] * (offset.dot(gs0[j]) / norms[j])
            a = gs0[j]
            den = int(a.dot(B[:, j]))
            assert den > 0
            self.info.append(
                (list(map(int, a)), den, int(norms[j]), list(map(int, B[:, j])))
            )
        self.offset = offset
        self.perp = y


def exclude(a, r, u, B, K, fixed):
    """Exact Fincke-Pohst exclusion; an affine fiber or every nonzero response."""
    y = near(B, u)
    T = B if fixed else reduce(B.row_join(y))
    m = T.rows
    off = y if fixed else zeros(m, 1)
    E = Enum(T, off)
    inverse = (T.T * T).inv() * T.T
    bounds = [
        ceiling(abs(row.dot(off)) + K * sum(map(abs, row)))
        for row in [inverse[i, :] for i in range(T.cols)]
    ]
    # Every scalar in every leaf is in [-total,total]. One spare bit detects
    # a negative component in either K+v or K-v via the lowest violating digit.
    total = max(
        [K]
        + [
            int(abs(off[i]) + sum(abs(x) * b for x, b in zip(T[i, :], bounds)))
            for i in range(m)
        ]
    )
    bits = total.bit_length() + 3
    one = ((1 << (bits * m)) - 1) // ((1 << bits) - 1)
    mask = one << (bits - 1)

    def pack(v):
        return sum(int(x) << (bits * i) for i, x in enumerate(v))

    info = []
    init = []
    for i, (row, den, nsq, col) in enumerate(E.info):
        init.append(-scal(row, list(map(int, off))))
        v = [scal(t[0], col) for t in E.info[:i]]
        assert a.dot(Mat(col)) % r == 0
        info.append((den, nsq, v, pack(col), int(a.dot(Mat(col)) / r)))
    scale = 10**16
    spent = E.perp.dot(E.perp)
    budget0 = int(scale * spent)
    nodes = 0
    vv = pack(off)
    coeff = [0] * T.cols

    def rec(i, response, cost, zero, vec):
        nonlocal nodes
        nodes += 1
        budget = scale * m * K * K - cost
        if budget < 0:
            return
        if i < 0:
            if not response:
                return
            if ((K * one + vec) | (K * one - vec)) & mask:
                return
            v = off + T * Mat(coeff)
            assert norm(v) <= K and a.dot(v) == response * r
            raise AssertionError(("false lower bound", K, list(v)))
        den, norm2, v, col, jj = info[i]
        center = init[i]
        span = isqrt(((budget + 1) * norm2 - 1) // scale)
        l = max(-bounds[i], -((span - center) // den))
        h = min(bounds[i], (center + span) // den)
        if zero:
            l = max(l, 0)
        for t in range(l, h + 1):
            new = cost + (scale * (den * t - center) ** 2) // norm2
            coeff[i] = t
            if t:
                for h1, z in enumerate(v):
                    init[h1] -= z * t
            rec(i - 1, response + t * jj, new, zero and not t, vec + col * t)
            if t:
                for h1, z in enumerate(v):
                    init[h1] += z * t

    rec(T.cols - 1, int(a.dot(off) / r), budget0, not fixed, vv)
    return nodes


# (N, k, lexicographic rational line, M) -> lower t, lower kappa,
# two upper witnesses; None means the same witness certifies both.
# fmt: off
HARD = {(6, 16, 1, 32): (1084, 1691,
                  [931, -580, -848, -366, 105, 986, 895, -1084, 72, -268, 790, -454, 873, -56, -889, 824, -250, -346, -662, 894, 534, 739, 202, 220, 289, -93, -26, -270,
                   37, -79, -10, -90],
                  [-138, -1505, 385, -859, -635, -496, -1358, 1128, -320, -60, 1842, -1215, -1554, -657, -568, 1478, 1482, -653, -841, -134, -440, -598, -62, -161, -158,
                   19, -29, 59, 69, 6, 36, 15]),
 (6, 16, 3, 32): (1091, 1555,
                  [-798, 111, -825, 1160, 1178, 92, -1077, 617, 630, -67, -863, -326, -179, -979, 549, -365, -137, 207, -1166, -633, 283, -151, -377, 115, -42, -130, 7,
                   -65, 29, -16, 12, -22],
                  [20, 1469, -704, 342, -1184, 226, -42, -637, -864, 1040, 146, 506, 1136, -624, 270, 112, 182, -1555, -1064, -408, -1044, -604, -149, -379, -192, -29,
                   -84, -1, 16, -1, 10, 6]),
 (10, 10, 1, 30): (33, 37, [-12, 10, 28, 33, 26, -3, 29, 8, 9, -22, -9, -29, 16, -16, -25, -2, -6, -28, -20, 11, 26, -19, 8, -16, 7, 6, -10, -4, 3, 5],
                   [20, 16, -14, -12, 18, -13, -23, -15, 29, -36, -31, -21, -31, -12, 22, 6, -9, 0, -10, 6, -37, 10, -7, 19, -23, -2, -3, 4, 0, -9]),
 (10, 12, 1, 36): (120, 158,
                   [138, -21, -94, -136, 108, -135, -89, 118, 126, -24, -6, 2, 29, 49, -129, -75, 18, 53, 91, -85, 67, 58, 0, -49, 40, 56, 34, -69, 23, -8, 47, -40, 10,
                    -12, 20, -7],
                   [66, -138, 43, -127, 86, 20, 183, 92, -79, -72, -131, -112, -29, 150, 183, -48, -58, -126, -17, 18, 195, 81, -36, 186, -151, -7, 3, 102, -18, 2, -55,
                    69, -24, 19, -43, 13]),
 (10, 12, 2, 36): (129, 158,
                   [-50, -97, 96, 40, -116, 111, -166, 57, 48, -24, 69, -79, -41, 29, -100, -59, -140, 63, -91, -85, -97, -114, -98, -151, -10, -51, -9, -53, 1, -8, 17,
                    -36, 5, -10, 6, -9],
                   [-10, -20, 157, -128, -184, 42, 73, 51, -80, 72, -90, 45, 77, 110, 153, -3, -131, 90, -184, 192, -185, -148, 38, 26, -34, -149, -49, 108, -34, 18, -84,
                    50, -11, 12, -31, 2]),
 (10, 12, 3, 36): (142, 154,
                   [134, -159, 84, -170, -46, -135, -46, -49, -101, -24, 170, -155, -98, -83, -32, -150, 65, 55, -116, -106, -60, -46, -6, -18, -71, -47, -2, 0, -1, -10,
                    -18, 3, -4, -3, -8, -6],
                   None),
 (13, 8, 1, 18): (8, 8, [-2, -5, -3, 4, -4, 2, 6, -2, -6, -6, 2, 2, -8, 3, 1, 0, 0, -1], None),
 (14, 8, 2, 32): (13, 13, [9, 8, 9, -9, -7, -7, -4, -9, -4, 0, 4, 2, 4, -11, -1, -1, 2, 13, 7, 6, -7, -5, 5, -5, 3, 4, 4, 0, -2, 4, -1, 1], None),
 (15, 8, 1, 32): (15, 15, [-11, 16, 7, -10, 8, 13, -11, -1, -2, 7, -8, 11, 9, -10, 2, -16, 7, -9, -14, 13, -4, 14, -6, -12, 1, 12, -1, -2, 2, -5, 0, 3], None),
 (15, 8, 2, 32): (13, 15, [4, -6, 12, 8, -8, -1, 11, -13, 3, 2, 2, 4, 4, -3, -12, 1, -13, -2, 10, -13, -5, 12, 9, 8, -1, 12, 0, -2, 0, 7, 1, 5],
                  [14, 14, -7, 13, -12, -13, 1, -13, -2, 3, 18, 15, 3, 11, 0, 18, -16, -3, -8, -6, 2, -11, -6, -18, -6, 1, -1, -2, 6, -11, 3, 5]),
 (17, 6, 2, 18): (9, 9, [-7, 9, -8, 7, 9, -5, -8, 6, 8, 6, -2, 8, -9, -9, -4, 1, -1, 5], None),
 (17, 8, 1, 24): (96, 96, [15, 45, 0, 43, -85, -26, 63, 96, 16, 97, -100, -100, 99, -100, 69, 95, -75, 31, 78, 0, 0, -18, -23, -47], None),
 (17, 8, 1, 40): (4, 4, [1, 0, -3, -3, -2, -3, -1, -4, 2, -4, -1, 1, 2, 0, -2, -2, -4, -3, 1, 1, -1, 3, 3, 0, -1, -3, -4, 1, 0, 1, 2, -1, -1, -1, -2, 0, -2, -1, 2, -1],
                  None),
 (19, 6, 1, 20): (5, 5, [4, -3, -1, -4, 4, 1, 3, -4, 4, 1, 5, 2, -2, -1, -5, -1, -1, 1, -1, 1], None),
 (19, 6, 2, 20): (10, 10, [10, -4, -8, -1, 8, 2, -4, -9, -5, 0, 9, 10, -10, -6, -9, 10, -3, 0, 9, 5], None)}
# fmt: on


def residual(a, C, k):
    # Rational arithmetic for the squared residual data; no square roots needed.
    m = a.cols
    J = list(range((m - 1) // 2, m))
    W = C[:, J]
    w = W[list(W.T.rref()[1]), :]
    A = a[:, J]
    H = s.diag(*(s.Rational(1, (i + 1) ** (k - 1)) for i in J))
    V = A * H * w.T * (w * H * w.T).inv() * w if w.rows else zeros(1, len(J))
    r = A - V
    u = H * r.T
    assert not any(W * u) and A.dot(u) == r.dot(u)
    energy = r.dot(u)
    peak = max(x * y for x, y in zip(r, u))
    return energy, peak, (s.Rational(m, 2) ** (k - 1) * energy**2 / peak if peak else 0)


def calibrate(details):
    src = sources(WT2_LEVELS)
    out = {}
    for n in WT2_LEVELS:
        blocks = packets(n, src)
        for key, a in blocks.items():
            if key[0] != n or a.rows != 1:
                continue
            C = (
                Mat.vstack(*[v for t, v in blocks.items() if t != key])
                if len(blocks) > 1
                else zeros(0, a.cols)
            )
            ids = n, key[1] + 1
            e, p, L = residual(a, C, 2)
            x, v = distance(a, C)
            D = a.dot(x)
            assert (
                not any(C * x)
                and max(map(abs, x)) == 1
                and sum(map(abs, a - v)) == D
                and C.col_join(v).rank() == C.rows
            )
            assert 0 <= L <= D**2
            out[ids] = (e, p, L, D)
            if details:
                print("RESIDUAL", *ids, a.cols, e, p, L, D, flush=True)
    assert len(out) == 73
    return out


def small_search(a, F, z, r, u, B, h, x):
    initial = near(B, u - h * x) + h * x
    assert all(c.is_Integer for c in initial)
    test = Tree(B, initial)
    lo = ceiling(h)
    hi = norm(initial)
    first = initial
    while lo < hi:
        guess = (lo + hi) // 2
        v = test.solve(guess, 10000)
        if v is None:
            lo = guess + 1
        else:
            hi = norm(v)
            first = v
    assert test.solve(hi - 1, 10000) is None
    check_lift(a, z, F, r, first, hi, 1)
    t = hi
    best = first
    nodes = test.nodes
    for j in range(2, 1 + int((t - 1) // h)):
        if j * h >= t:
            break
        trial = Tree(B, j * first)
        while True:
            v = trial.solve(t - 1, 10000)
            if v is None:
                break
            t = norm(v)
            best = v
            check_lift(a, z, F, r, best, t, j)
        nodes += trial.nodes
    return t, hi, best, first, nodes


def wide_search(key, a, r, u, B, h):
    low, klo, y, y1 = HARD[key]
    y = Mat(y)
    y1 = Mat(y1) if y1 is not None else y
    nodes = 0
    if key in [(17, 6, 2, 18), (17, 8, 1, 24)]:
        trial = Tree(B, near(B, u))
        assert trial.solve(low - 1, 1000) is None
        assert 2 * h > low - 1 and low == klo
        nodes = trial.nodes
    else:
        if low > ceiling(h):
            if 2 * h > low - 1 or key == (17, 8, 1, 40):
                for j in range(1, 1 + int((low - 1) // h)):
                    nodes += exclude(a, r, j * u, B, low - 1, True)
            else:
                nodes += exclude(a, r, u, B, low - 1, False)
        if klo > low:
            nodes += exclude(a, r, u, B, klo - 1, True)
    return low, klo, y, y1, nodes


def case(key, a, z, F, r, h, x, details):
    rr, u, B = lats(z, F)
    assert rr == r
    B = reduce(B)
    if key in HARD:
        lo, klo, v, first, nodes = wide_search(key, a, r, u, B, h)
    else:
        lo, klo, v, first, nodes = small_search(a, F, z, r, u, B, h, x)
    hi = norm(v)
    khi = norm(first)
    j = check_lift(a, z, F, r, v, hi)
    check_lift(a, z, F, r, first, khi, 1)
    assert ceiling(h) <= lo <= hi <= khi and lo <= klo <= khi and j * h <= hi
    cl, ch = covering(B, klo - h)
    assert khi - h <= ch
    line = (
        r,
        r / h,
        h,
        ceiling(h),
        lo,
        hi,
        klo,
        khi,
        j,
        lo / h,
        hi / h,
        s.Rational(lo, ceiling(h)),
        s.Rational(hi, ceiling(h)),
        klo - h,
        khi - h,
        cl,
        ch,
    )
    print("LIFT", *key, *line, nodes, flush=True)
    if details:
        print("WITNESS", *key, list(v), list(first), flush=True)
    return line


def census(details):
    counts = Counter()
    targets = {}
    hard = set()
    spaces = 0
    for k in range(4, 17, 2):
        for n in LEVELS:
            _, _, d, b, m = params(n, k)
            if d > 15:
                continue
            spaces += 1
            forms = rational(n, k, build(n, k))
            counts[k] += len(forms)
            for i, (a0, z, F0) in enumerate(forms, 1):
                assert F0[:, :b].rank() == d
                first_r = None
                for tag, M in [("B", b), ("2B", 2 * b), ("M0", m)]:
                    a = a0[:, :M]
                    F = F0[:, :M]
                    key = (n, k, i, M)
                    D, x, _v, C = lp(a, z, F)
                    H, den = clear(F)
                    r = clear(hnf(H).inv() * z * den)[1]
                    if first_r is None:
                        first_r = r
                    assert r == first_r
                    h = r / D
                    e, p, L = residual(a, C, k)
                    assert L <= D**2
                    if details:
                        print("LP", tag, *key, r, D, h, e, p, L, flush=True)
                    if h <= 1:
                        continue
                    if tag != "B":
                        assert key in HARD
                        hard.add(key)
                    line = case(key, a, z, F, r, h, x, details)
                    targets[key] = line
                    counts[tag] += 1
    assert hard == set(HARD) and [counts[t] for t in ("B", "2B", "M0")] == [51, 14, 1]
    assert spaces == 74 and sum(counts[i] for i in range(4, 17, 2)) == 67
    print("CENSUS", spaces, counts, len(targets), flush=True)
    return targets


def mutations():
    def must_fail(fn, *args):
        try:
            fn(*args)
        except (ValueError, AssertionError):
            return
        raise RuntimeError("mutation survived: " + fn.__name__)

    for n in (0, 4, 801, -1):
        must_fail(guard, n)
    must_fail(params, 21, 4)
    must_fail(params, 1, 2)
    a, z, F = rational(6, 8, build(6, 8))[0]
    a = a[:, :8]
    F = F[:, :8]
    D, x, v, C = lp(a, z, F)
    r, u, B = lats(z, F)
    B = reduce(B)
    h = r / D
    assert (r, h) == (288, s.Rational(53360, 27763))
    t, k, best, first, _ = small_search(a, F, z, r, u, B, h, x)
    assert (t, k, check_lift(a, z, F, r, best, t)) == (22, 58, 3)
    must_fail(check_lp, a, z, F, C, x * 2, v)
    must_fail(check_lp, a, z, F, C, x, v + a)
    must_fail(check_lift, a, z, F, r, first, k - 1, 1)
    must_fail(check_lift, a, z, F, r, best, t, 1)
    must_fail(check_lift, a, z, F, r, first + eye(8)[:, 0], k, 1)
    must_fail(check_lift, a, z, F, r + 1, first, k, 1)
    # Exhaustive exclusions must reject actual solutions on BOTH search domains.
    must_fail(exclude, a, r, u, B, t, False)
    must_fail(exclude, a, r, u, B, k, True)
    assert (
        Tree(B, first).solve(k - 1, 1000) is None
        and Tree(B, first).solve(k, 1000) is not None
    )
    assert residual(a, a, 8) == (0, 0, 0)
    # Delta and the irreducible level-one weight-24 space, not Eisenstein modules.
    basis24, piv = basis(1, 24, build(1, 24), 8)
    assert tp(basis24, piv, 1, 24, 2).charpoly().all_coeffs() == [1, -1080, -20468736]
    assert (
        params(1, 12)[2] == 1
        and params(1, 24)[2] == 2
        and not rational(1, 24, build(1, 24))
    )
    print(
        "SELFTEST guards, LP, fiber, response, caps, exact exclusion, residual and level-one controls PASS",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--details", action="store_true")
    opt = parser.parse_args()
    if opt.selftest:
        mutations()
    cal = calibrate(opt.details)
    assert all(row[0] for row in cal.values())
    print(
        "WEIGHT2",
        len(cal),
        "max N",
        max(WT2_LEVELS),
        "vanishing",
        sum(not row[0] for row in cal.values()),
        flush=True,
    )
    data = census(opt.details)
    print(
        "CERTIFIED",
        len(data),
        "exact t",
        sum(t[4] == t[5] for t in data.values()),
        "exact kappa",
        sum(t[6] == t[7] for t in data.values()),
        "strict t<kappa",
        sum(t[5] < t[6] for t in data.values()),
        flush=True,
    )


if __name__ == "__main__":
    main()
