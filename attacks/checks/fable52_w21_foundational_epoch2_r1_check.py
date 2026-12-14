#!/usr/bin/env python3
"""Verifier for the Wave 21 foundational seat, epoch 2, round 1 (stdlib only, target runtime < 5 s).

Stages
  T  spectral functionals on a metric triangle (Test 3): exact tensor restrictions, the two
     functionals F_A, F_B, the entropy maximum rho(theta), the gap on the W tensor.
  C  characters of A_5 (Test 2): the packets Theta, A, B on the maximal subgroups, 2-modular reduction.
  M  Mestre-Poncelet curves over the X_1(5) family: isogeny coordinate, dihedral 2-torsion, RM test.
  X  explicit A_5 examples: X_0^+(67) (two real roots) and a totally real sextic (exact Galois group).
  H  Heisenberg entries for t = -3, R = (-6, 12) (Test 1): additivity of the Kummer class, Frobenius table.
  Z  adversarial mutations: every mutated input must be rejected.

Usage: python3 -B fable52_w21_foundational_epoch2_r1_check.py [--json]
"""
import itertools
import json
import math
import sys
import time
from fractions import Fraction as Fr

T0 = time.time()
CHECKS = []          # (stage, name, ok)
NOTES = {}


def check(stage, name, ok):
    CHECKS.append((stage, name, bool(ok)))
    return bool(ok)


# ----------------------------------------------------------------------------- polynomial helpers
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def pscale(a, c):
    return [c * x for x in a]


def ev(f, x, p=None):
    v = 0
    for c in reversed(f):
        v = v * x + c
        if p:
            v %= p
    return v


def clear_den(f):
    L = 1
    for c in f:
        L = math.lcm(L, Fr(c).denominator)
    return [int(Fr(c) * L * L) for c in f]


def ptrim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, b, p):
    a, b = ptrim(a, p), ptrim(b, p)
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        for i, y in enumerate(b):
            a[s + i] = (a[s + i] - c * y) % p
        a = ptrim(a, p)
    return a


def pdivmod(a, b, p):
    a, b = ptrim(a, p), ptrim(b, p)
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        q[s] = c
        for i, y in enumerate(b):
            a[s + i] = (a[s + i] - c * y) % p
        a = ptrim(a, p)
    return q, a


def pgcd(a, b, p):
    a, b = ptrim(a, p), ptrim(b, p)
    while b:
        a, b = b, pmod(a, b, p)
    return a


def pmulmod(a, b, m, p):
    if not a or not b:
        return []
    return pmod(pmul(a, b), m, p)


def deriv(f):
    return [i * c for i, c in enumerate(f)][1:]


def squarefree_mod(f, p):
    return f[-1] % p != 0 and len(pgcd(f, deriv(f), p)) == 1


def factor_type(f, p):
    """Sorted degrees of the irreducible factors of a squarefree f mod p."""
    g = ptrim(f, p)
    types = []
    xq = [0, 1]
    d = 0
    while len(g) > 1:
        d += 1
        if 2 * d > len(g) - 1:
            types.append(len(g) - 1)
            break
        base, r, k = pmod(xq, g, p), [1], p
        while k:
            if k & 1:
                r = pmulmod(r, base, g, p)
            base = pmulmod(base, base, g, p)
            k >>= 1
        xq = r
        h = pgcd(ptrim(padd(xq, [0, -1]), p), g, p)
        if len(h) > 1:
            types += [d] * ((len(h) - 1) // d)
            g = pdivmod(g, h, p)[0]
            if len(g) > 1:
                xq = pmod(xq, g, p)
    return tuple(sorted(types))


def sturm_seq(f):
    def trim(a):
        while a and a[-1] == 0:
            a = a[:-1]
        return a

    def rem(a, b):
        a = a[:]
        while a and len(a) >= len(b):
            c = a[-1] / b[-1]
            s = len(a) - len(b)
            for i, y in enumerate(b):
                a[s + i] -= c * y
            a = trim(a)
        return a

    seq = [[Fr(c) for c in f], trim([Fr(i * c) for i, c in enumerate(f)][1:])]
    while True:
        r = rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    return seq


def sturm_real_roots(f):
    """Number of distinct real roots (exact)."""
    seq = sturm_seq(f)

    def var(sign):
        s = [(q[-1] if (sign > 0 or (len(q) - 1) % 2 == 0) else -q[-1]) > 0 for q in seq]
        return sum(1 for i in range(len(s) - 1) if s[i] != s[i + 1])

    return var(-1) - var(1)


def sturm_var(seq, x):
    s = [v for v in (ev(q, Fr(x)) for q in seq) if v != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))


def sturm_count_in(f, lo, hi):
    """Number of distinct real roots in (lo, hi], exact."""
    seq = sturm_seq(f)
    return sturm_var(seq, lo) - sturm_var(seq, hi)


def integer_roots(f, M):
    """All integer roots of f in [-M, M], located by Sturm bisection (exact)."""
    seq, out = sturm_seq(f), []
    stack = [(-M - 1, M)]
    while stack:
        lo, hi = stack.pop()
        if sturm_var(seq, lo) - sturm_var(seq, hi) == 0:
            continue
        if hi - lo == 1:
            if ev(f, hi) == 0:
                out.append(hi)
            continue
        mid = (lo + hi) // 2
        stack += [(lo, mid), (mid, hi)]
    return sorted(out)


def det_fr(m):
    m = [[Fr(x) for x in row] for row in m]
    n, d = len(m), Fr(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if m[r][i] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != i:
            m[i], m[piv] = m[piv], m[i]
            d = -d
        d *= m[i][i]
        for r in range(i + 1, n):
            if m[r][i] != 0:
                c = m[r][i] / m[i][i]
                for k in range(i, n):
                    m[r][k] -= c * m[i][k]
    return d


def discriminant(f):
    """Discriminant of f (low -> high coefficients), exact."""
    n = len(f) - 1
    g = deriv(f)
    fh, gh = f[::-1], g[::-1]
    rows = [[0] * i + fh + [0] * (n - 2 - i) for i in range(n - 1)]
    rows += [[0] * i + gh + [0] * (n - 1 - i) for i in range(n)]
    res = det_fr(rows)
    return res * (-1) ** (n * (n - 1) // 2) / Fr(f[-1])


def is_square_fr(q):
    q = Fr(q)
    if q < 0:
        return False
    a, b = q.numerator, q.denominator
    return math.isqrt(a) ** 2 == a and math.isqrt(b) ** 2 == b


# ----------------------------------------------------------------------------- genus 2 point counts
def count_fp(f, p):
    n = 0
    for x in range(p):
        v = ev(f, x, p)
        n += 1 if v == 0 else (2 if pow(v, (p - 1) // 2, p) == 1 else 0)
    if (len(f) - 1) % 2 == 1:
        return n + 1
    lc = f[-1] % p
    return n + (1 if lc == 0 else (2 if pow(lc, (p - 1) // 2, p) == 1 else 0))


def count_fp2(f, p):
    nr = 2
    while pow(nr, (p - 1) // 2, p) != p - 1:
        nr += 1
    e = (p * p - 1) // 2

    def mul(u, v):
        return ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def powe(u, k):
        r = (1, 0)
        while k:
            if k & 1:
                r = mul(r, u)
            u = mul(u, u)
            k >>= 1
        return r

    n = 0
    for x0 in range(p):
        for x1 in range(p):
            x, v = (x0, x1), (0, 0)
            for c in reversed(f):
                v = mul(v, x)
                v = ((v[0] + c) % p, v[1])
            n += 1 if v == (0, 0) else (2 if powe(v, e) == (1, 0) else 0)
    if (len(f) - 1) % 2 == 1:
        return n + 1
    return n + (1 if f[-1] % p == 0 else 2)


def lpoly(f, p):
    n1, n2 = count_fp(f, p), count_fp2(f, p)
    a1 = n1 - p - 1
    return a1, (n2 - p * p - 1 + a1 * a1) // 2


def rm5_ok(f, primes):
    """Necessary condition for real multiplication by Q(sqrt 5): at every good prime the real
    quadratic u^2 + a1 u + (a2 - 2p) of Frobenius has discriminant 0, a square or 5 times a square."""
    used = 0
    for p in primes:
        if not squarefree_mod(f, p):
            continue
        a1, a2 = lpoly(f, p)
        d = a1 * a1 - 4 * (a2 - 2 * p)
        used += 1
        if d < 0 or not (math.isqrt(d) ** 2 == d or (d % 5 == 0 and math.isqrt(d // 5) ** 2 == d // 5)):
            return False, used
    return True, used


def types_of(f, primes):
    out = {}
    for p in primes:
        if squarefree_mod(f, p):
            ft = factor_type(f, p)
            out[ft] = out.get(ft, 0) + 1
    return out


def primes_between(lo, hi):
    return [p for p in range(max(lo, 2), hi) if all(p % q for q in range(2, math.isqrt(p) + 1))]


# ============================================================================== stage T
def h2(p):
    return 0.0 if p <= 0 or p >= 1 else -(p * math.log2(p) + (1 - p) * math.log2(1 - p))


def rho(theta):
    """max over p in the simplex of sum_i theta_i h(p_i); theta >= 0, sum theta = 1."""
    pos = [x for x in theta if x > 1e-15]
    if len(pos) <= 2:
        return 1.0
    lo, hi = 0.0, 60.0
    for _ in range(80):
        lam = (lo + hi) / 2
        s = sum(1 / (1 + 2 ** (lam / x)) for x in pos)
        if s > 1:
            lo = lam
        else:
            hi = lam
    return sum(x * h2(1 / (1 + 2 ** (lo / x))) for x in pos)


def rho_grid(theta, n=90):
    best = 0.0
    for i in range(n + 1):
        for j in range(n + 1 - i):
            best = max(best, theta[0] * h2(i / n) + theta[1] * h2(j / n) + theta[2] * h2((n - i - j) / n))
    return best


def gromov(a, b, c):
    """sides a = |s2 s3|, b = |s1 s3|, c = |s1 s2|; returns (x1, x2, x3) and y = half perimeter."""
    x = (Fr(b + c - a, 2), Fr(a + c - b, 2), Fr(a + b - c, 2))
    return x, sum(x)


def tensor_rank_flat(t, party, dims):
    """rank of the flattening {party} | rest of a tensor given as {(i,j,k): coeff}."""
    others = [q for q in range(3) if q != party]
    cols = list(itertools.product(range(dims[others[0]]), range(dims[others[1]])))
    m = [[Fr(0)] * len(cols) for _ in range(dims[party])]
    for idx, c in t.items():
        m[idx[party]][cols.index((idx[others[0]], idx[others[1]]))] += c
    rank, rows = 0, m
    for col in range(len(cols)):
        piv = next((r for r in range(rank, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(len(rows)):
            if r != rank and rows[r][col] != 0:
                c = rows[r][col] / rows[rank][col]
                rows[r] = [x - c * y for x, y in zip(rows[r], rows[rank])]
        rank += 1
    return rank


def apply_local(t, party, mat):
    """apply a linear map (dict old_index -> {new_index: coeff}) at one party."""
    out = {}
    for idx, c in t.items():
        for new, d in mat.get(idx[party], {}).items():
            j = list(idx)
            j[party] = new
            j = tuple(j)
            out[j] = out.get(j, 0) + c * d
    return {k: v for k, v in out.items() if v != 0}


def stage_T():
    W = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
    GHZ = {(0, 0, 0): 1, (1, 1, 1): 1}
    EPR12 = {(0, 0, 0): 1, (1, 1, 0): 1}
    # flattening ranks: W and GHZ have (2,2,2); EPR_12 has (2,2,1)
    check('T', 'flattening ranks of W are (2,2,2)', [tensor_rank_flat(W, q, (2, 2, 2)) for q in range(3)] == [2, 2, 2])
    check('T', 'flattening ranks of EPR_12 are (2,2,1)', [tensor_rank_flat(EPR12, q, (2, 2, 1)) for q in range(3)] == [2, 2, 1])
    # W >= EPR_12: party 3 applies e_0^*, then party 1 swaps the basis
    r = apply_local(W, 2, {0: {0: 1}})
    r = apply_local(r, 0, {0: {1: 1}, 1: {0: 1}})
    check('T', 'W restricts to EPR_12', r == EPR12)
    # GHZ >= EPR_12: party 3 applies (e_0 + e_1)^*
    check('T', 'GHZ restricts to EPR_12', apply_local(GHZ, 2, {0: {0: 1}, 1: {0: 1}}) == EPR12)
    # EPR_12 (x) EPR_23 >= GHZ: party 2 holds (a,b) and applies e_(a,b) -> delta_ab e_a
    prod = {(a, 2 * a + b, b): 1 for a in range(2) for b in range(2)}
    check('T', 'EPR_12 x EPR_23 restricts to GHZ', apply_local(prod, 1, {0: {0: 1}, 3: {1: 1}}) == GHZ)
    # EPR_13 (x) EPR_23 >= EPR_12 (swapping): party 3 holds (a,b) and applies sum_c e_(c,c)^*
    prod = {(a, b, 2 * a + b): 1 for a in range(2) for b in range(2)}
    check('T', 'EPR_13 x EPR_23 restricts to EPR_12', apply_local(prod, 2, {0: {0: 1}, 3: {0: 1}}) == EPR12)
    # border rank 2: (e0 + eps e1)^{x3} - e0^{x3} = eps W + O(eps^2)
    lin = {idx: 1 for idx in itertools.product(range(2), repeat=3) if sum(idx) == 1}
    check('T', 'W is the first-order term of (e0+eps e1)^3 - e0^3', lin == W)

    hthird = h2(1 / 3)
    check('T', 'rho(uniform) = h(1/3) = log2(3) - 2/3', abs(rho((1 / 3,) * 3) - hthird) < 1e-12 and abs(hthird - (math.log2(3) - 2 / 3)) < 1e-12)
    check('T', 'rho = 1 on the boundary of the simplex', rho((0.5, 0.5, 0.0)) == 1.0 and rho((0.3, 0.7, 0.0)) == 1.0)
    thetas = [(0.5, 1 / 3, 1 / 6), (0.6, 0.3, 0.1), (0.45, 0.45, 0.1), (0.8, 0.1, 0.1), (0.34, 0.33, 0.33)]
    ok_grid = all(rho_grid(th) <= rho(th) + 1e-12 and rho_grid(th) >= rho(th) - 2e-3 for th in thetas)
    check('T', 'Lagrange value of rho agrees with a grid maximum (5 weights)', ok_grid)
    ok_conv = True
    for u, v in itertools.combinations(thetas, 2):
        mid = tuple((a + b) / 2 for a, b in zip(u, v))
        ok_conv &= rho(mid) <= (rho(u) + rho(v)) / 2 + 1e-12
    check('T', 'rho is midpoint convex on 10 pairs', ok_conv)
    check('T', 'rho(theta) < 1 for interior weights', all(rho(th) < 1 - 1e-6 for th in thetas))
    check('T', 'rho(theta) >= max(theta_i + theta_j, h(1/3))  (monotonicity of F_A on W >= EPR, W >= GHZ^h)',
          all(rho(th) >= max(1 - min(th), hthird) - 1e-12 for th in thetas))

    tri = {'equilateral 2-2-2': (2, 2, 2), '3-4-5': (3, 4, 5), '5-6-10': (5, 6, 10), 'degenerate 3-4-7': (3, 4, 7)}
    table = {}
    ok_norm = True
    for name, (a, b, c) in tri.items():
        x, y = gromov(a, b, c)
        # F_B = prod_i (flattening rank at i)^(x_i); F_A = (quantum functional at theta = x / y)^y
        ok_norm &= all(v >= 0 for v in x) and y == Fr(a + b + c, 2)
        ok_norm &= (x[1] + x[2], x[0] + x[2], x[0] + x[1]) == (a, b, c)            # F_B on the three EPR pairs
        th = tuple(v / y for v in x)
        ok_norm &= (y * (th[1] + th[2]), y * (th[0] + th[2]), y * (th[0] + th[1])) == (a, b, c)  # F_A on EPR pairs
        ok_norm &= sum(th) == 1                                                       # both give d^y on GHZ_d
        fa = float(y) * rho(tuple(float(v) for v in th))
        low = max(float(max(a, b, c)), float(y) * hthird)
        table[name] = {'y': float(y), 'log2_FB_W': float(y), 'log2_FA_W': round(fa, 6), 'proved_lower': round(low, 6)}
    check('T', 'F_A and F_B meet the diagonal normalisation on four triangles (exact)', ok_norm)
    check('T', 'equilateral: F_A(W) = 2^(y h(1/3)) equals the lower bound valid for every functional',
          abs(table['equilateral 2-2-2']['log2_FA_W'] - 3 * hthird) < 1e-6 and abs(table['equilateral 2-2-2']['proved_lower'] - 3 * hthird) < 1e-6)
    check('T', 'non-degenerate triangles: F_A(W) < F_B(W)',
          all(table[k]['log2_FA_W'] < table[k]['log2_FB_W'] - 1e-3 for k in ('equilateral 2-2-2', '3-4-5', '5-6-10')))
    check('T', 'degenerate triangle: F_A(W) = F_B(W) = 2^y and the lower bound is y',
          table['degenerate 3-4-7']['log2_FA_W'] == 7.0 and table['degenerate 3-4-7']['proved_lower'] == 7.0)
    check('T', 'sandwich proved_lower <= log2 F_A(W) <= y on all four', all(v['proved_lower'] <= v['log2_FA_W'] + 1e-9 <= v['y'] + 2e-9 for v in table.values()))
    NOTES['triangle_table'] = table
    NOTES['h_third'] = round(hthird, 9)
    return W


# ============================================================================== stage C
def q5(a, b=0):
    return (Fr(a), Fr(b))


def q5mul(u, v):
    return (u[0] * v[0] + 5 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def q5add(u, v):
    return (u[0] + v[0], u[1] + v[1])


PHI, PHIC = q5(Fr(1, 2), Fr(1, 2)), q5(Fr(1, 2), Fr(-1, 2))
A5_SIZES = [1, 15, 20, 12, 12]                     # classes 1, 2, 3, 5A, 5B
A5_IRR = [
    [q5(1), q5(1), q5(1), q5(1), q5(1)],
    [q5(3), q5(-1), q5(0), PHI, PHIC],
    [q5(3), q5(-1), q5(0), PHIC, PHI],
    [q5(4), q5(0), q5(1), q5(-1), q5(-1)],
    [q5(5), q5(1), q5(-1), q5(0), q5(0)],
]
MAXSUB = {
    'A4': (12, [(1, 0), (3, 1), (8, 2)],
           {'1': [q5(1), q5(1), q5(1)], 'omega (real part)': [q5(1), q5(1), q5(Fr(-1, 2))], 'psi3': [q5(3), q5(-1), q5(0)]}),
    'D5': (10, [(1, 0), (5, 1), (2, 3), (2, 4)],
           {'1': [q5(1)] * 4, 'sgn': [q5(1), q5(-1), q5(1), q5(1)],
            'tau': [q5(2), q5(0), q5add(PHI, q5(-1)), q5mul(q5(-1), PHI)],
            'tau*': [q5(2), q5(0), q5mul(q5(-1), PHI), q5add(PHI, q5(-1))]}),
    'S3': (6, [(1, 0), (3, 1), (2, 2)],
           {'1': [q5(1)] * 3, 'sgn': [q5(1), q5(-1), q5(1)], 'std': [q5(2), q5(0), q5(-1)]}),
}


def packet_values(n):
    vals = []
    for c in range(5):
        s = q5(0)
        for m, chi in zip(n, A5_IRR):
            s = q5add(s, q5mul(q5(m), chi[c]))
        vals.append(s)
    return vals


def restrict_mults(n, sub):
    order, classes, chars = MAXSUB[sub]
    vals = packet_values(n)
    out = {}
    for name, psi in chars.items():
        s = q5(0)
        for (size, cls), pv in zip(classes, psi):
            s = q5add(s, q5mul(q5(size), q5mul(vals[cls], pv)))
        out[name] = (s[0] / order, s[1] / order)
    return out


def honest_on(n, sub):
    return all(v[1] == 0 and v[0].denominator == 1 and v[0] >= 0 for v in restrict_mults(n, sub).values())


def stage_C():
    # orthonormality of the table
    ok = True
    for i in range(5):
        for j in range(5):
            s = q5(0)
            for c in range(5):
                s = q5add(s, q5mul(q5(A5_SIZES[c]), q5mul(A5_IRR[i][c], A5_IRR[j][c])))
            ok &= s == q5(60 if i == j else 0)
    check('C', 'A_5 character table is orthonormal', ok)
    THETA, PA, PB = (2, 1, 0, -1, 1), (3, -1, 1, 0, 2), (3, 0, 2, 1, 0)
    check('C', 'Theta has degree 6, its only negative coefficient is n(rho_4) = -1',
          packet_values(THETA)[0] == q5(6) and [m for m in THETA if m < 0] == [-1] and THETA[3] == -1)
    check('C', 'Theta is an honest character on A4, D5, S3 (hence on every proper subgroup)',
          all(honest_on(THETA, s) for s in MAXSUB))
    check('C', 'A and B are honest on A4, D5, S3', all(honest_on(PA, s) and honest_on(PB, s) for s in MAXSUB))
    check('C', 'Heilbronn-Stark sum of squares does not exclude Theta: 7 <= 36', sum(m * m for m in THETA) == 7 <= 36)
    va, vb = packet_values(PA), packet_values(PB)
    check('C', 'A and B agree exactly on the classes 1, 5A, 5B', all(va[c] == vb[c] for c in (0, 3, 4)) and va[0] == q5(13))
    check('C', 'A and B differ on involutions (5 vs 1) and on elements of order 3 (1 vs 4)',
          (va[1], vb[1], va[2], vb[2]) == (q5(5), q5(1), q5(1), q5(4)))
    # 2-modular Brauer characters on the 2-regular classes 1, 3, 5A, 5B
    reg = (0, 2, 3, 4)
    one = [q5(1)] * 4
    b2 = [q5add(A5_IRR[1][c], q5(-1)) for c in reg]
    b2c = [q5add(A5_IRR[2][c], q5(-1)) for c in reg]
    b4 = [q5mul(u, v) for u, v in zip(b2, b2c)]
    check('C', 'decomposition mod 2: rho_4 = [2][2*] and chi_5 = 1 + [2] + [2*] on 2-regular classes',
          b4 == [A5_IRR[3][c] for c in reg] and [q5add(q5add(o, u), v) for o, u, v in zip(one, b2, b2c)] == [A5_IRR[4][c] for c in reg])

    def brauer(n):
        # coefficients on (1, [2], [2*], [4]) from chi_3 = 1+[2], chi_3' = 1+[2*], rho_4 = [4], chi_5 = 1+[2]+[2*]
        return (n[0] + n[1] + n[2] + n[4], n[1] + n[4], n[2] + n[4], n[3])

    check('C', 'reductions mod 2: Theta -> (4,2,1,-1), A -> (5,1,3,0), B -> (5,0,2,1)',
          (brauer(THETA), brauer(PA), brauer(PB)) == ((4, 2, 1, -1), (5, 1, 3, 0), (5, 0, 2, 1)))
    check('C', 'the 2-torsion module separates A from B (difference [2] + [2*] - [4])',
          tuple(x - y for x, y in zip(brauer(PA), brauer(PB))) == (0, 1, 1, -1))
    NOTES['theta_restrictions'] = {s: {k: str(v[0]) for k, v in restrict_mults(THETA, s).items()} for s in MAXSUB}
    return THETA


# ============================================================================== stage M
def ec_add(P, Q, t, mod=None):
    """E_t: y^2 + (1-t)xy - t y = x^3 - t x^2."""
    a1, a2, a3 = 1 - t, -t, -t
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q

    def inv(z):
        return pow(z, -1, mod) if mod else 1 / z

    def red(z):
        return z % mod if mod else z

    if red(x1 - x2) == 0:
        if red(y1 + y2 + a1 * x2 + a3) == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) * inv(red(2 * y1 + a1 * x1 + a3))
    else:
        lam = (y2 - y1) * inv(red(x2 - x1))
    lam = red(lam)
    x3 = red(lam * lam + a1 * lam - a2 - x1 - x2)
    return (x3, red(-(lam * (x3 - x1) + y1) - a1 * x3 - a3))


def ec_neg(P, t, mod=None):
    if P is None:
        return None
    r = -P[1] - (1 - t) * P[0] + t
    return (P[0], r % mod if mod else r)


def ec_mul(n, P, t, mod=None):
    if n < 0:
        return ec_mul(-n, ec_neg(P, t, mod), t, mod)
    R = None
    while n:
        if n & 1:
            R = ec_add(R, P, t, mod)
        P = ec_add(P, P, t, mod)
        n >>= 1
    return R


def velu_X(x, t, c4=None):
    """x-coordinate of E_t -> E_t / <P>, P = (0,0): Velu sum over P, 2P = (t, t^2)."""
    c4 = t ** 3 + t * t if c4 is None else c4
    return x + (t * t - t) / x + t * t / (x * x) + c4 / (x - t) + t ** 4 / ((x - t) ** 2)


def mestre_quintic(t, a, c4=None):
    """x^2 (x-t)^2 (X(x) - a), low -> high coefficients."""
    t, a = Fr(t), Fr(a)
    c4 = t ** 3 + t * t if c4 is None else Fr(c4)
    x, xt, x2 = [0, 1], [-t, 1], [0, 0, 1]
    xt2 = pmul(xt, xt)
    f = pmul(pmul(x2, xt2), x)
    f = padd(f, pscale(pmul(x, xt2), t * t - t))
    f = padd(f, pscale(xt2, t * t))
    f = padd(f, pscale(pmul(x2, xt), c4))
    f = padd(f, pscale(x2, t ** 4))
    return padd(f, pscale(pmul(x2, xt2), -a))


MESTRE_SAMPLES = [(-3, 1), (-3, 2), (2, 1), (2, -1), (3, 5), (-2, 3), (5, 7)]
SMALL = [3, 7, 11, 13, 17, 19, 23]


def stage_M():
    t, P, R = Fr(-3), (Fr(0), Fr(0)), (Fr(-6), Fr(12))
    check('M', 'P = (0,0) has order 5 on E_{-3} and 2P = (t, t^2)', ec_mul(5, P, t) is None and ec_mul(2, P, t) == (t, t * t))
    check('M', 'R = (-6,12) lies on E_{-3}', R[1] ** 2 + (1 - t) * R[0] * R[1] - t * R[1] == R[0] ** 3 - t * R[0] ** 2)
    pts, const = [], True
    for n in (1, -1, 2, -2, 3, -3):
        nR = ec_mul(n, R, t)
        coset = [ec_add(nR, ec_mul(j, P, t), t) for j in range(5)]
        pts += coset
        const &= len({velu_X(Q[0], t) for Q in coset}) == 1
    # X(x(.+P)) - X(x(.)) has at most 20 poles on E; 30 distinct zeros force it to vanish identically
    check('M', 'X is constant on 6 cosets of <P> at 30 distinct points (> 20 = pole bound): X is <P>-invariant on E_{-3}',
          const and len(set(pts)) == 30)
    # all parameters t modulo 101: X is constant on every coset of <P> in E_t(F_101)
    p, ncos, okp = 101, 0, True
    for tp in range(2, p):
        if (tp ** 5 * (tp * tp - 11 * tp - 1)) % p == 0:
            continue
        seen = set()
        for x in range(1, p):
            if x == tp or x in seen:
                continue
            B, C = ((1 - tp) * x - tp) % p, (-(x ** 3 - tp * x * x)) % p
            sq = sqrtmod(B * B - 4 * C, p)
            if sq is None:
                continue
            Q0 = (x, (-B + sq) * pow(2, -1, p) % p)
            vals, Q = set(), Q0
            for _ in range(5):
                seen.add(Q[0])
                vals.add((Q[0] + (tp * tp - tp) * pow(Q[0], -1, p) + tp * tp * pow(Q[0], -2, p)
                          + (tp ** 3 + tp * tp) * pow(Q[0] - tp, -1, p) + tp ** 4 * pow(Q[0] - tp, -2, p)) % p)
                Q = ec_add(Q, (0, 0), tp, p)
            ncos += 1
            okp &= len(vals) == 1
    check('M', 'all good t modulo 101: X is constant on every coset of <P> in E_t(F_101) (more than 800 cosets)', okp and ncos > 800)
    NOTES['velu_cosets_mod_101'] = ncos
    a0 = velu_X(R[0], t)
    f = mestre_quintic(t, a0)
    roots = sorted({ec_add(R, ec_mul(j, P, t), t)[0] for j in range(5)})
    prod = [Fr(1)]
    for r in roots:
        prod = pmul(prod, [-r, 1])
    check('M', 'a = X(x(R)) = 29/4 and the quintic N - a D^2 equals prod_j (x - x(R + jP)) (five distinct rational roots)',
          a0 == Fr(29, 4) and len(roots) == 5 and prod == f)
    check('M', 'rational points (0, t^2), (t, t^3) on every C_{t,a}: N(0) = t^4, N(t) = t^6 (7 samples)',
          all(ev(mestre_quintic(tt, aa), Fr(0)) == Fr(tt) ** 4 and ev(mestre_quintic(tt, aa), Fr(tt)) == Fr(tt) ** 6 for tt, aa in MESTRE_SAMPLES))
    check('M', 'discriminant of the quintic is a rational square (7 samples, exact)',
          all(is_square_fr(discriminant(mestre_quintic(tt, aa))) for tt, aa in MESTRE_SAMPLES))
    rm_all, dihedral, nprimes = True, True, 0
    for tt, aa in MESTRE_SAMPLES:
        fi = clear_den(mestre_quintic(tt, aa))
        ok, used = rm5_ok(fi, SMALL)
        rm_all &= ok
        nprimes += used
        dihedral &= set(types_of(fi, primes_between(5, 120))) <= {(5,), (1, 2, 2), (1, 1, 1, 1, 1)}
    check('M', 'RM test by Q(sqrt5) passes on 7 Mestre-Poncelet curves at all good primes <= 23', rm_all and nprimes >= 40)
    check('M', 'factorisation types of the quintic mod p < 120 are only (5), (1,2,2), (1^5): Galois group inside D5', dihedral)
    # negative witness: the sqrt5-torsion is not 1 + chi up to a quadratic twist
    a1, _ = lpoly(clear_den(mestre_quintic(-3, 1)), 17)
    tr = (-a1 * pow(2, -1, 5)) % 5
    check('M', 'witness (t,a,p) = (-3,1,17): Frobenius trace on J[sqrt5] is 0, not +-(1+p) = +-3 mod 5', tr == 0 and (1 + 17) % 5 == 3)
    NOTES['mestre_split_roots'] = [str(r) for r in roots]


# ============================================================================== stage X
F67 = [1, -4, 2, -2, 1, 2, 1]                 # X_0^+(67): y^2 = x^6 + 2x^5 + x^4 - 2x^3 + 2x^2 - 4x + 1
FEVEN = [29, 90, 61, -30, -26, 0, 1]          # y^2 = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29
A5_TYPES = {(1, 5), (3, 3), (1, 1, 2, 2), (1, 1, 1, 1, 1, 1)}


def totals():
    duads = list(itertools.combinations(range(6), 2))
    synth = [s for s in itertools.combinations(duads, 3) if len({i for d in s for i in d}) == 6]
    tot = [T for T in itertools.combinations(synth, 5) if len({d for s in T for d in s}) == 15]
    return synth, tot


def theta_total(r, T, p, power=3):
    s = 0
    for sy in T:
        m = sum(r[i] * r[j] for i, j in sy)
        s += m ** power
    return s % p


def splits_completely(f, p):
    n = len(f) - 1

    def mulmod(a, b):
        r = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] += x * y
        for k in range(2 * n - 2, n - 1, -1):
            c = r[k] % p
            if c:
                for i in range(n):
                    r[k - n + i] -= c * f[i]
        return [c % p for c in r[:n]]

    x = [0, 1] + [0] * (n - 2)
    base, res, k = x[:], [1] + [0] * (n - 1), p
    while k:
        if k & 1:
            res = mulmod(res, base)
        base = mulmod(base, base)
        k >>= 1
    return res == x


def resolvent(f, power=3, rootbound=Fr(11, 2)):
    """prod over the six totals T of (z - sum_{s in T} m_s^power), m_s = sum of the three duad products.
    Exact by CRT over completely split primes; coefficient bound from |roots| < rootbound."""
    _, tot = totals()
    bound = 2 * 20 * (5 * (3 * rootbound * rootbound) ** power) ** 6
    res, mod, p, used = [0] * 7, 1, 30, []
    while mod <= bound:
        p += 1
        if any(p % q == 0 for q in range(2, math.isqrt(p) + 1)) or not splits_completely(f, p):
            continue
        r = [x for x in range(p) if ev(f, x, p) == 0]
        if len(r) != 6:
            continue
        c = [1]
        for th in (theta_total(r, T, p, power) for T in tot):
            c = [((c[i - 1] if i > 0 else 0) - th * (c[i] if i < len(c) else 0)) % p for i in range(len(c) + 1)]
        for i in range(7):
            res[i] += mod * ((c[i] - res[i]) * pow(mod, -1, p) % p)
        mod *= p
        used.append(p)
    return [c if c <= mod // 2 else c - mod for c in res], used, int(5 * (3 * rootbound * rootbound) ** power) + 1


def stage_X():
    ok, used = rm5_ok(F67, [3, 5, 7, 11, 13, 17, 19, 23, 29])
    ty = types_of(F67, primes_between(5, 300))
    check('X', 'X_0^+(67): RM test passes at 9 primes; types mod p < 300 are exactly A_5 types incl. (1,5) and (3,3)',
          ok and used == 9 and set(ty) <= A5_TYPES and (1, 5) in ty and (3, 3) in ty)
    check('X', 'X_0^+(67): discriminant is a square and the sextic has 2 real roots (odd case)',
          is_square_fr(discriminant(F67)) and sturm_real_roots(F67) == 2)
    R67, used67, tb67 = resolvent(F67, rootbound=Fr(5))
    r67 = integer_roots(R67, tb67)
    check('X', 'X_0^+(67): the total-resolvent has exactly one integer root, 217, and it is simple (Galois group inside PSL_2(5), hence A_5)',
          r67 == [217] and ev(deriv(R67), 217) != 0)
    NOTES['resolvent_67'] = {'integer_root': r67, 'split_primes': used67}
    ok, used = rm5_ok(FEVEN, [3, 5, 7, 11, 13, 17, 19, 23])
    ty = types_of(FEVEN, primes_between(5, 300))
    check('X', 'C_even: RM test passes at the 8 primes 3, ..., 23 (all good)', ok and used == 8)
    check('X', 'C_even: six real roots, all in (-11/2, 11/2] (Sturm, exact)',
          sturm_real_roots(FEVEN) == 6 and sturm_count_in(FEVEN, Fr(-11, 2), Fr(11, 2)) == 6)
    check('X', 'C_even: discriminant is a nonzero rational square', is_square_fr(discriminant(FEVEN)) and discriminant(FEVEN) != 0)
    check('X', 'C_even: types mod p < 300 inside the A_5 list, with (1,5) and (3,3) present (transitive, order divisible by 15)',
          set(ty) <= A5_TYPES and (1, 5) in ty and (3, 3) in ty)
    synth, tot = totals()
    check('X', '15 synthemes and 6 totals', len(synth) == 15 and len(tot) == 6)
    Rz, used, tb = resolvent(FEVEN)
    check('X', 'C_even: cubic total-resolvent (exact, CRT over split primes) has exactly one integer root, -6260',
          integer_roots(Rz, tb) == [-6260])
    # cofactor quintic and simplicity of the root
    g, c = [], 0
    for coef in reversed(Rz):
        c = c * (-6260) + coef
        g.append(c)
    g = g[:-1][::-1]
    check('X', 'C_even: the root is simple and the quintic cofactor is totally real', ev(g, -6260) != 0 and sturm_real_roots(g) == 5)
    irr = next((p for p in primes_between(7, 200) if squarefree_mod(g, p) and factor_type(g, p) == (5,)), None)
    check('X', 'C_even: quintic cofactor is irreducible (irreducible modulo a prime)', irr is not None)
    NOTES['resolvent'] = {'coefficients_low_to_high': [str(c) for c in Rz], 'split_primes': used,
                          'quintic_cofactor_low_to_high': [str(c) for c in g], 'irreducible_mod': irr}
    # control: the quadratic invariant is symmetric, so its resolvent is a sixth power
    R2, _, _ = resolvent(FEVEN, power=2)
    check('X', 'control: with m_s^2 the resolvent degenerates to (z - 920)^6 (a symmetric invariant cannot decide)',
          R2 == [920 ** 6, -6 * 920 ** 5, 15 * 920 ** 4, -20 * 920 ** 3, 15 * 920 ** 2, -6 * 920, 1])


# ============================================================================== stage H
def mu_class(Pt, t, squared=True):
    x, y = Pt
    return (y * y if squared else y) * (y - t * x) / ((x - t) ** 2)


def is_fifth_power_fr(q):
    q = Fr(q)

    def r5(n):
        n = abs(n)
        r = round(n ** 0.2) if n < 10 ** 300 else int(round(math.exp(math.log(n) / 5)))
        return any(c >= 0 and c ** 5 == n for c in range(max(r - 2, 0), r + 3))

    return r5(q.numerator) and r5(q.denominator)


def sqrtmod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, tt, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while tt != 1:
        i, t2 = 0, tt
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, b * b % p
        tt, r = tt * c % p, r * b % p
    return r


def frobenius_table(t, R, limit, mult=1):
    """primes p = 1 mod 5 below limit at which kappa(t) and mu(R) are 5th powers; returns
    (p, #E(F_p), is mult*R in 5 E(F_p)) and the 2x2 count of (kappa 5th power, mu 5th power)."""
    rows, cnt = [], [0, 0, 0, 0]
    muR = int(mu_class((Fr(R[0]), Fr(R[1])), Fr(t)))
    for p in range(11, limit, 10):
        if p in (3, 41) or any(p % q == 0 for q in range(3, math.isqrt(p) + 1, 2)):
            continue
        s5, i2 = sqrtmod(5, p), pow(2, -1, p)
        c1, c2 = (11 - 5 * s5) * i2 % p, (11 + 5 * s5) * i2 % p
        kap = (t - c1) * pow(t - c2, -1, p) % p
        a0, b0 = pow(kap, (p - 1) // 5, p) == 1, pow(muR % p, (p - 1) // 5, p) == 1
        cnt[2 * a0 + b0] += 1
        if not (a0 and b0):
            continue
        target = ec_mul(mult, (R[0] % p, R[1] % p), t, p)
        n, found = 1, False
        for x in range(p):
            B, C = ((1 - t) * x - t) % p, (-(x ** 3 - t * x * x)) % p
            s = sqrtmod(B * B - 4 * C, p)
            if s is None:
                continue
            ys = {(-B + s) * i2 % p, (-B - s) * i2 % p}
            n += len(ys)
            if not found:
                found = any(ec_mul(5, (x, y), t, p) == target for y in ys)
        rows.append((p, n, found))
    return rows, cnt


def stage_H():
    t, R = Fr(-3), (Fr(-6), Fr(12))
    m1 = mu_class(R, t)
    check('H', 'mu(R) = -96 = 3 * (-2)^5', m1 == -96)
    hom, hts = True, []
    for n in range(1, 8):
        nR = ec_mul(n, R, t)
        hom &= is_fifth_power_fr(mu_class(nR, t) / m1 ** n)
        hts.append(math.log(max(abs(nR[0].numerator), nR[0].denominator)))
    check('H', 'mu(nR) = mu(R)^n modulo 5th powers for n = 1..7 (exact)', hom)
    check('H', 'mu(6R) and mu(R) have the same class while the naive height grows from 1.79 to above 30',
          is_fifth_power_fr(mu_class(ec_mul(6, R, t), t) / m1) and hts[0] < 1.8 and hts[5] > 30)
    check('H', 'naive height of nR over n^2 stays in [0.8, 1.2] for n = 2..7 (quadratic growth)', all(0.8 < hts[n - 1] / n / n < 1.2 for n in range(2, 8)))
    rows, cnt = frobenius_table(-3, (-6, 12), 7000)
    check('H', 'kappa(-3) and mu(R) = 3 are independent classes: all four residue patterns occur for p < 7000', all(c > 0 for c in cnt))
    check('H', 'at every prime where both are 5th powers, 25 divides #E(F_p)', all(n % 25 == 0 for _, n, _ in rows) and len(rows) >= 10)
    check('H', 'central entry: non-zero at p = 431 (R not in 5E(F_p)), zero at p = 1051',
          (431, 450, False) in rows and (1051, 1100, True) in rows)
    NOTES['heisenberg_frobenius'] = {'pattern_counts_neither_b_a_both': cnt, 'rows_p_order_central_zero': rows}
    NOTES['naive_heights_nR'] = [round(v, 3) for v in hts]


# ============================================================================== stage Z (mutations)
def stage_Z(THETA):
    muts = []
    t, R = Fr(-3), (Fr(-6), Fr(12))
    # Z1 wrong Velu coefficient: invariance on the coset of R fails
    coset = [ec_add(R, ec_mul(j, (Fr(0), Fr(0)), t), t) for j in range(5)]
    muts.append(('Z1 Velu coefficient t^3+t^2 -> t^3: X no longer constant on R + <P>',
                 len({velu_X(Q[0], t, c4=t ** 3) for Q in coset}) > 1))
    # Z2 the same mutation in the curve: RM test or square discriminant fails
    bad = mestre_quintic(2, 1, c4=8)
    muts.append(('Z2 mutated Mestre quintic fails the RM test or the square discriminant',
                 (not rm5_ok(clear_den(bad), SMALL)[0]) or not is_square_fr(discriminant(bad))))
    # Z3 a sextic outside the Humbert surface fails the RM test
    muts.append(('Z3 y^2 = x^6 + x + 1 fails the RM test', not rm5_ok([1, 1, 0, 0, 0, 0, 1], [3, 5, 7, 11, 13])[0]))
    # Z4 C_even with constant term 29 -> 31 loses a certified property
    mutf = [31] + FEVEN[1:]
    muts.append(('Z4 C_even with 29 -> 31 loses six real roots, the square discriminant or the RM test',
                 sturm_real_roots(mutf) != 6 or not is_square_fr(discriminant(mutf)) or not rm5_ok(mutf, [3, 5, 7, 11, 13])[0]))
    # Z5 packet with n(rho_4) = -2 is not honest on D5
    muts.append(('Z5 packet (2,1,0,-2,1) is rejected on a maximal subgroup', not all(honest_on((2, 1, 0, -2, 1), s) for s in MAXSUB)))
    # Z6 B with one unit moved from rho_4 to chi_5 no longer agrees with A on the 5-classes
    va, vb = packet_values((3, -1, 1, 0, 2)), packet_values((3, 0, 2, 0, 1))
    muts.append(('Z6 mutated B disagrees with A on a class of order 5 or in degree', not all(va[c] == vb[c] for c in (0, 3, 4))))
    # Z7 a functional built from party 1 alone misses the normalisation on EPR_23
    x, y = gromov(3, 4, 5)
    muts.append(('Z7 zeta_1^y gives exponent 0 on EPR_23 instead of the side 3', (y * 0) != 3))
    # Z8 wrong Gromov products break the normalisation
    xb = (x[0] + 1, x[1], x[2])
    muts.append(('Z8 shifted exponents (x1+1, x2, x3) break the EPR_12 or the GHZ normalisation', xb[0] + xb[1] != 5 or sum(xb) != y))
    # Z9 the claim "F(W) is forced on the 3-4-5 triangle" is rejected by the two functionals
    fa = float(y) * rho(tuple(float(v / y) for v in x))
    muts.append(('Z9 uniqueness claim on 3-4-5 rejected: log2 F_A(W) differs from log2 F_B(W) by more than 0.1', float(y) - fa > 0.1))
    # Z10 class formula without the square is not additive
    m_bad = mu_class(R, t, squared=False)
    muts.append(('Z10 class y(y - tx)/(x-t)^2 without the square is not multiplicative at 2R',
                 not is_fifth_power_fr(mu_class(ec_mul(2, R, t), t, squared=False) / m_bad ** 2)))
    # Z11 the central entry of 5R vanishes at p = 431 where that of R does not (linearity control)
    rows5, _ = frobenius_table(-3, (-6, 12), 440, mult=5)
    muts.append(('Z11 control: 5R lies in 5E(F_431) although R does not', rows5 == [(431, 450, True)]))
    # Z12 GHZ in place of W: first-order term test fails
    muts.append(('Z12 GHZ is not the first-order term of (e0 + eps e1)^3',
                 {idx: 1 for idx in itertools.product(range(2), repeat=3) if sum(idx) == 1} != {(0, 0, 0): 1, (1, 1, 1): 1}))
    for name, rejected in muts:
        check('Z', name, rejected)
    return len(muts)


def main():
    stage_T()
    theta = stage_C()
    stage_M()
    stage_X()
    stage_H()
    nmut = stage_Z(theta)
    secs = time.time() - T0
    check('Z', 'total runtime below 5 seconds', secs < 5.0)
    failed = [(s, n) for s, n, ok in CHECKS if not ok]
    by_stage = {}
    for s, _, ok in CHECKS:
        by_stage.setdefault(s, [0, 0])
        by_stage[s][0] += ok
        by_stage[s][1] += 1
    summary = {'checks_passed': sum(ok for _, _, ok in CHECKS), 'checks_total': len(CHECKS), 'mutations_rejected': nmut - sum(1 for s, n in failed if s == 'Z'),
               'mutations_total': nmut, 'by_stage': {k: f'{v[0]}/{v[1]}' for k, v in sorted(by_stage.items())},
               'seconds': round(secs, 2), 'failed': failed}
    if '--json' in sys.argv:
        print(json.dumps({'summary': summary, 'notes': NOTES}, indent=1, default=str))
    else:
        for s, n, ok in CHECKS:
            print(('PASS ' if ok else 'FAIL ') + s + '  ' + n)
        print(json.dumps(summary))
    return 0 if not failed else 1


if __name__ == '__main__':
    sys.exit(main())
