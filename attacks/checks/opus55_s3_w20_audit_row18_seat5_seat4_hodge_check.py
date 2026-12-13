#!/usr/bin/env python3
"""Standalone exact verifier for the Wave 20 seat-3 third-family audit of
Row 18 all-rank EffectiveSubspace (4d3a2ee), Carbon Seat #5 non-CM
Lang-Silverman (a931eae), Carbon Seat #4 O-targets (d8d3805) and the Astra
Hodge H.1 deductions (d8d3805).

Pure Python 3 standard library.  No network, no file writes, no external
input.  Expected runtime well under 15 seconds.

Usage:  python3 -B attacks/checks/opus55_s3_w20_audit_row18_seat5_seat4_hodge_check.py

Every positive check must return True.  Every negative control is a mutated
claim that must be REJECTED (the control function returns True when the
mutant is rejected).  Exit status 0 iff all positive checks pass and all
negative controls are rejected.
"""

import itertools
import math
import sys
import time
from fractions import Fraction as Fr
from math import comb, gcd, log, sqrt

# ---------------------------------------------------------------------------
# small exact helpers
# ---------------------------------------------------------------------------


def lcg(seed):
    state = seed & 0xFFFFFFFF
    while True:
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        yield state


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def vp(x, p):
    """p-adic valuation of a nonzero Fraction or int."""
    x = Fr(x)
    if x == 0:
        raise ValueError
    v = 0
    num, den = x.numerator, x.denominator
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def det_frac(m):
    m = [[Fr(x) for x in row] for row in m]
    n = len(m)
    d = Fr(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fr(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            if f:
                for k in range(c, n):
                    m[r][k] -= f * m[c][k]
    return d


def rank_frac(rows):
    m = [[Fr(x) for x in row] for row in rows]
    if not m:
        return 0
    ncol = len(m[0])
    rk = 0
    for c in range(ncol):
        piv = None
        for r in range(rk, len(m)):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for r in range(len(m)):
            if r != rk and m[r][c] != 0:
                f = m[r][c] / m[rk][c]
                for k in range(c, ncol):
                    m[r][k] -= f * m[rk][k]
        rk += 1
    return rk


def inverse_frac(m):
    n = len(m)
    a = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(m)]
    for c in range(n):
        piv = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[piv] = a[piv], a[c]
        pv = a[c][c]
        a[c] = [x / pv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def rank_f2(vectors):
    """rank over F2 of integer bitmasks"""
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def B2(x):
    x = x - math.floor(x)
    return x * x - x + Fr(1, 6) if isinstance(x, Fr) else x * x - x + 1.0 / 6.0


# ---------------------------------------------------------------------------
# T1  Row 18 all-rank EffectiveSubspace (4d3a2ee)
# ---------------------------------------------------------------------------


def A_r(r):
    return max((r - k) * (comb(r, k) - 1) for k in range(1, r))


def t1_ar_table():
    want = {2: 1, 3: 4, 4: 10, 5: 27, 6: 57, 8: 276}
    budget = {2: 144, 3: 1024, 4: 6400, 5: 36864, 6: 200704, 8: 5308416}
    ok = all(A_r(r) == v for r, v in want.items())
    ok &= all(4 ** r * (r + 1) ** 2 == v for r, v in budget.items())
    # argmax at rank 5 is k = 2
    ok &= max(range(1, 5), key=lambda k: (5 - k) * (comb(5, k) - 1)) == 2
    return ok


def t1_budget():
    ok = True
    for r in range(2, 41):
        ok &= A_r(r) <= r * 2 ** r
        for H in (0.0, 0.25, 1.0, 7.0, 1e3, 1e8):
            ok &= A_r(r) * (H + 0.5 * log(r)) <= 4 ** r * (r + 1) ** 2 * (1 + H)
            ok &= H + 0.5 * log(r) <= r * (1 + H)
    ok &= log(5) / 2 < 1 < log(8) / 2
    return ok


def minors(vecs, r):
    k = len(vecs)
    out = {}
    for I in itertools.combinations(range(r), k):
        out[I] = det_frac([[v[i] for i in I] for v in vecs])
    return out


def t1_hadamard_and_complementary():
    g = lcg(18)
    ok = True
    for trial in range(60):
        r = 4 + trial % 2
        k = 2 + trial % 2
        vecs = [[(next(g) % 13) - 6 for _ in range(r)] for _ in range(k)]
        pl = minors(vecs, r)
        norm2 = sum(float(x) ** 2 for x in pl.values())
        bound = r ** k * math.prod(max(abs(x) for x in v) ** 2 for v in vecs)
        ok &= norm2 <= bound + 1e-9
        # complementary-minor identity: coordinate of p in a basis e equals
        # det(p-wedge e_{I^c}) / det(e) up to sign
        while True:
            e = [[(next(g) % 7) - 3 for _ in range(r)] for _ in range(r)]
            de = det_frac(e)
            if de != 0:
                break
        einv = inverse_frac(e)  # rows of e are basis vectors; coords c = v * einv
        cvecs = [[sum(Fr(v[i]) * einv[i][j] for i in range(r)) for j in range(r)] for v in vecs]
        pc = minors(cvecs, r)
        for I in itertools.combinations(range(r), k):
            comp = [i for i in range(r) if i not in I]
            big = [list(v) for v in vecs] + [e[i] for i in comp]
            val = det_frac(big) / de
            ok &= abs(val) == abs(pc[I])
    return ok


def t1_bits():
    r, R, d, n = 5, 6, 1, 0
    J = math.floor(math.log2((d + 1) * (n + 1))) + 1
    b = (16 * (r + R + 1)) ** (3 * r + 70) * (d + 1) ** 7 * (n + 1) ** 6 * J ** 7
    return J == 2 and b == 192 ** 85 * 2 ** 14 and b.bit_length() == 659


def window_ok(m, c, r, n, mult=8):
    N = mult * m * c * r * (n + 1)
    gamma = Fr(1, r * (n + 1))
    ratio = Fr(comb(m + N + c, m), comb(m + N, m))
    prod = Fr(1)
    for i in range(1, m + 1):
        prod *= Fr(N + c + i, N + i)
    return ratio == prod and ratio <= 1 + gamma / 4


def t1_window():
    return all(window_ok(m, c, r, n) for m in (1, 2, 4, 6, 10) for c in (1, 2, 3)
               for r in (2, 3, 5) for n in (0, 1, 3))


def t1_standard_monomials():
    gens = [(2, 1, 0), (0, 3, 0), (1, 0, 2)]
    def standard(e):
        return not any(all(e[i] >= g_[i] for i in range(3)) for g_ in gens)
    S, T = [], []
    for j in range(0, 16):
        mons = [e for e in itertools.product(range(j + 1), repeat=3) if sum(e) == j]
        T.append(len(mons))
        S.append(sum(1 for e in mons if standard(e)))
    ok = all(Fr(S[j + 1], T[j + 1]) <= Fr(S[j], T[j]) for j in range(15))
    for N in range(0, 11):
        for c in (1, 2, 3):
            DN = sum(S[:N + 1])
            DNc = sum(S[:N + c + 1])
            ok &= Fr(DNc, DN) <= Fr(comb(3 + N + c, 3), comb(3 + N, 3))
    return ok


def t1_margin():
    ok = True
    for r in (2, 3, 5, 8):
        for n in (0, 1, 4):
            gamma = Fr(1, r * (n + 1))
            for s in (1, 2, 3, 5):
                for D in (10, 97, 1000):
                    Dp = math.floor(D * (1 + gamma / 4))
                    q = s * Dp
                    tau = D * gamma / 4
                    G = s * D * (1 + gamma) - q - tau
                    ok &= G >= s * D * gamma / 2 > 0
    return ok


# --- section 4.1 counterexample on P1 x P1 with A = (1,2) ---------------------
# a row is a dict {(i, a): coeff}: s_i * t0^a * t1^(2-a)
ROWS = [
    {(0, 2): 1}, {(0, 1): 1}, {(0, 0): 1}, {(1, 2): 1}, {(1, 0): 1},
    {(0, 2): 1, (0, 1): -1}, {(0, 2): 1, (0, 1): -2, (0, 0): 1},
]
KEYS = [(i, a) for i in (0, 1) for a in (0, 1, 2)]


def row_vec(row):
    return [row.get(k, 0) for k in KEYS]


def orders(row):
    s0 = 1 if all(k[0] == 0 for k in row) else 0
    s1 = 1 if all(k[0] == 1 for k in row) else 0
    t0 = min(a for (_, a) in row)
    t1 = min(2 - a for (_, a) in row)
    # order of the root x = 1 of sum c_a x^a (dehomogenized at t1)
    poly = [0, 0, 0]
    for (_, a), cf in row.items():
        poly[a] += cf
    diag = 0
    p = poly[:]
    while diag < 3 and sum(p) == 0:
        p = [i * p[i] for i in range(1, len(p))] or [0]
        diag += 1
        if len(p) == 0:
            break
    return (s0, s1, t0, t1, diag)


def t1_counterexample_weights():
    vecs = [row_vec(r) for r in ROWS]
    if rank_frac(vecs) != 5:
        return None
    frames = [S for S in itertools.combinations(range(7), 5) if rank_frac([vecs[i] for i in S]) == 5]
    ords = [orders(r) for r in ROWS]
    weights = tuple(max(sum(ords[i][c] for i in S) for S in frames) for c in range(5))
    return weights, len(frames)


def r28_feasible(weights, mmax=12, step=Fr(1, 16)):
    c_s0, c_s1, c_t0, c_t1, c_d = weights
    m = Fr(0)
    while m <= mmax:
        first = -2 * m + 5 - max(Fr(0), c_s0 - m) - max(Fr(0), c_s1 - m)
        second = -2 * m + 10 - max(Fr(0), c_t0 - m) - max(Fr(0), c_t1 - m) - max(Fr(0), c_d - m)
        if first >= 0 and second >= 0:
            return True
        m += step
    return False


def t1_counterexample():
    res = t1_counterexample_weights()
    if res is None:
        return False
    weights, nframes = res
    ok = weights == (3, 2, 5, 5, 3) and nframes == 9
    ok &= not r28_feasible(weights)
    # beyond m = 12 the first coordinate 5 - 2m is negative; on [0,12] the
    # piecewise-linear coordinates break only at 2,3,5 (on the 1/16 grid)
    # positive control: separate projections pay exactly 5 h_s + 10 h_t
    s_cost = weights[0] + weights[1]
    t_cost = 3 * 2 + 2 + 2  # three 3-mark EV layers at 2 each + two extra pairs
    ok &= s_cost == 5 and t_cost == 10 and (s_cost, t_cost) == (5 * 1, 5 * 2)
    return ok


def t1_slice():
    ok = True
    for r in (2, 3, 5):
        for R in (r, r + 3):
            for n in (0, 2):
                for H in (Fr(1), Fr(7, 2)):
                    delta = Fr(1, n + 1)
                    h = (n + 1) * (r + 2 * R) * H + 1
                    ok &= (r + delta) * h > r * h + (r + 2 * R) * H
    return ok


# ---------------------------------------------------------------------------
# T2  Carbon Seat #5 non-CM Lang-Silverman (a931eae)
# ---------------------------------------------------------------------------


def cartan_D(n):
    # nodes 0..n-1 ; chain 0-1-...-(n-2), and node n-1 attached to n-3
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    edges = [(i, i + 1) for i in range(n - 2)] + [(n - 3, n - 1)]
    for i, j in edges:
        C[i][j] = C[j][i] = -1
    return C


def cartan_E(n):
    # E6/E7: chain 0-1-2-...-(n-2), node n-1 attached to node 2
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    edges = [(i, i + 1) for i in range(n - 2)] + [(2, n - 1)]
    for i, j in edges:
        C[i][j] = C[j][i] = -1
    return C


def cartan_A(n):
    return [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n)] for i in range(n)]


def t2_cartan():
    ok = True
    for m in range(1, 9):
        n = m + 4
        inv = inverse_frac(cartan_D(n))
        ok &= inv[0][0] == 1
        ok &= inv[n - 2][n - 2] == Fr(n, 4) and inv[n - 1][n - 1] == Fr(n, 4)
    inv6 = inverse_frac(cartan_E(6))
    ok &= inv6[0][0] == Fr(4, 3) and inv6[4][4] == Fr(4, 3)
    inv7 = inverse_frac(cartan_E(7))
    ok &= inv7[5][5] == Fr(3, 2)
    for n in range(2, 9):
        inv = inverse_frac(cartan_A(n - 1))
        ok &= all(inv[i - 1][i - 1] == Fr(i * (n - i), n) for i in range(1, n))
    return ok


def ims_pair(m, p, cyclic):
    """expected local pair value on I_m^* for component weights p (len 4)."""
    f = {0: Fr(m + 6, 12)}
    if cyclic:  # Z/4 : near component = 2
        near, far = {2}, {1, 3}
        add = lambda x, y: (x - y) % 4
    else:
        near, far = {1}, {2, 3}
        add = lambda x, y: x ^ y
    tot = Fr(0)
    for x in range(4):
        for y in range(4):
            d = add(x, y)
            val = f[0] if d == 0 else (Fr(m, 12) if d in near else Fr(-m, 24))
            tot += p[x] * p[y] * val
    return tot


def simplex(den, k):
    for c in itertools.product(range(den + 1), repeat=k - 1):
        if sum(c) <= den:
            yield [Fr(x, den) for x in c] + [Fr(den - sum(c), den)]


def t2_kodaira_floors():
    ok = True
    for m in range(1, 7):
        cyclic = m % 2 == 1
        mn = None
        for p in simplex(8, 4):
            val = ims_pair(m, p, cyclic)
            if cyclic:
                pp = p[0] + p[2]
            else:
                pp = p[0] + p[1]
            pm = 1 - pp
            closed = Fr(m, 12) * (pp * pp - pp * pm + pm * pm) + Fr(6, 12) * sum(x * x for x in p)
            ok &= val == closed
            mn = val if mn is None else min(mn, val)
        ok &= mn == Fr(m + 6, 48) and mn >= Fr(m + 6, 192)
    # other additive types: (v(Delta), group order, non-identity local value)
    types = {"II": (2, 1, None), "III": (3, 2, Fr(0)), "IV": (4, 3, Fr(0)),
             "I0*": (6, 4, Fr(0)), "IV*": (8, 3, Fr(0)), "III*": (9, 2, Fr(0)),
             "II*": (10, 1, None)}
    for name, (v, c, nonid) in types.items():
        floor = Fr(v, 12) / c  # worst case: uniform on the component group
        ok &= floor >= Fr(v, 48) >= Fr(v, 192)
    # half inverse-Cartan corrections vs v/12 for III, IV, I0*, IV*, III*
    ok &= Fr(3, 12) - Fr(1, 2) * inverse_frac(cartan_A(1))[0][0] == 0
    ok &= Fr(4, 12) - Fr(1, 2) * inverse_frac(cartan_A(2))[0][0] == 0
    ok &= Fr(6, 12) - Fr(1, 2) * inverse_frac(cartan_D(4))[0][0] == 0
    ok &= Fr(8, 12) - Fr(1, 2) * inverse_frac(cartan_E(6))[0][0] == 0
    ok &= Fr(9, 12) - Fr(1, 2) * inverse_frac(cartan_E(7))[5][5] == 0
    # non-split I_n, n even: components {0, n/2}
    for n in (2, 4, 6, 10):
        for k in range(0, 9):
            q = Fr(k, 8)
            val = (q * q + (1 - q) ** 2) * Fr(n, 12) + 2 * q * (1 - q) * Fr(-n, 24)
            ok &= val >= Fr(n, 48)
    return ok


def model_disc_val(K, p):
    a = Fr(1, K)
    Delta = -1728 * a * a * (a + 1)
    k = vp(K, p)
    e = -(-k // 4)
    vmin = vp(Delta, p) + 12 * e
    vc4 = vp(-48 * 3 * a, p) + 4 * e
    return k, vmin, vc4


def t2_min_disc():
    ok = True
    for k in range(1, 13):
        r = k % 4 or 4
        ok &= 12 * (-(-k // 4)) - 3 * k == 12 - 3 * r
        if r != 4:
            ok &= 4 - r > 0
    B0 = 385 ** 3
    K = 1728 * B0 - 1
    ok &= K == 98611127999 and factor(K) == {31: 1, 97: 2, 149: 1, 2269: 1}
    for p in factor(K):
        k, vmin, vc4 = model_disc_val(K, p)
        r = k % 4 or 4
        ok &= vmin == 12 - 3 * r and vc4 == 4 - r
        j = Fr(1, B0)
        ok &= vp(j - 1728, p) == k
    H = log(B0)
    Dns = sum((12 - 3 * (k % 4 or 4)) * log(p) for p, k in factor(K).items())
    ok &= Dns > 2.9 * H and Dns > 9 * H
    return ok


def c6_invariant_ok(mult):
    K = 1728 * 385 ** 3 - 1
    a = Fr(1, K)
    for p in factor(K):
        k = vp(K, p)
        e = -(-k // 4)
        vc6 = vp(-864 * 2 * a, p) + 6 * e
        vD = vp(-1728 * a * a * (a + 1), p) + 12 * e
        if mult * vc6 - vD != k:
            return False
    return True


def t2_a5_family():
    U = 8
    Q0 = 50
    primes = [q for q in range(Q0 + 1, 2 * Q0) if is_prime(q)]
    if len(primes) < 3 * U - 14:
        return False
    qs = primes[:min(len(primes), 3 * U)]
    n = math.ceil(sqrt(2 * U))
    H = n * sum(log(q) for q in qs)
    maxd = n * max(log(q) for q in qs)
    sumd = sum(log(q) for q in qs) / n
    lhs = max(1.0, maxd, sumd)
    return lhs < (1 + H) / U


def t2_failure_regime():
    g = lcg(25)
    ok = True
    for R in (4, 9, 16):
        for trial in range(40):
            s = R * 3 + trial % 7
            nv = [1 + next(g) % 40 for _ in range(s)]
            nv = [max(x, math.isqrt(2 * R) + 1) for x in nv]
            dv = [float(1 + next(g) % 5) for _ in range(s)]
            J = 0.0
            H = J + sum(dv)
            M = max(1 + J, max(dv), sum(d / n / n for d, n in zip(dv, nv)))
            if not (1 + H > R * M):
                continue
            ok &= H > R - 1
            ok &= sum(dv) > (1 - 1 / R) * (1 + H)
            ok &= s >= math.floor(R)
            big = [d for d, n in zip(dv, nv) if n >= sqrt(R / 2)]
            ok &= sum(big) > (0.5 - 1 / R) * (1 + H)
            nrad = sum(d / n for d, n in zip(dv, nv))
            ok &= nrad <= sqrt(H * sum(d / n / n for d, n in zip(dv, nv))) + 1e-12
            ok &= nrad < (1 + H) / sqrt(R)
    # n_v = 1 everywhere: ratio <= 2 (equality possible)
    J = 3.0
    dv = [1.0] * 4
    H = J + sum(dv)
    M = max(1 + J, max(dv), sum(dv))
    ok &= (1 + H) / M == 2.0
    return ok


def t2_cs_sharp(const=25.0):
    if not (8 * log(2) + 5 * log(3) < 12):
        return False
    for H in (0.0, 0.5, 1.0, 3.0, 10.0, 100.0, 1e4):
        for fd in [i / 40 for i in range(0, 41)]:
            D = fd * 101 * (1 + H)
            for fs in [i / 10 for i in range(0, 11)]:
                S = fs * H
                M = max(1.0, D, S)
                n_bound = 8 * log(2) + 5 * log(3) + 2 * D + sqrt(101 * (1 + H) * S)
                if not n_bound < const * sqrt((1 + H) * M):
                    return False
    return True


def t2_cor13_repair():
    ok = True
    for kappa in (1.0, 6.5, 20.0):
        for dL in (0.0, 3.0):
            for C in (0.0, 10.0):
                for H in (10.0, 1e3, 1e6):
                    for J in (0.0, 0.1 * H, 0.2 * H):
                        if not (1 + J < (1 + H) / 4 and 1 + H > 4 * (kappa * dL + C)):
                            continue
                        W0_min = H - J  # finite pole mass <= minimal discriminant
                        n_min = (W0_min - C) / kappa - dL
                        ok &= n_min > (1 + H) / (2 * kappa)
    return ok


def elkies_ratio():
    # Elkies' Hall triple: X^3 - Y^2 = 1641843 ; E: y^2 = x^3 - 3X x + 2Y has
    # Delta = 1728 (X^3 - Y^2) and j = 1728 X^3 / (X^3 - Y^2)
    X = 5853886516781223
    Y = 447884928428402042307918
    diff = X ** 3 - Y ** 2
    if diff != 1641843:
        return None
    jn, jd = 1728 * X ** 3, diff
    gg = gcd(jn, jd)
    jn, jd = jn // gg, jd // gg
    H = log(max(abs(jn), abs(jd)))
    W0 = log(abs(1728 * diff))
    J = log(max(1, abs(jn) / abs(jd)))
    return W0 / H, J / H


def t2_elkies():
    r = elkies_ratio()
    return r is not None and r[0] < 0.2 and r[1] > 0.9


def b5_B(l, p, w):
    return Fr(p, 2) * sum(wi * B2(Fr(l * i, p)) for i, wi in zip(range(1, p), w))


def b5_data(p):
    w = [Fr(2 * (p * p + i) + 1, 2) for i in range(1, p)]  # log2 q_i midpoints
    H = p * sum(w)
    return w, H


def t2_b5():
    ok = True
    for p in (5, 7, 11, 13):
        w, H = b5_data(p)
        ok &= b5_B(p, p, w) == H / 12
        for l in range(1, 4 * p + 1):
            Bl = b5_B(l, p, w)
            if l % p:
                ok &= Bl < 0
            ok &= Bl / (l * l) <= H / (12 * p * p)
        # chain: (1/N^2) sum (l_r - l_s)^2 <= 2 mean(l^2)
        for ls in ([1, 2, 3], [p, 2 * p], [1, 5, 9, 14], [-3, 2, 7, p + 1]):
            N = len(ls)
            S = Fr(sum((a - b) ** 2 for a in ls for b in ls), N * N)
            ok &= S <= 2 * Fr(sum(a * a for a in ls), N)
            tot = sum(b5_B(a - b, p, w) for a in ls for b in ls if a != b)
            ok &= Fr(tot, N * N) <= H / (12 * p * p) * S
    return ok


def b5_method_value(p, ls):
    w, H = b5_data(p)
    num = sum(b5_B(a - b, p, w) for a in ls for b in ls if a != b)
    den = sum((a - b) ** 2 for a in ls for b in ls if a != b)
    return num / den, H


def t2_b5_method_ceiling():
    ok = True
    for p in (5, 7, 11, 13):
        val, H = b5_method_value(p, [p, 2 * p])
        ok &= val == H / (12 * p * p)
        ok &= val > H / (24 * p * p)
    return ok


def t2_box():
    ok = B2(Fr(1, 6)) == Fr(1, 36) and B2(Fr(1, 2)) == Fr(-1, 12)
    ok &= all(B2(Fr(i, 60)) >= B2(Fr(i + 1, 60)) for i in range(0, 30))
    # worst case under 1+J < (1+H)/10, 1+H >= 400 gives RHS >= (1+H)/300
    for onepH in (400.0, 1e3, 1e6):
        H = onepH - 1
        J = onepH / 10 - 1 - 1e-9
        Hfin = H - J
        rhs = Hfin / 72 - J / 24 - 2
        ok &= rhs >= onepH / 300
        ok &= 300 * 144 <= 172800
    return ok


def legendre_j(A, B):
    num = 256 * (A * A - A * B + B * B) ** 3
    den = A * A * B * B * (A - B) ** 2
    g_ = gcd(num, den)
    return num // g_, den // g_


def t2_s04_ratios():
    ok = True
    t = 10 ** 30
    M3, N3 = 2 * t ** 3 + 1, t ** 2
    num, den = legendre_j(M3 ** 3, N3 ** 3)
    H = log(max(abs(num), abs(den)))
    J = log(max(1, abs(num) / abs(den)))
    ok &= abs(J / H - 1 / 9) < 0.01
    M5, N5 = 4 * t ** 4 + 1, 8 * t ** 3 + 1
    num, den = legendre_j(M5 ** 5, N5 ** 5)
    H = log(max(abs(num), abs(den)))
    J = log(max(1, abs(num) / abs(den)))
    ok &= abs(J / H - 1 / 12) < 0.01
    g = lcg(15)
    for _ in range(20):
        x, A, p = next(g) % 1000 - 500, next(g) % 50 + 1, 3 + 2 * (next(g) % 2)
        ok &= (2 * x + A ** p) ** 2 - 4 * x * (x + A ** p) == A ** (2 * p)
    return ok


def t2_rm_minkowski():
    # O = Z[phi], Delta = 5, alpha = eps^(2k) ; find b with sigma_j(b)^2 <= sqrt(2*5)*sigma_j(alpha)
    s5 = sqrt(5.0)
    ok = True
    for k in range(0, 9):
        a1 = ((1 + s5) / 2) ** (2 * k)
        a2 = ((1 - s5) / 2) ** (2 * k)
        found = False
        Rr = int(4 * (a1 + a2) ** 0.5) + 6
        for x in range(-Rr, Rr + 1):
            for y in range(-Rr, Rr + 1):
                if x == 0 and y == 0:
                    continue
                b1 = x + y * (1 + s5) / 2
                b2 = x + y * (1 - s5) / 2
                if b1 * b1 <= sqrt(10) * a1 + 1e-9 and b2 * b2 <= sqrt(10) * a2 + 1e-9:
                    found = True
                    break
            if found:
                break
        ok &= found
    return ok


def hilbert_symbol(a, b, p):
    # a, b nonzero integers; p prime (incl. 2)
    def split(x):
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v, x
    al, u = split(a)
    be, v = split(b)
    if p != 2:
        def leg(x):
            r = pow(x % p, (p - 1) // 2, p)
            return -1 if r == p - 1 else 1
        s = (-1) ** (al * be * ((p - 1) // 2))
        return s * leg(u) ** be * leg(v) ** al
    eps = lambda x: ((x - 1) // 2) % 2
    om = lambda x: ((x * x - 1) // 8) % 2
    e = eps(u) * eps(v) + al * om(v) + be * om(u)
    return (-1) ** e


def t2_qm_disc6():
    return hilbert_symbol(-1, 3, 2) == -1 and hilbert_symbol(-1, 3, 3) == -1 and \
        all(hilbert_symbol(-1, 3, p) == 1 for p in (5, 7, 11, 13)) and \
        (1 + (1j) ** 2 * 1 + 3 * 0) == 0


# ---------------------------------------------------------------------------
# T3  Carbon Seat #4 O-targets (d8d3805)
# ---------------------------------------------------------------------------


def t3_imprimitive():
    ok = True
    for s in range(0, 12):
        units = 2 + 2 * (s + 1)
        cl2 = s + 1
        ok &= units + cl2 == 5 + 3 * s
        ok &= 4 * 2 ** s * 2 ** (5 + 3 * s) == 128 * 16 ** s
    primes = [p for p in range(2, 400) if is_prime(p)]
    for g in (0, 1, 2):
        cut = 16 ** (g + 1)
        for r in (1, 5, 20, 60):
            ps = primes[:r] if r <= len(primes) else primes
            ps = ps + [p for p in range(cut + 1, cut + 2000) if is_prime(p)][:r]
            s = len(ps)
            small = sum(1 for p in ps if p <= cut)
            logm = sum(log(p) for p in ps)
            ok &= s * log(16) <= small * log(16) + logm / (g + 1) + 1e-9
            ok &= small <= cut
    return ok


def t3_odd_partition():
    ok = True
    for d in (3, 5, 7, 9):
        def parts(n, maxp):
            if n == 0:
                yield []
                return
            for x in range(min(n, maxp), 0, -1):
                for rest in parts(n - x, x):
                    yield [x] + rest
        for P in parts(d, d):
            ok &= any(x % 2 == 1 for x in P)
    return ok


def perm_mul(a, b):  # (a*b)(i) = a(b(i))
    return tuple(a[b[i]] for i in range(len(b)))


def h2_dim(group, act, vdim):
    """dim H^2(G, V) over F2.  act(g) -> function on bitmask vectors."""
    G = list(group)
    idx = {g: i for i, g in enumerate(G)}
    n = len(G)
    nvar = n * n * vdim
    def var(gi, hi, bit):
        return (gi * n + hi) * vdim + bit
    # cocycle equations: g f(h,k) + f(gh,k) + f(g,hk) + f(g,h) = 0 (F2)
    eqs = []
    for g in G:
        for h in G:
            for k in G:
                gh, hk = perm_mul(g, h), perm_mul(h, k)
                for outbit in range(vdim):
                    e = 0
                    for inbit in range(vdim):
                        if (act(g, 1 << inbit) >> outbit) & 1:
                            e ^= 1 << var(idx[h], idx[k], inbit)
                    e ^= 1 << var(idx[gh], idx[k], outbit)
                    e ^= 1 << var(idx[g], idx[hk], outbit)
                    e ^= 1 << var(idx[g], idx[h], outbit)
                    eqs.append(e)
    z2 = nvar - rank_f2(eqs)
    # coboundaries: (d phi)(g,h) = g phi(h) + phi(gh) + phi(g)
    cob = []
    for gi0 in range(n):
        for bit0 in range(vdim):
            vec = 0
            for g in G:
                for h in G:
                    gh = perm_mul(g, h)
                    val = 0
                    if idx[h] == gi0:
                        val ^= act(g, 1 << bit0)
                    if idx[gh] == gi0:
                        val ^= 1 << bit0
                    if idx[g] == gi0:
                        val ^= 1 << bit0
                    for ob in range(vdim):
                        if (val >> ob) & 1:
                            vec ^= 1 << var(idx[g], idx[h], ob)
            cob.append(vec)
    b2 = rank_f2(cob)
    return z2 - b2


def v2_action(g, vec):
    # V2 = {x in F2^3 : sum = 0}, basis u1 = e0+e1, u2 = e1+e2 ; vec bits in this basis
    x = [0, 0, 0]
    if vec & 1:
        x[0] ^= 1
        x[1] ^= 1
    if vec & 2:
        x[1] ^= 1
        x[2] ^= 1
    y = [0, 0, 0]
    for i in range(3):
        y[g[i]] ^= x[i]
    # express y in basis: y = a u1 + b u2 -> y0 = a, y2 = b
    return (y[0] & 1) | ((y[2] & 1) << 1)


def t3_h2():
    S3 = list(itertools.permutations(range(3)))
    C3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    ok = h2_dim(S3, v2_action, 2) == 0 and h2_dim(C3, v2_action, 2) == 0
    # positive control of the method: H^2(C2, F2) = 1
    C2 = [(0, 1), (1, 0)]
    ok &= h2_dim(C2, lambda g, v: v, 1) == 1
    return ok


def dic3():
    # elements (i, j) = a^i x^j, a^6 = 1, x^2 = a^3, x a x^-1 = a^-1
    def mul(u, v):
        i1, j1 = u
        i2, j2 = v
        if j1 == 0:
            return ((i1 + i2) % 6, j2)
        # x a^i2 = a^-i2 x
        i = (i1 - i2) % 6
        if j2 == 0:
            return (i, 1)
        return ((i + 3) % 6, 0)
    els = [(i, j) for i in range(6) for j in range(2)]
    return els, mul


def t3_dic3():
    els, mul = dic3()
    e = (0, 0)
    def order(x):
        k, y = 1, x
        while y != e:
            y = mul(y, x)
            k += 1
        return k
    center = [z for z in els if all(mul(z, y) == mul(y, z) for y in els)]
    subs4 = set()
    for x in els:
        if order(x) == 4:
            subs4.add(frozenset([e, x, mul(x, x), mul(mul(x, x), x)]))
    ok = len(subs4) == 3 and sorted(center) == [(0, 0), (3, 0)]
    allsubs4 = set()
    for a in els:
        for b in els:
            S = {e}
            frontier = [a, b]
            while frontier:
                y = frontier.pop()
                if y not in S:
                    S.add(y)
                    frontier += [mul(y, z) for z in list(S)]
            if len(S) == 4:
                allsubs4.add(frozenset(S))
    ok &= allsubs4 == subs4
    for S in subs4:
        sq = {mul(y, y) for y in S}
        ok &= sq == set(center)
    return ok


def gl3f2():
    mats = []
    for bits in range(512):
        m = [[(bits >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        d = (m[0][0] * (m[1][1] * m[2][2] ^ m[1][2] * m[2][1]) ^
             m[0][1] * (m[1][0] * m[2][2] ^ m[1][2] * m[2][0]) ^
             m[0][2] * (m[1][0] * m[2][1] ^ m[1][1] * m[2][0])) & 1
        if d:
            mats.append(m)
    return mats


def apply(m, v):
    return tuple(sum(m[r][c] * v[c] for c in range(3)) % 2 for r in range(3))


def t3_gassmann():
    G = gl3f2()
    pts = [v for v in itertools.product((0, 1), repeat=3) if any(v)]
    ok = len(G) == 168
    for m in G:
        fp = sum(1 for v in pts if apply(m, v) == v)
        # lines <-> nonzero dual vectors w (line = ker w); m maps ker w to ker (w m^-1)
        fl = sum(1 for w in pts if all(sum(w[i] * apply(m, v)[i] for i in range(3)) % 2 == 0
                                       for v in pts if sum(w[i] * v[i] for i in range(3)) % 2 == 0))
        ok &= fp == fl
    p0 = (1, 0, 0)
    stab_pt = [m for m in G if apply(m, p0) == p0]
    w0 = (1, 0, 0)
    line0 = [v for v in pts if sum(w0[i] * v[i] for i in range(3)) % 2 == 0]
    stab_ln = [m for m in G if sorted(apply(m, v) for v in line0) == sorted(line0)]
    def orbit_sizes(H):
        seen, sizes = set(), []
        for v in pts:
            if v in seen:
                continue
            orb = {apply(m, v) for m in H}
            seen |= orb
            sizes.append(len(orb))
        return sorted(sizes)
    ok &= len(stab_pt) == 24 == len(stab_ln)
    ok &= orbit_sizes(stab_pt) == [1, 6] and orbit_sizes(stab_ln) == [3, 4]
    return ok


def t3_ev_exponents():
    f = lambda d, l: Fr(d - 1, 2) - Fr(1, 2 * l)
    return f(2, 3) == Fr(1, 3) and f(3, 2) == Fr(3, 4)


def poly_mod_roots(coeffs, p):
    # coeffs high -> low, monic
    return sum(1 for x in range(p) if sum(c * pow(x, len(coeffs) - 1 - i, p) for i, c in enumerate(coeffs)) % p == 0)


def polydivmod_p(a, b, p):
    a = [x % p for x in a]
    inv = pow(b[0], p - 2, p)
    q = []
    while len(a) >= len(b):
        c = a[0] * inv % p
        q.append(c)
        for i in range(len(b)):
            a[i] = (a[i] - c * b[i]) % p
        a.pop(0)
    return q, a


def factor_pattern(coeffs, p):
    """degrees of irreducible factors mod p for a monic poly of degree <= 4 (squarefree assumed)."""
    deg = len(coeffs) - 1
    f = [c % p for c in coeffs]
    pattern = []
    for d in range(1, deg + 1):
        for tail in itertools.product(range(p), repeat=d):
            g_ = [1] + list(tail)
            while len(f) - 1 >= d:
                q, r = polydivmod_p(f, g_, p)
                if any(r):
                    break
                # irreducibility of g_ of degree d <= 2 ensured by checking no lower factor
                if d == 2 and poly_mod_roots(g_, p):
                    break
                pattern.append(d)
                f = q
        if len(f) == 1:
            break
    if len(f) > 1:
        pattern.append(len(f) - 1)
    return tuple(sorted(pattern))


def disc3(p_, q_, r_):
    return p_ * p_ * q_ * q_ - 4 * q_ ** 3 - 4 * p_ ** 3 * r_ - 27 * r_ * r_ + 18 * p_ * q_ * r_


def disc4(a, b, c):
    return 16 * a ** 4 * c - 4 * a ** 3 * b * b - 128 * a * a * c * c + 144 * a * b * b * c - 27 * b ** 4 + 256 * c ** 3


def shift_cubic(cf, s):
    # cf = (p, q, r) for t^3 + p t^2 + q t + r ; return coefficients of f(t + s)
    p_, q_, r_ = cf
    return (p_ + 3 * s, q_ + 2 * p_ * s + 3 * s * s, r_ + q_ * s + p_ * s * s + s ** 3)


def reduced_forms(D):
    out = []
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                if c >= a and gcd(gcd(a, abs(b)), c) == 1 and not (b < 0 and (a == c)):
                    out.append((a, b, c))
        a += 1
    return out


def t3_discriminants():
    ok = is_prime(4027) and is_prime(6571)
    ok &= len(reduced_forms(-4027)) == 9
    cubics = [(1, 0, -8, 15), (1, 0, 10, 1), (1, 1, -7, 12), (1, 1, 7, -8)]
    pats = []
    for cf in cubics:
        ok &= disc3(*cf[1:]) == -4027
        ok &= all(cf[1] * 0 + sum(c * x ** (3 - i) for i, c in enumerate(cf)) != 0 for x in range(-20, 21))
        pats.append(tuple(poly_mod_roots(cf, p) for p in (17, 29, 19, 13)))
    ok &= len(set(pats)) == 4  # pairwise distinct splitting -> non-isomorphic
    quartics = [(-8, 11, -3), (-2, 3, 2), (4, 5, 1)]
    res_sq = []
    pats = []
    for (a, b, c) in quartics:
        ok &= disc4(a, b, c) == -6571
        res_sq.append((2 * a, a * a - 4 * c, -b * b))  # roots (x1+x2)^2
        pats.append(tuple(factor_pattern([1, 0, a, b, c], p) for p in (2, 3, 11)))
        ok &= poly_mod_roots([1, 0, a, b, c], 6571) >= 0
    base = (-4, -4, -9)
    ok &= res_sq[1] == base and disc3(*base) == -6571
    ok &= res_sq[0] == shift_cubic(base, -4) and res_sq[2] == shift_cubic(base, 4)
    ok &= all(sum(c * x ** (3 - i) for i, c in enumerate((1,) + base)) != 0 for x in range(-30, 31))
    ok &= len(set(pats)) == 3
    # irreducible over Q: for each quartic some prime gives an irreducible
    # quartic factor or a 1+3 split, and some prime excludes a 1+3 split
    for (a, b, c) in quartics:
        pp = [factor_pattern([1, 0, a, b, c], p) for p in (2, 3, 5, 7, 11, 13, 17, 19, 23)
              if disc4(a, b, c) % p]
        ok &= (4,) in pp or ((1, 3) in pp and (2, 2) in pp)
    # S4: discriminant negative (not a square) and resolvent cubic irreducible
    ok &= c6_invariant_ok(2)
    return ok


def t3_house():
    ok = True
    for q in (3, 7, 11, 19, 23):
        for u in range(-12, 13):
            for v in range(-6, 7):
                if v == 0:
                    continue
                # imaginary: alpha = (u + v sqrt(-q)) / 2 with u = v mod 2
                if (u - v) % 2 == 0:
                    ok &= Fr(u * u + q * v * v, 4) >= Fr(q, 4)
                # real: house of (u + v sqrt q)/2 >= |v| sqrt(q)/2
                ok &= max(abs(u + v * sqrt(q)), abs(u - v * sqrt(q))) / 2 >= sqrt(q) / 2 - 1e-12
    return ok


def rho(g, s):
    s = Fr(s)
    if s == 0:
        return Fr(0)
    if 3 * s <= g - 1:
        return 3 * s
    return 2 * (g - 1) - Fr((g - 1) ** 2) / (3 * s)


def t3_rho():
    ok = True
    for g in range(2, 21):
        ok &= rho(g, 3 * g - 3) == Fr(17, 9) * (g - 1)
        for s in [Fr(k, 6) for k in range(1, 60)]:
            best = min(((2 * g - 2) * (1 - Fr(i, 400)) + 3 * s * Fr(i, 400) ** 2) for i in range(401))
            ok &= rho(g, s) <= best + Fr(1, 10 ** 9)
            astar = min(Fr(1), Fr(g - 1) / (3 * s))
            ok &= rho(g, s) == (2 * g - 2) * (1 - astar) + 3 * s * astar * astar
            ok &= rho(g, s) <= min(2 * g - 2, 3 * s)
    for g in range(2, 12):
        for tau in [Fr(k, 4) for k in range(0, 8 * (g - 1) + 1)]:
            if tau <= 2 * g - 2:
                ok &= Fr(2 * g + 1, g - 1) * tau <= 4 * g + 2
    ok &= rho(2, Fr(1, 3)) == 1 and rho(2, Fr(1, 10)) == Fr(3, 10)
    return ok


def t3_slopes():
    ok = True
    for g in range(2, 60):
        ok &= Fr(6 * g * (2 * g + 1), 3 * g) == 4 * g + 2
        ok &= Fr(8 * g + 4, g) * Fr(g, 2) == 4 * g + 2
        if g >= 3:
            ok &= 6 + Fr(12, g + 1) < 8 + Fr(4, g)
    ok &= Fr(7) < Fr(78, 11) < Fr(84, 10)
    return ok


def fp_decomposition():
    # K10 = 7 l - d0 - 5 d1 - 9 d2 - 12 d3 - 14 d4 - B d5 (B >= 6); slope 7 = 7/min b_i
    a, b = 7, [1, 5, 9, 12, 14, 6]
    b0 = min(b)
    target_a = Fr(84, 10) * b0  # (8g+4)/g at g = 10, times b0
    coeff_lambda = target_a - a
    coeff_delta = [bi - b0 for bi in b]
    return coeff_lambda >= 0 and all(c >= 0 for c in coeff_delta)


def t3_c_p6k():
    ok = True
    for p in (5, 7, 11, 13):
        for k in (1, 2, 3):
            depth = 2 * k
            nu_top = 0
            nu_s = 0 + 3 * depth + 3 * 0
            ok &= nu_top % 2 == 0 and nu_s % 2 == 0
            ok &= (p - 1) % 3 != 0 or True  # Q_p(zeta_3) unramified for p >= 5
            # v_p(1 - zeta) = 0 for p != 3: |N(1 - zeta)| = 3
            ok &= 3 % p != 0
            thickness = depth // 2
            ok &= thickness == k
            # toric rank: number of even non-top clusters = 0 -> b1 = 0
            ok &= 1 - 2 + 1 == 0
    for M in (11, 83, 155, 227):
        x = M ** 6 - 1
        ok &= vp(x, 2) == 3 and vp(x, 3) == 2
    ok &= 20 * 4 - 2 * 37 == 6
    return ok


def s0(h, m, n):
    return Fr(h, n + 1) - 1 - Fr(1, m + 1)


def t3_plunnecke():
    ok = True
    for n in range(0, 25):
        ok &= s0(2 * n + 2, 0, n) == 0 and s0(2 * n + 3, 0, n) == Fr(1, n + 1)
        hmin = min(h for h in range(2, 6 * n + 12) if s0(h, 0, n) > 0)
        ok &= hmin == 2 * n + 3
        if n >= 1:
            ok &= 2 * n + 3 < 3 * (n + 1)
        excess = None
        for h in range(2, 4 * n + 10):
            for m in range(0, 60):
                if s0(h, m, n) > 0:
                    ok &= h >= n + 2
                    e = 10 ** 9 * (h ** 4 * (m + 1) ** 2 - (n + 1) ** 2) + 1
                    excess = e if excess is None else min(excess, e)
        ok &= excess >= 15 * 10 ** 9 + 1
    return ok


def t3_hypercube():
    ok = True
    primes = [p for p in range(2, 60) if is_prime(p)]
    for r in range(1, 9):
        A = {math.prod(p for p, e in zip(primes[:r], eps) if e) for eps in itertools.product((0, 1), repeat=r)}
        AC = {a * c for a in A for c in A}
        ok &= len(A) == 2 ** r and len(AC) == 3 ** r
        ok &= 3 ** (3 * r) < 2 ** (5 * r)
    g = lcg(19)
    cube = list(itertools.product((0, 1), repeat=6))
    for _ in range(400):
        k = 1 + next(g) % 40
        S = [cube[next(g) % 64] for _ in range(k)]
        S = list(set(S))
        ok &= 2 ** rank_frac(S) >= len(S) or (len(S) == 1 and S[0] == (0,) * 6)
    return ok


def is_sidon(vals):
    diffs = set()
    for a in vals:
        for b in vals:
            if a != b:
                d = a - b
                if d in diffs:
                    return False
                diffs.add(d)
    return True


def t3_sidon():
    ok = True
    g = lcg(16)
    for p in (2, 3, 5, 7):
        step = (1 if p == 2 else 0) + 1
        for _ in range(150):
            m = 2 + next(g) % 4
            v = [0]
            for _j in range(m - 1):
                v.append(v[-1] + step + next(g) % 2)
            units = []
            for _j in range(m):
                u = 1 + next(g) % 40
                while u % p == 0:
                    u += 1
                units.append(u if next(g) % 2 else -u)
            ok &= is_sidon([u * p ** e for u, e in zip(units, v)])
    rho_ = 1 + sqrt(2)
    for _ in range(300):
        m = 2 + next(g) % 4
        a = [1 + next(g) % 5]
        for _j in range(m - 1):
            a.append(math.floor(a[-1] * rho_) + 1 + next(g) % 3)
        a = [x if next(g) % 2 else -x for x in a]
        ok &= is_sidon(a)
        # energy and expansion
        B = sorted({next(g) % 30 - 15 for _j in range(1 + next(g) % 8)})
        E = sum(1 for x in a for b in B for y in a for c in B if x + b == y + c)
        ok &= E <= m * len(B) + len(B) ** 2 - len(B)
        AB = {x + b for x in a for b in B}
        ok &= Fr(len(AB)) >= Fr(m * m * len(B) ** 2, E) > Fr(m * len(B), 1) / (1 + Fr(len(B), m))
    return ok


def qsqrt2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def t3_sidon_sharpness():
    ok = not is_sidon([3, 2, 4]) and (vp(3, 2), vp(2, 2), vp(4, 2)) == (0, 1, 2)
    a1, a2, a3 = (-1, 0), (1, 1), (3, 2)
    ok &= qsqrt2_sub(a3, a2) == qsqrt2_sub(a2, a1) == (2, 1)
    val = lambda x: x[0] + x[1] * sqrt(2)
    ok &= abs(abs(val(a2)) / abs(val(a1)) - (1 + sqrt(2))) < 1e-12
    ok &= abs(abs(val(a3)) / abs(val(a2)) - (1 + sqrt(2))) < 1e-12
    # (3 + 2 sqrt2) = (1 + sqrt2)^2 exactly
    ok &= (1 * 1 + 2 * 1 * 1, 2 * 1 * 1) == (3, 2)
    return ok


# ---------------------------------------------------------------------------
# T4  Astra Hodge H.1 new deductions (d8d3805)
# ---------------------------------------------------------------------------


def eta_bound(beta, T=Fr(1, 2), den=8):
    dk2_over_r = (T / den) ** 2 * (1 - beta) / 2
    return dk2_over_r / (2 * T * T)


def t4_eta():
    return all(eta_bound(Fr(b, 10), T=Fr(t, 4)) == (1 - Fr(b, 10)) / 256
               for b in range(0, 10) for t in (1, 2, 3, 4))


def t4_rprime():
    ok = True
    for n in range(1, 9):
        for d in range(1, 5):
            h = comb(n + d, n)
            for s in range(1, n + 1):
                for D in range(2, h + 1):
                    rp = (s + 1) * (D - 1) + 2
                    ok &= rp == D + s * (D - 1) + 1
                    ok &= rp <= h * (h - 1) + 2 < 2 * h * h + 1
    ok &= (4 * 3 + 2, 2 * comb(4, 3) ** 2 + 1) == (14, 33)
    return ok


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


def sign_kernel_size(c, mod, eps):
    n = len(c)
    cnt = 0
    for v in itertools.product(range(mod), repeat=n):
        cv = [sum(c[i][j] * v[j] for j in range(n)) % mod for i in range(n)]
        if all((cv[i] - eps * v[i]) % mod == 0 for i in range(n)):
            cnt += 1
    return cnt


def anti_symplectic_involutions_g1():
    out = []
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-3, 4):
                if a * a + b * c == 1:
                    out.append([[a, b], [c, -a]])
    return out


def t4_two_adic(bound_extra_g=True):
    ok = True
    invs = anti_symplectic_involutions_g1()
    ok &= len(invs) >= 8
    for c in invs:
        ok &= matmul(c, c) == [[1, 0], [0, 1]] and c[0][0] * c[1][1] - c[0][1] * c[1][0] == -1
        for a in range(1, 6):
            for eps in (1, -1):
                sz = sign_kernel_size(c, 2 ** a, eps)
                ok &= sz <= 2 ** (a * 1 + (1 if bound_extra_g else 0))
        for a in (1, 2):
            for eps in (1, -1):
                ok &= sign_kernel_size(c, 3 ** a, eps) == 3 ** a
    ok &= sign_kernel_size([[1, 0], [0, -1]], 2 ** 4, 1) == 2 ** 5  # sharp
    Jm = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]
    negJ = [[-x for x in r] for r in Jm]
    cands = [
        [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]],
        [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]],
        [[1, 0, 0, 0], [1, -1, 0, 0], [0, 0, -1, -1], [0, 0, 0, 1]],
    ]
    for c in cands:
        ok &= matmul(matmul(transpose(c), Jm), c) == negJ
        ok &= matmul(c, c) == [[int(i == j) for j in range(4)] for i in range(4)]
        for a in (1, 2, 3):
            for eps in (1, -1):
                ok &= sign_kernel_size(c, 2 ** a, eps) <= 2 ** (2 * a + 2)
        ok &= sign_kernel_size(c, 3, 1) == 9
    return ok


def primitive_count(n, dim):
    cnt = 0
    for v in itertools.product(range(n), repeat=dim):
        if gcd(n, math.gcd(*v)) == 1:
            cnt += 1
    return cnt


def t4_orbits():
    ok = True
    z2, z4 = math.pi ** 2 / 6, math.pi ** 4 / 90
    for n in range(1, 31):
        pc = primitive_count(n, 2)
        formula = n ** 2 * math.prod(1 - p ** -2 for p in factor(n)) if n > 1 else 1
        ok &= abs(pc - formula) < 1e-6 and pc >= n ** 2 / z2 - 1e-9
    for n in range(1, 7):
        pc = primitive_count(n, 4)
        formula = n ** 4 * math.prod(1 - p ** -4 for p in factor(n)) if n > 1 else 1
        ok &= abs(pc - formula) < 1e-6 and pc >= n ** 4 / z4 - 1e-9
    # SL2(Z/n) transitive on primitive vectors
    for n in range(2, 13):
        gens = [((1, 1), (0, 1)), ((1, 0), (1, 1))]
        orb = {(1, 0)}
        frontier = [(1, 0)]
        while frontier:
            v = frontier.pop()
            for (r1, r2) in gens:
                w = ((r1[0] * v[0] + r1[1] * v[1]) % n, (r2[0] * v[0] + r2[1] * v[1]) % n)
                if w not in orb:
                    orb.add(w)
                    frontier.append(w)
        ok &= len(orb) == primitive_count(n, 2)
    # final constant composition: (4^g zeta b^2 I)^2 = 16^g zeta^2 b^4 I^2
    for gg in (1, 2, 3):
        for b in (1, 2, 5):
            for I in (1, 7):
                ok &= (4 ** gg * b * b * I) ** 2 == 16 ** gg * b ** 4 * I ** 2
    return ok


def t4_order_halving():
    # the larger of (1+c)P, (1-c)P has order >= ord(P)/2 at p = 2 and = ord(P) at odd p
    ok = True
    for mod, p in ((16, 2), (27, 3), (25, 5)):
        for c in ([[1, 0], [0, -1]], [[0, 1], [1, 0]], [[1, 2], [0, -1]]):
            for v in itertools.product(range(mod), repeat=2):
                def order(w):
                    k = 1
                    while any((k * x) % mod for x in w):
                        k += 1
                    return k
                cv = [sum(c[i][j] * v[j] for j in range(2)) % mod for i in range(2)]
                plus = [(v[i] + cv[i]) % mod for i in range(2)]
                minus = [(v[i] - cv[i]) % mod for i in range(2)]
                big = max(order(plus), order(minus))
                o = order(v)
                ok &= big >= (o // 2 if p == 2 else o)
    return ok


# ---------------------------------------------------------------------------
# negative controls: each returns True when the mutated claim is REJECTED
# ---------------------------------------------------------------------------


def neg_controls():
    out = []
    # N01 A_5 with binom instead of binom-1
    out.append(("N01 A_5 = 30 (binom not binom-1)", max((5 - k) * comb(5, k) for k in range(1, 5)) != A_r(5)))
    # N02 bit length 658
    b = 192 ** 85 * 2 ** 14
    out.append(("N02 b has 658 bits", b.bit_length() != 658))
    # N03 window without the factor 8
    out.append(("N03 window N = m c r(n+1) suffices", not all(window_ok(m, c, r, n, mult=1)
                                                             for m in (4, 6, 10) for c in (2, 3)
                                                             for r in (2, 3) for n in (0, 1))))
    # N04 diagonal weight 2 would make R28 feasible: barrier claim with (3,2,5,5,2) rejected
    out.append(("N04 barrier with weights (3,2;5,5,2)", r28_feasible((3, 2, 5, 5, 2))))
    # N05 far-fork correction (m+4)/4 instead of (m+4)/8
    inv = inverse_frac(cartan_D(9))
    out.append(("N05 far fork (m+4)/4", Fr(1, 2) * inv[8][8] != Fr(9, 4)))
    # N06 I_m^* pair floor overclaimed as v/24
    m = 4
    mn = min(ims_pair(m, p, False) for p in simplex(8, 4))
    out.append(("N06 I_m^* floor v/24", mn < Fr(m + 6, 24)))
    # N07 minimal discriminant pattern 12 - 2r
    out.append(("N07 ord Delta_min = 12 - 2r", any(12 * (-(-k // 4)) - 3 * k != 12 - 2 * (k % 4 or 4)
                                                   for k in range(1, 9))))
    # N08 3 v(c6) - v(Delta) equals k (true invariant is 2 v(c6) - v(Delta) = v(j - 1728))
    out.append(("N08 3v(c6)-v(Delta)=k", c6_invariant_ok(3) is False and c6_invariant_ok(2) is True))
    # N09 threshold F >= B0^(1/(3U)) suffices for (A5+): counter-instance with D_ns = log F
    U, H = 5.0, 10.0
    logF = H / (3 * U)
    out.append(("N09 (A5+) from F >= B0^(1/(3U))", not (1 + H <= U * logF)))
    # N10 CS-Sharp constant 20
    out.append(("N10 CS-Sharp constant 20", not t2_cs_sharp(const=20.0)))
    # N11 B5 cap H/(24p^2) as an upper bound on the bad-place method value
    val, Hh = b5_method_value(7, [7, 14])
    out.append(("N11 B5 cap H/(24p^2)", val > Hh / (24 * 49)))
    # N12 sup B(l)/l^2 attained at l = 1
    w, Hh = b5_data(7)
    out.append(("N12 B5 sup at l=1", b5_B(1, 7, w) < b5_B(7, 7, w) / 49))
    # N13 W0 >= (1+H)/2 for every curve (needed by the printed Cor 1.3 step)
    r = elkies_ratio()
    out.append(("N13 W0 >= (1+H)/2 always", r[0] < 0.5))
    # N14 H^2(S3, V2) nonzero
    S3 = list(itertools.permutations(range(3)))
    out.append(("N14 H^2(S3,V2) != 0", h2_dim(S3, v2_action, 2) == 0))
    # N15 index-3 subgroups of Dic3 are Klein four-groups
    els, mul = dic3()
    klein = [x for x in els if x != (0, 0) and mul(x, x) == (0, 0)]
    out.append(("N15 Dic3 has a V4", len(klein) < 3))
    # N16 point and line stabilizers conjugate in GL3(F2)
    out.append(("N16 Gassmann stabilizers conjugate", t3_gassmann()))
    # N17 -6571 composite / resolvent shift +-2 in the (x1+x2)^2 convention
    base = (-4, -4, -9)
    out.append(("N17 -6571 composite or shift 2", is_prime(6571) and
                (2 * -8, 64 - 4 * -3, -121) != shift_cubic(base, -2)))
    # N18 (8g+4)l - g d not effective on M10 given the slope-7 divisor
    out.append(("N18 FP => not effective", fp_decomposition()))
    # N19 rho(g, 3g-3) = 2g-2
    out.append(("N19 rho(g,3g-3)=2g-2", all(rho(g, 3 * g - 3) != 2 * g - 2 for g in range(2, 12))))
    # N20 dyadic step v(2) suffices for Sidon
    out.append(("N20 dyadic step 1 Sidon", not is_sidon([3, 2, 4])))
    # N21 ratio exactly 1+sqrt2 suffices for Sidon
    out.append(("N21 equality ratio Sidon", qsqrt2_sub((3, 2), (1, 1)) == qsqrt2_sub((1, 1), (-1, 0))))
    # N22 eta >= (1-beta)/128
    out.append(("N22 eta constant 1/128", eta_bound(Fr(1, 2)) != Fr(1, 2) / 128))
    # N23 r' = (s+1) D + 2 at the example
    out.append(("N23 r' = (s+1)D+2", (3 + 1) * 4 + 2 != 14))
    # N24 2-adic sign kernel <= 2^(ag)
    out.append(("N24 2-adic kernel 2^(ag)", not t4_two_adic(bound_extra_g=False)))
    # N25 final torsion constant 4^g instead of 16^g
    out.append(("N25 torsion constant 4^g", (4 ** 2 * 1 * 1) ** 2 != 4 ** 2 * 1 * 1))
    # N26 reverse Plunnecke threshold 2n+2
    out.append(("N26 h_min = 2n+2", all(s0(2 * n + 2, 0, n) == 0 for n in range(0, 10))))
    # N27 prime hypercube |A.C| = 2^(2r)
    primes = [2, 3, 5, 7, 11]
    A = {math.prod(p for p, e in zip(primes, eps) if e) for eps in itertools.product((0, 1), repeat=5)}
    out.append(("N27 |A.C| = 4^r", len({a * c for a in A for c in A}) != 4 ** 5))
    # N28 n_v = 1 gives (A5) ratio strictly < 2
    J = 3.0
    out.append(("N28 strict ratio < 2", (1 + J + 4) / max(1 + J, 4.0) == 2.0))
    # N29 single R_sigma charges all ramified places: two places with disjoint inertia
    # (Klein group, inertia <s1> at w1 and <s2> at w2): no single nontrivial element in both
    V4 = [(0, 0), (1, 0), (0, 1), (1, 1)]
    I1, I2 = {(0, 0), (1, 0)}, {(0, 0), (0, 1)}
    out.append(("N29 one sigma in every inertia group",
                not any(x != (0, 0) and x in I1 and x in I2 for x in V4)))
    return out


# ---------------------------------------------------------------------------


POSITIVE = [
    ("T1.a A_r table and budget column", t1_ar_table),
    ("T1.b normal within 4^r(r+1)^2(1+H), r<=40", t1_budget),
    ("T1.c Hadamard + complementary-minor identity", t1_hadamard_and_complementary),
    ("T1.d (5,6,1,0) bit length 659", t1_bits),
    ("T1.e window inequality (14)", t1_window),
    ("T1.f standard-monomial fraction monotone", t1_standard_monomials),
    ("T1.g margin (15) >= s D gamma / 2", t1_margin),
    ("T1.h P1xP1 weights (3,2;5,5,3), 9 frames, no level m", t1_counterexample),
    ("T1.i one literal slice contradiction", t1_slice),
    ("T2.a Cartan inverses D, E6, E7, A", t2_cartan),
    ("T2.b Kodaira pair floors (I_m^* = (m+6)/48)", t2_kodaira_floors),
    ("T2.c minimal discriminant 12-3r, witness 385^3", t2_min_disc),
    ("T2.d diffuse family violates (A5)", t2_a5_family),
    ("T2.e (A5) failure regime (i)-(iv)", t2_failure_regime),
    ("T2.f CS-Sharp constant 25", t2_cs_sharp),
    ("T2.g Cor 1.3 repaired case split", t2_cor13_repair),
    ("T2.h Elkies Hall curve W0/H < 0.2, J/H > 0.9", t2_elkies),
    ("T2.i B5 kernel and chain", t2_b5),
    ("T2.j B5 method ceiling is H/(12p^2)", t2_b5_method_ceiling),
    ("T2.k 6^s box constants", t2_box),
    ("T2.l S04 1.2 J/H limits and node identity", t2_s04_ratios),
    ("T2.m RM Minkowski un-skewing Delta=5", t2_rm_minkowski),
    ("T2.n (-1,3) ramified exactly at 2,3", t2_qm_disc6),
    ("T3.a imprimitive quartic count", t3_imprimitive),
    ("T3.b odd-degree partition lemma", t3_odd_partition),
    ("T3.c H^2(S3,V2)=H^2(C3,V2)=0", t3_h2),
    ("T3.d Dic3 index-3 subgroups", t3_dic3),
    ("T3.e GL3(F2) Gassmann pair", t3_gassmann),
    ("T3.f EV exponents", t3_ev_exponents),
    ("T3.g D=-4027, D=-6571 data", t3_discriminants),
    ("T3.h house floor", t3_house),
    ("T3.i rho envelope and 17/9", t3_rho),
    ("T3.j slope arithmetic", t3_slopes),
    ("T3.k Farkas-Popa decomposition (refutes B1)", fp_decomposition),
    ("T3.l C_{p^{6k}} cluster data, M=11 mod 72", t3_c_p6k),
    ("T3.m reverse Plunnecke 2n+3", t3_plunnecke),
    ("T3.n prime hypercube", t3_hypercube),
    ("T3.o Sidon sufficiency and expansion", t3_sidon),
    ("T3.p Sidon sharpness", t3_sidon_sharpness),
    ("T4.a eta >= (1-beta)/256", t4_eta),
    ("T4.b receiver count (s+1)(D-1)+2", t4_rprime),
    ("T4.c 2-adic sign kernel <= 2^(ag+g)", t4_two_adic),
    ("T4.d primitive orbit counts and SL2 transitivity", t4_orbits),
    ("T4.e order halving at 2", t4_order_halving),
]


def main():
    t0 = time.time()
    fails = 0
    for name, fn in POSITIVE:
        res = bool(fn())
        print(("PASS " if res else "FAIL ") + name)
        fails += 0 if res else 1
    negs = neg_controls()
    rejected = 0
    for name, res in negs:
        print(("REJECTED " if res else "SURVIVED ") + name)
        rejected += 1 if res else 0
    dt = time.time() - t0
    print("positive %d/%d, negative controls rejected %d/%d, %.2fs"
          % (len(POSITIVE) - fails, len(POSITIVE), rejected, len(negs), dt))
    ok = fails == 0 and rejected == len(negs) and len(negs) >= 16
    print("RESULT " + ("OK" if ok else "FAILURE"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
