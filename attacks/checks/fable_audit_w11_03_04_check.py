#!/usr/bin/env python3
"""Fable cross-family audit verifier: Wave 11 Core Engine Hybrid pair W11-03 (BUILD) / W11-04 (BREAK).

Companion to attacks/wave-11/fable_audit_w11_03_04.md.
Standalone, exact where possible, resumable, well under 20 s in total.

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_03_04_check.py
    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w11_03_04_check.py --stage all
    ... --stage w11_03 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume     (reuse saved stages)
    ... --selftest      (checkpoint/resume round trip in a TemporaryDirectory)

Stages
  w11_03  BUILD: literal complex disc on y^2 = x^3 - 2x at mu^4 = 251/100 (exact coefficients through
          degree 255, certified Cauchy tail), global height witness, 11a1 disc at 37/100, product
          obstruction, CM calibration, quintic Frobenius signs, IndexLe carriers, oscillation bound
  w11_04  BREAK: graph no-go theorem in every degree, supersingular censuses and tail bound, universal
          c4 polynomial, equivariant ceiling, asymmetric disc at 1199/500, dyadic dual slopes 5/4 and
          7/8, matrix controls, quintic census and character form, IndexLe and cost-theorem scope
  clash   head-to-head: radius ladders on both curves, T1/T2/T3 fate, agreement of the two Frobenius
          tables, rank-loss controls beyond the [1+i] graph, the audit's own 11a1 chart at 729/1000

Methods are independent of the audited scripts (which were not collected): certified circle sampling with
exact winding numbers and a pointwise lattice majorant replaces the Bernstein and Sturm certificates, and
an exact Schur-Cohn recursion is run separately.  Every assertion goes through require(); nothing depends
on `assert`.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import re
import resource
import signal
import sys
import tempfile
import time
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, isqrt
from operator import mul as _mul
from pathlib import Path

import mpmath
import sympy as sp

SCRIPT_NAME = "fable_audit_w11_03_04_check.py"
REPO = Path(__file__).resolve().parents[2]
Q = Fraction


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def fr(x):
    x = Q(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# --------------------------------------------------------------------------
# Custody of the audited texts
# --------------------------------------------------------------------------
RECEIPTS = {
    "w11_03_response": (
        "attacks/wave-11/private-response-archive/prompt_w11_03_response.md",
        25754,
        "44a1373f50ad9f3058473ea3ac70252ac530844e5d6e1659ba070b887f3f07f7",
    ),
    "w11_04_response": (
        "attacks/wave-11/private-response-archive/prompt_w11_04_response.md",
        30035,
        "68b08f0b1938d70ba76e5616550419daaae105dc8b4ce8c071bedab846153969",
    ),
    "w11_03_prompt": (
        "attacks/wave-11/private-prompt-archive/prompt_w11_03_6pro_core_hybrid_build.md",
        11699,
        "6fa59cd8e59b8d6191bf341a148010e5923880e22c1da94ff08abec3b263a3c1",
    ),
    "w11_04_prompt": (
        "attacks/wave-11/private-prompt-archive/prompt_w11_04_6pro_core_hybrid_break.md",
        11052,
        "8eae04dd5adcbaaf4838d1bf0d4baa79d7ee88afed6ef0d0d4742c08da05535e",
    ),
    "lean_spec": (
        "statements_only/statements_only/SharpMordellConjecture.lean",
        38340,
        "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    ),
}

LEAN_CLAUSES = [
    "def IsPointedCurve (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=",
    "Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g",
    "(∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧",
    "∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),",
    "f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1",
    "{v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧",
    "-(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h",
    "O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m",
    "∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h",
]


def custody(keys):
    """Size and SHA-256 of each present input; an absent input is recorded, a present mismatch fails."""
    status, texts = {}, {}
    for key in keys:
        rel, size, digest = RECEIPTS[key]
        path = REPO / rel
        if not path.is_file():
            status[key], texts[key] = "absent", None
            continue
        data = path.read_bytes()
        require(len(data) == size, f"custody: size of {rel}")
        require(hashlib.sha256(data).hexdigest() == digest, f"custody: sha256 of {rel}")
        status[key], texts[key] = "verified", data.decode("utf-8")
    return status, texts


def literals(text, items, label):
    """Tie the constants checked below to the audited text."""
    if text is None:
        return 0
    for item in items:
        require(item in text, f"{label}: literal {item!r} is not in the audited text")
    return len(items)


# --------------------------------------------------------------------------
# Elementary number theory and exact real enclosures
# --------------------------------------------------------------------------
def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return list(itertools.compress(range(n + 1), sieve))


def vp_int(n, p):
    n = abs(int(n))
    require(n != 0, "valuation of zero")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x, p):
    x = Q(x)
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def lcm(a, b):
    return a * b // gcd(a, b)


def sqrt_bounds(x, digits=40):
    """Rational enclosure lo <= sqrt(x) < hi for a Fraction x > 0."""
    P = 10 ** digits
    v = isqrt(x.numerator * P * P // x.denominator)
    return Q(v, P), Q(v + 1, P)


def fourth_root_bounds(x, digits=30):
    r_lo, r_hi = sqrt_bounds(x, digits + 5)
    return sqrt_bounds(r_lo, digits)[0], sqrt_bounds(r_hi, digits)[1]


def pi_bounds(terms=40):
    def atan_inv(q, n):
        return sum(Q((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(n))

    a5_hi, a5_lo = atan_inv(5, 2 * terms + 1), atan_inv(5, 2 * terms)
    a239_hi, a239_lo = atan_inv(239, 2 * terms + 1), atan_inv(239, 2 * terms)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


def lattice_sums(B=60, S=10 ** 30):
    """Gaussian-integer lattice sums with a rigorous tail.

    Returns (G4_lo, G4_hi, T4_up): an enclosure of sum' (m+ni)^-4 and an upper bound for the sum of
    |m+ni|^-4 over all nonzero lattice points except the four nearest.  Tail: the points with
    max(|m|,|n|) > B contribute at most 4/(3B^3) + pi/B^2 to the absolute sum."""
    signed = absolute = count = 0
    for m in range(-B, B + 1):
        m2 = m * m
        for n in range(-B, B + 1):
            if m == 0 and n == 0:
                continue
            q = m2 + n * n
            signed += (S * (m2 * m2 - 6 * m2 * n * n + n ** 4)) // q ** 4
            absolute += -((-S) // (q * q))
            count += 1
    tail = Q(4, 3 * B ** 3) + Q(22, 7) / (B * B)
    return Q(signed, S) - tail, Q(signed + count, S) + tail, Q(absolute, S) + tail - 4


@lru_cache(maxsize=None)
def lambda_enclosures():
    """Three independent enclosures of the real period lam of the lattice with (g2, g3) = (8, 0).

    lattice:  g2 = 60 sum' w^-4 over lam*Z[i] = 8 means lam^4 = (15/2) sum' (m+ni)^-4  (definition level)
    agm:      lam = pi / (AGM(1, sqrt 2) * 2^(1/4))
    binomial: lam = 32^(1/4) * int_0^1 (1+t^4)^(-1/2) dt, an alternating series with decreasing terms
    """
    g_lo, g_hi, t4_up = lattice_sums()
    lat = (fourth_root_bounds(Q(15, 2) * g_lo)[0], fourth_root_bounds(Q(15, 2) * g_hi)[1])
    a_lo, a_hi = sqrt_bounds(Q(2))
    b_lo = b_hi = Q(1)
    for _ in range(7):
        a_lo, a_hi, b_lo, b_hi = (
            (a_lo + b_lo) / 2,
            (a_hi + b_hi) / 2,
            sqrt_bounds(a_lo * b_lo)[0],
            sqrt_bounds(a_hi * b_hi)[1],
        )
    agm_lo, agm_hi = min(a_lo, b_lo), max(a_hi, b_hi)
    p_lo, p_hi = pi_bounds()
    q_lo, q_hi = fourth_root_bounds(Q(2), 40)
    agm = (p_lo / (agm_hi * q_hi), p_hi / (agm_lo * q_lo))
    partial, sums = Q(0), []
    binom, pow4 = 1, 1
    for k in range(202):
        partial += Q((-1) ** k * binom, pow4 * (4 * k + 1))
        sums.append(partial)
        binom = binom * (2 * k + 1) * (2 * k + 2) // ((k + 1) * (k + 1))
        pow4 *= 4
    r_lo, r_hi = fourth_root_bounds(Q(32), 40)
    binomial = (r_lo * sums[201], r_hi * sums[200])
    require(lat[0] <= agm[0] <= agm[1] <= lat[1], "lattice enclosure of the period must contain the AGM one")
    require(binomial[0] <= agm[0] <= agm[1] <= binomial[1], "binomial enclosure must contain the AGM one")
    require(agm[1] - agm[0] < Q(1, 10 ** 30), "AGM enclosure width")
    return lat, agm, binomial, t4_up


def atanh_bounds(num, den, S, terms=64):
    """Integer enclosure of S * atanh(num/den) for 0 < num/den <= 1/3."""
    lo = hi = 0
    zn, zd, n2, d2 = num, den, num * num, den * den
    for k in range(terms):
        lo += (S * zn) // (zd * (2 * k + 1))
        hi += -((-S * zn) // (zd * (2 * k + 1)))
        zn *= n2
        zd *= d2
    hi += -((-S * zn * d2) // (zd * (2 * terms + 1) * (d2 - n2)))
    return lo, hi


def log_bounds(n, S):
    """Integer enclosure of S * log(n) for an integer n >= 2 (directed rounding, no floating point)."""
    e = n.bit_length() - 1
    l2 = atanh_bounds(1, 3, S)
    lo, hi = 2 * e * l2[0], 2 * e * l2[1]
    num, den = n - (1 << e), n + (1 << e)
    if num:
        a, b = atanh_bounds(num, den, S)
        lo, hi = lo + 2 * a, hi + 2 * b
    return lo, hi


def gain_enclosure(primes, S=10 ** 40):
    """Enclosure of sum p log(p) / (p^2 - 1) as Fractions."""
    lo = hi = 0
    for p in primes:
        a, b = log_bounds(p, S)
        lo += (p * a) // (p * p - 1)
        hi += -((-p * b) // (p * p - 1))
    return Q(lo, S), Q(hi, S)


# --------------------------------------------------------------------------
# Gaussian rationals, elliptic addition, linear algebra
# --------------------------------------------------------------------------
class GQ:
    """Gaussian rational a + b i with Fraction components."""

    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, o):
        o = _gq(o)
        return GQ(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = _gq(o)
        return GQ(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return _gq(o) - self

    def __neg__(self):
        return GQ(-self.a, -self.b)

    def __mul__(self, o):
        o = _gq(o)
        return GQ(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a + self.b * self.b
        return GQ(self.a / n, -self.b / n)

    def __truediv__(self, o):
        return self * _gq(o).inv()

    def __eq__(self, o):
        o = _gq(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))


def _gq(o):
    return o if isinstance(o, GQ) else GQ(o)


def ec_add(P, R, a4):
    """Addition on y^2 = x^3 + a4 x over any field type supporting + - * / and comparison with 0."""
    if P is None:
        return R
    if R is None:
        return P
    x1, y1 = P
    x2, y2 = R
    if x1 == x2:
        if y1 == y2 and not y1 == 0:
            m = (3 * x1 * x1 + a4) / (2 * y1)
        else:
            return None
    else:
        m = (y2 - y1) / (x2 - x1)
    x3 = m * m - x1 - x2
    return (x3, m * (x1 - x3) - y1)


def ec_add_mod(P, R, a4, p):
    if P is None:
        return R
    if R is None:
        return P
    x1, y1 = P
    x2, y2 = R
    if x1 == x2:
        if y1 == y2 and y1 % p:
            m = (3 * x1 * x1 + a4) * pow(2 * y1, -1, p) % p
        else:
            return None
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)


def rank_kernel(rows):
    """Rank and a kernel basis of a Fraction matrix (list of rows)."""
    M = [[Q(v) for v in r] for r in rows]
    ncols = len(M[0])
    pivots, r = [], 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    kernel = []
    for free in (c for c in range(ncols) if c not in pivots):
        vec = [Q(0)] * ncols
        vec[free] = Q(1)
        for i, c in enumerate(pivots):
            vec[c] = -M[i][free]
        kernel.append(vec)
    return r, kernel


def det_int(M):
    """Exact determinant of a small integer or Fraction matrix by Laplace expansion."""
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return sum(
        (-1) ** j * M[0][j] * det_int([row[:j] + row[j + 1 :] for row in M[1:]]) for j in range(n) if M[0][j] != 0
    )


# --------------------------------------------------------------------------
# Exact Schur-Cohn recursion and certified winding numbers
# --------------------------------------------------------------------------
def schur_cohn_zero_free(coeffs):
    """True when the Schur chain certifies that the polynomial (ascending Gaussian-rational pairs) has no
    zero in the closed unit disc: every Schur transform has positive constant term |a_0|^2 - |a_n|^2."""
    f = [(Q(a), Q(b)) for a, b in coeffs]
    while f and f[-1] == (0, 0):
        f.pop()
    while len(f) > 1:
        n = len(f) - 1
        a0, an = f[0], f[-1]
        if a0[0] ** 2 + a0[1] ** 2 - an[0] ** 2 - an[1] ** 2 <= 0:
            return False
        g = []
        for k in range(n):
            fk, fr_ = f[k], f[n - k]
            g.append(
                (
                    a0[0] * fk[0] + a0[1] * fk[1] - (an[0] * fr_[0] + an[1] * fr_[1]),
                    a0[0] * fk[1] - a0[1] * fk[0] - (an[1] * fr_[0] - an[0] * fr_[1]),
                )
            )
        den = 1
        for re_, im_ in g:
            den = lcm(den, lcm(re_.denominator, im_.denominator))
        g = [(re_ * den, im_ * den) for re_, im_ in g]
        cont = 0
        for re_, im_ in g:
            cont = gcd(cont, gcd(int(re_), int(im_)))
        if cont:
            g = [(re_ / cont, im_ / cont) for re_, im_ in g]
        while g and g[-1] == (0, 0):
            g.pop()
        f = g
    return len(f) == 1 and f[0] != (0, 0)


def scaled(coeffs, R):
    return [(Q(a) * R ** k, Q(b) * R ** k) for k, (a, b) in enumerate(coeffs)]


def polygon_winding(vals):
    """Winding number about 0 of the closed polygon through the points (re, im)."""
    w = 0
    m = len(vals)
    for i in range(m):
        a, b = vals[i]
        c, d = vals[(i + 1) % m]
        if b < 0 <= d:
            if a * d - b * c > 0:
                w += 1
        elif d < 0 <= b:
            if a * d - b * c < 0:
                w -= 1
    return w


def winding_adaptive(coeffs, R, L, max_depth=40):
    """Certified number of zeros in |s| < R of a polynomial with no zero on |s| = R.

    The circle is parametrised by s = +-R (1 - t^2 + 2it)/(1 + t^2), t in [-1, 1].  An arc [ta, tb] is
    accepted when L * R * (tb - ta) < |P(midpoint)|, where L bounds |P'| on the disc: then the arc image
    and the chords through its endpoints stay in a disc that misses 0."""
    cf = [(Q(a), Q(b)) for a, b in coeffs]

    def ev(sign, t):
        den = 1 + t * t
        x, y = sign * R * (1 - t * t) / den, sign * R * 2 * t / den
        re_, im_ = cf[-1]
        for a, b in reversed(cf[:-1]):
            re_, im_ = re_ * x - im_ * y + a, re_ * y + im_ * x + b
        return re_, im_

    verts = []
    for sign in (1, -1):
        stack, seg = [(Q(-1), Q(1), 0)], []
        while stack:
            ta, tb, depth = stack.pop()
            tm = (ta + tb) / 2
            pm = ev(sign, tm)
            if (L * R * (tb - ta)) ** 2 < pm[0] ** 2 + pm[1] ** 2:
                seg.append(ev(sign, ta))
                seg.append(pm)
            else:
                require(depth < max_depth, "adaptive winding number did not certify")
                stack.append((tm, tb, depth + 1))
                stack.append((ta, tm, depth + 1))
        seg.append(ev(sign, Q(1)))
        verts.extend(seg)
    return polygon_winding(verts)


# --------------------------------------------------------------------------
# Exact Laurent coefficients of the discs on E0 : y^2 = x^3 - 2x
#   z = mu s / u(s),  X = mu^2 s^2 wp(z),  Y = -mu^3 s^3 wp'(z)/2,  (g2, g3) = (8, 0),  w = mu^4
#   X = u^2 + sum_k c_k w^k s^{4k} u^{2-4k},   Y = u^3 - sum_k (2k-1) c_k w^k s^{4k} u^{3-4k}
#   s u^2 X' = 2 u^2 X - 2 (u - s u') Y
#   s u^2 Y' = 3 u^2 Y - 3 (u - s u') X^2 + 2 w s^4 (u - s u')
# --------------------------------------------------------------------------
def wp_coeffs_e0(K):
    """c_k = coefficient of z^(4k-2) in wp for (g2, g3) = (8, 0)."""
    c = [None, Q(2, 5)]
    for n in range(2, K + 1):
        c.append(3 * sum(c[j] * c[n - j] for j in range(1, n)) / ((4 * n + 1) * (2 * n - 3)))
    return c


def direct_low(u_num, den, w, N0, complex_mode):
    """Direct Laurent composition to degree N0 (settles the resonance of the recurrence at degree 6)."""
    if complex_mode:
        mk = lambda t: GQ(Q(t[0], den), Q(t[1], den))
        ONE, ZERO = GQ(1), GQ(0)
    else:
        mk = lambda t: Q(t, den)
        ONE, ZERO = Q(1), Q(0)
    d = len(u_num) - 1
    u = ([ONE] + [mk(u_num[j]) for j in range(1, d + 1)] + [ZERO] * max(0, N0 - d))[: N0 + 1]

    def smul(a, b):
        r = [ZERO] * (N0 + 1)
        for i, ai in enumerate(a):
            if ai == ZERO:
                continue
            for j, bj in enumerate(b):
                if i + j > N0:
                    break
                r[i + j] = r[i + j] + ai * bj
        return r

    def sinv(a):
        r = [ONE] + [ZERO] * N0
        for n in range(1, N0 + 1):
            acc = ZERO
            for k in range(1, n + 1):
                acc = acc + a[k] * r[n - k]
            r[n] = ZERO - acc
        return r

    c = wp_coeffs_e0(N0 // 4 + 1)
    ui = sinv(u)
    u2 = smul(u, u)
    ui4 = smul(smul(ui, ui), smul(ui, ui))
    X, Y = list(u2), smul(u2, u)
    px, py, wk = smul(ui, ui), ui, Q(1)
    for k in range(1, N0 // 4 + 1):
        wk *= w
        for n in range(4 * k, N0 + 1):
            X[n] = X[n] + px[n - 4 * k] * (c[k] * wk)
            Y[n] = Y[n] - py[n - 4 * k] * ((2 * k - 1) * c[k] * wk)
        px, py = smul(px, ui4), smul(py, ui4)
    return X, Y


def _conv(A, B, n, lo, hi):
    """sum_{k=lo}^{hi} A[k] * B[n-k]"""
    if hi < lo:
        return 0
    return sum(map(_mul, A[lo : hi + 1], B[n - lo : (n - hi - 1) if n - hi - 1 >= 0 else None : -1]))


def exact_xy(u_num, den, w, N, complex_mode, N0=8):
    """Scaled integer coefficients in tau = s/den.

    Real mode: PX[n] = Lam x_n den^n, PY[n] = Lam y_n den^n, PQ[n] = Lam^2 (X^2)_n den^n.
    Complex mode: each array is a pair (real parts, imaginary parts).  Every division is checked exact,
    and the recurrence is compared with the direct composition in degrees 7 and 8."""
    K = N // 4 + 1
    c = wp_coeffs_e0(K)
    Lam = 1
    for k in range(1, K + 1):
        Lam = lcm(Lam, c[k].denominator)
    W4 = w * den ** 4
    require(W4.denominator == 1, "w den^4 must be an integer")
    W4 = W4.numerator
    d = len(u_num) - 1
    X0, Y0 = direct_low(u_num, den, w, N0, complex_mode)
    if not complex_mode:
        U = [1] + [u_num[j] * den ** (j - 1) for j in range(1, d + 1)]
        U2 = [0] * (2 * d + 1)
        for i in range(d + 1):
            for j in range(d + 1):
                U2[i + j] += U[i] * U[j]
        V = [(1 - j) * U[j] for j in range(d + 1)]
        PX, PY, PQ = [0] * (N + 1), [0] * (N + 1), [0] * (N + 1)
        for n in range(N0 + 1):
            vx, vy = X0[n] * Lam * den ** n, Y0[n] * Lam * den ** n
            require(vx.denominator == 1 and vy.denominator == 1, "scaled low coefficients must be integers")
            PX[n], PY[n] = vx.numerator, vy.numerator
        for n in range(N0 + 1):
            PQ[n] = _conv(PX, PX, n, 0, n)
        for n in range(7, N + 1):
            kx, kv = min(n, 2 * d), min(n, d)
            r1 = sum(U2[k] * (2 - (n - k)) * PX[n - k] for k in range(1, kx + 1)) - 2 * sum(
                V[k] * PY[n - k] for k in range(1, kv + 1)
            )
            qp = _conv(PX, PX, n, 1, n - 1)
            r2 = (
                Lam * sum(U2[k] * (3 - (n - k)) * PY[n - k] for k in range(1, kx + 1))
                - 3 * qp
                - 3 * sum(V[k] * PQ[n - k] for k in range(1, kv + 1))
            )
            if 0 <= n - 4 <= d:
                r2 += 2 * Lam * Lam * W4 * V[n - 4]
            r1 *= Lam
            dd = (n - 6) * (n + 1) * Lam
            nx, ny = (n - 3) * r1 - 2 * r2, (n - 2) * r2 - 6 * r1
            require(nx % dd == 0 and ny % dd == 0, f"recurrence division at degree {n}")
            px, py = nx // dd, ny // dd
            if n <= N0:
                require(px == PX[n] and py == PY[n], f"recurrence against direct composition at degree {n}")
            PX[n], PY[n] = px, py
            PQ[n] = qp + 2 * Lam * px
        return Lam, PX, PY, PQ
    Ur = [1] + [u_num[j][0] * den ** (j - 1) for j in range(1, d + 1)]
    Ui = [0] + [u_num[j][1] * den ** (j - 1) for j in range(1, d + 1)]
    U2r, U2i = [0] * (2 * d + 1), [0] * (2 * d + 1)
    for i in range(d + 1):
        for j in range(d + 1):
            U2r[i + j] += Ur[i] * Ur[j] - Ui[i] * Ui[j]
            U2i[i + j] += Ur[i] * Ui[j] + Ui[i] * Ur[j]
    Vr = [(1 - j) * Ur[j] for j in range(d + 1)]
    Vi = [(1 - j) * Ui[j] for j in range(d + 1)]
    PXr, PXi, PYr, PYi, PQr, PQi = ([0] * (N + 1) for _ in range(6))
    for n in range(N0 + 1):
        for src, dr, di in ((X0, PXr, PXi), (Y0, PYr, PYi)):
            a, b = src[n].a * Lam * den ** n, src[n].b * Lam * den ** n
            require(a.denominator == 1 and b.denominator == 1, "scaled low coefficients must be integers")
            dr[n], di[n] = a.numerator, b.numerator
    for n in range(N0 + 1):
        PQr[n] = _conv(PXr, PXr, n, 0, n) - _conv(PXi, PXi, n, 0, n)
        PQi[n] = 2 * _conv(PXr, PXi, n, 0, n)
    for n in range(7, N + 1):
        kx, kv = min(n, 2 * d), min(n, d)
        r1r = r1i = ar = ai = br = bi = 0
        for k in range(1, kx + 1):
            f = 2 - (n - k)
            xr, xi = PXr[n - k], PXi[n - k]
            r1r += f * (U2r[k] * xr - U2i[k] * xi)
            r1i += f * (U2r[k] * xi + U2i[k] * xr)
            f = 3 - (n - k)
            yr, yi = PYr[n - k], PYi[n - k]
            ar += f * (U2r[k] * yr - U2i[k] * yi)
            ai += f * (U2r[k] * yi + U2i[k] * yr)
        for k in range(1, kv + 1):
            yr, yi = PYr[n - k], PYi[n - k]
            r1r -= 2 * (Vr[k] * yr - Vi[k] * yi)
            r1i -= 2 * (Vr[k] * yi + Vi[k] * yr)
            qr, qi = PQr[n - k], PQi[n - k]
            br += Vr[k] * qr - Vi[k] * qi
            bi += Vr[k] * qi + Vi[k] * qr
        qpr = _conv(PXr, PXr, n, 1, n - 1) - _conv(PXi, PXi, n, 1, n - 1)
        qpi = 2 * _conv(PXr, PXi, n, 1, n - 1)
        r2r, r2i = Lam * ar - 3 * qpr - 3 * br, Lam * ai - 3 * qpi - 3 * bi
        if 0 <= n - 4 <= d:
            r2r += 2 * Lam * Lam * W4 * Vr[n - 4]
            r2i += 2 * Lam * Lam * W4 * Vi[n - 4]
        r1r *= Lam
        r1i *= Lam
        dd = (n - 6) * (n + 1) * Lam
        vals = []
        for r1, r2 in ((r1r, r2r), (r1i, r2i)):
            nx, ny = (n - 3) * r1 - 2 * r2, (n - 2) * r2 - 6 * r1
            require(nx % dd == 0 and ny % dd == 0, f"recurrence division at degree {n}")
            vals.append((nx // dd, ny // dd))
        if n <= N0:
            require(
                vals[0][0] == PXr[n] and vals[1][0] == PXi[n] and vals[0][1] == PYr[n] and vals[1][1] == PYi[n],
                f"recurrence against direct composition at degree {n}",
            )
        PXr[n], PYr[n] = vals[0]
        PXi[n], PYi[n] = vals[1]
        PQr[n] = qpr + 2 * Lam * PXr[n]
        PQi[n] = qpi + 2 * Lam * PXi[n]
    return Lam, (PXr, PXi), (PYr, PYi), (PQr, PQi)


# The chart of W11-03 (BUILD): mu^4 = 251/100, u = 1 + sum a_j s^j, a_j = BUILD_A[j] / 10^8.
BUILD_A = [0, 1066693, -15750906, 15777553, -1613151, -14450213, 13660697, 5705486, 10276303, 4893750, -2424526]
BUILD_DEN = 10 ** 8
BUILD_W = Q(251, 100)
BUILD_BCD = (10262471, 64540391, 34999068)
BUILD_MAXIMA = [
    (4, Q(4999560225252647, 5000000000000000)),
    (4, Q(499980794622028265484273, 500000000000000000000000)),
    (9, Q(7499991746679977836983040220682961620364423, 7500000000000000000000000000000000000000000)),
]
BUILD_N = 255
# The chart of W11-04 (BREAK): mu^4 = 1199/500, P = 1 + sum p_j s^j, p_j = BREAK_P[j] / 1000.
BREAK_P = [None, (-39, 139), (-101, -194), (168, -58)]
BREAK_DEN = 1000
BREAK_W = Q(1199, 500)
BREAK_CONST = ((386, -447), (-525, -499), (-697, 1053))
BREAK_N = 260
RADIUS = Q(21, 20)


@lru_cache(maxsize=None)
def build_series():
    return exact_xy(BUILD_A, BUILD_DEN, BUILD_W, BUILD_N, False)


@lru_cache(maxsize=None)
def break_series():
    return exact_xy(BREAK_P, BREAK_DEN, BREAK_W, BREAK_N, True)


def witness_maxima_real(Lam, PX, PY, PQ, den, bcd, N):
    """Numerators N1 = X, N2 = Y - b s X, N3 = X^2 - c s Y - d s^2 X; the Laurent constant terms sit in
    numerator degrees 2, 3, 4 and are removed by the witness.  Returns (max |coefficient|, degree) and the
    largest coefficient in degrees 200..N."""
    b_num, c_num, d_num = bcd
    best, late = [(Q(0), None)] * 3, Q(0)
    for n in range(1, N + 1):
        scale = den ** n
        vals = (
            Q(PX[n], Lam * scale),
            Q(PY[n] - b_num * PX[n - 1], Lam * scale),
            Q(PQ[n] - Lam * c_num * PY[n - 1] - (Lam * d_num * den * PX[n - 2] if n >= 2 else 0), Lam * Lam * scale),
        )
        for i, (v, skip) in enumerate(zip(vals, (2, 3, 4))):
            if n == skip:
                continue
            if abs(v) > best[i][0]:
                best[i] = (abs(v), n)
            if n >= 200:
                late = max(late, abs(v))
    return best, late


def witness_maxima_complex(Lam, PX, PY, PQ, den, consts, cden, N):
    """Numerators N1 = X, N2 = Y + lam s X, N3 = X^2 + alp s Y + bet s^2 X with Gaussian constants over cden.
    Returns the exact maximal squared modulus per witness with its degree."""
    (PXr, PXi), (PYr, PYi), (PQr, PQi) = PX, PY, PQ
    lam, alp, bet = consts
    f = den // cden
    best = [(Q(0), None)] * 3
    for n in range(1, N + 1):
        sc = den ** n
        ar = PYr[n] + f * (lam[0] * PXr[n - 1] - lam[1] * PXi[n - 1])
        ai = PYi[n] + f * (lam[0] * PXi[n - 1] + lam[1] * PXr[n - 1])
        br = PQr[n] + Lam * f * (alp[0] * PYr[n - 1] - alp[1] * PYi[n - 1])
        bi = PQi[n] + Lam * f * (alp[0] * PYi[n - 1] + alp[1] * PYr[n - 1])
        if n >= 2:
            br += Lam * f * den * (bet[0] * PXr[n - 2] - bet[1] * PXi[n - 2])
            bi += Lam * f * den * (bet[0] * PXi[n - 2] + bet[1] * PXr[n - 2])
        vals = (
            Q(PXr[n] ** 2 + PXi[n] ** 2, (Lam * sc) ** 2),
            Q(ar * ar + ai * ai, (Lam * sc) ** 2),
            Q(br * br + bi * bi, (Lam * Lam * sc) ** 2),
        )
        for i, (v, skip) in enumerate(zip(vals, (2, 3, 4))):
            if n != skip and v > best[i][0]:
                best[i] = (v, n)
    return best


# --------------------------------------------------------------------------
# Certified circle sampling: zero counts, modulus bounds, pointwise Cauchy majorant
# --------------------------------------------------------------------------
FP = 10 ** 18


def _up(x):
    return -((-x.numerator * FP) // x.denominator)


def _dn(x):
    return (x.numerator * FP) // x.denominator


def _mul_up(a, b):
    return -((-a * b) // FP)


def _div_up(a, b):
    return -((-a * FP) // b)


def circle_points(n):
    """Exact points (A + iB)/C of the unit circle in counter-clockwise order, 4n of them.  Consecutive
    points are at angular distance at most 2/n, so every circle point is within 1/n of a sample."""
    pts = []
    for sign in (1, -1):
        for k in range(-n, n + 1):
            if sign == -1 and abs(k) == n:
                continue
            pts.append((sign * (n * n - k * k), sign * 2 * n * k, n * n + k * k))
    return pts


def certified_circle(coef, den_u, complex_mode, w, R, n, mu_c, lam_c, lam_lo, lam_hi, consts, T4_up):
    """Certificate on |s| = R for the chart z = mu s / u(s) with u = 1 + sum coef[j]/den_u s^j.

    Separators D_j = mu s - i^j lam u(s) vanish exactly where z meets one of the four nearest periods.
    They are evaluated at the rational centres (mu_c, lam_c); the true ones differ by at most delta on the
    closed disc.  Lipschitz constants turn the 4n exact samples into bounds valid on the whole circle.
    The pointwise majorant uses wp(z) = z^-2 + sum_near (z-w)^-2 + far part, where the sum of w^-2 over
    the four nearest periods vanishes and, pairing w with -w,
        |far part of wp| <= rho^2 (3-kappa)/(1-kappa)^2 S4,  |far part of wp'|/2 <= rho (3+kappa)/(1-kappa)^3 S4,
    for |z| <= rho, kappa = rho^2/(2 lam^2), S4 >= the sum of |w|^-4 over the remaining periods."""
    Rn, Rd = R.numerator, R.denominator
    d = len(coef) - 1
    if complex_mode:
        cr = [den_u] + [c[0] for c in coef[1:]]
        ci = [0] + [c[1] for c in coef[1:]]
        absc = [Q(1)] + [sqrt_bounds(Q(c[0] ** 2 + c[1] ** 2, den_u ** 2), 20)[1] for c in coef[1:]]
    else:
        cr = [den_u] + list(coef[1:])
        ci = [0] * (d + 1)
        absc = [Q(1)] + [Q(abs(c), den_u) for c in coef[1:]]
    mu_lo, mu_hi = fourth_root_bounds(w)
    e_mu = max(abs(mu_hi - mu_c), abs(mu_lo - mu_c))
    e_lam = max(abs(lam_hi - lam_c), abs(lam_lo - lam_c))
    U_sup = sum(absc[j] * R ** j for j in range(d + 1))
    L_u = sum(j * absc[j] * R ** (j - 1) for j in range(1, d + 1))
    L_D = mu_c + lam_c * L_u
    h = R / n
    delta = e_mu * R + e_lam * U_sup
    eu, eDc, eD = _up(L_u * h), _up(L_D * h), _up(L_D * h + delta)
    mn_, md_, ln_, ld_ = mu_c.numerator, mu_c.denominator, lam_c.numerator, lam_c.denominator
    FP2 = FP * FP
    samples, Uvals, Dvals = [], [], [[], [], [], []]
    for A, B, C in circle_points(n):
        nr, ni, dnm = Rn * A, Rn * B, Rd * C
        ar, ai, pw = cr[d], ci[d], 1
        for j in range(d - 1, -1, -1):
            pw *= dnm
            ar, ai = ar * nr - ai * ni + cr[j] * pw, ar * ni + ai * nr + ci[j] * pw
        Uden = den_u * pw
        Uvals.append((ar, ai))
        uv = isqrt((ar * ar + ai * ai) * FP2 // (Uden * Uden))
        base = mn_ * ld_ * den_u * (pw // dnm)
        br, bi = base * nr, base * ni
        k = ln_ * md_
        lr, li = k * ar, k * ai
        Dden2 = (md_ * ld_ * Uden) ** 2
        dv = []
        for j, (xr, xi) in enumerate(((lr, li), (-li, lr), (-lr, -li), (li, -lr))):
            vr, vi = br - xr, bi - xi
            Dvals[j].append((vr, vi))
            dv.append(isqrt((vr * vr + vi * vi) * FP2 // Dden2))
        samples.append((uv, dv))
    u_min = min(s[0] for s in samples)
    u_max = max(s[0] for s in samples) + 1
    d_min = [min(s[1][j] for s in samples) for j in range(4)]
    require(u_min > 2 * eu, "sampling too coarse for the winding number of u")
    require(all(x > 2 * eDc for x in d_min), "sampling too coarse for the winding numbers of the separators")
    require(all(_up(delta) < x - eDc for x in d_min), "the perturbation must stay below the separators")
    out = {
        "samples": len(samples),
        "u_lo": Q(u_min - eu, FP),
        "u_hi": Q(u_max + eu, FP),
        "sep_centre": [Q(x - eDc, FP) for x in d_min],
        "sep_true": [Q(x - eD, FP) for x in d_min],
        "delta": delta,
        "wind_u": polygon_winding(Uvals),
        "wind_D": [polygon_winding(v) for v in Dvals],
        "mu_hi": mu_hi,
    }
    out["zmax"] = mu_hi * R / out["u_lo"]
    require(out["zmax"] ** 2 < 2 * lam_lo ** 2, "z must stay inside the disc of radius sqrt(2) lam")
    S4 = _up(T4_up / lam_lo ** 4)
    Om2 = _dn(2 * lam_lo * lam_lo)
    muR, mu2R2, mu3R3 = _up(mu_hi * R), _up(mu_hi ** 2 * R ** 2), _up(mu_hi ** 3 * R ** 3)
    bR, cR, dR2 = _up(consts[0] * R), _up(consts[1] * R), _up(consts[2] * R * R)
    M = [0, 0, 0]
    for uv, dv in samples:
        u_hi, u_lo = uv + 1 + eu, uv - eu
        rho = _div_up(muR, u_lo)
        rho2 = _mul_up(rho, rho)
        kap = _div_up(rho2, Om2)
        require(kap < FP, "kappa must be below one")
        om = FP - kap
        om2 = om * om // FP
        om3 = om2 * om // FP
        F = _mul_up(_mul_up(rho2, _div_up(3 * FP - kap, om2)), S4)
        G = _mul_up(_mul_up(rho, _div_up(3 * FP + kap, om3)), S4)
        s2 = s3 = 0
        for x in dv:
            i1 = _div_up(FP, x - eD)
            i2 = _mul_up(i1, i1)
            s2 += i2
            s3 += _mul_up(i2, i1)
        uh2 = _mul_up(u_hi, u_hi)
        uh3 = _mul_up(uh2, u_hi)
        Xh = uh2 + _mul_up(mu2R2, _mul_up(uh2, s2) + F)
        Yh = uh3 + _mul_up(mu3R3, _mul_up(uh3, s3) + G)
        M[0] = max(M[0], Xh)
        M[1] = max(M[1], Yh + _mul_up(bR, Xh))
        M[2] = max(M[2], _mul_up(Xh, Xh) + _mul_up(cR, Yh) + _mul_up(dR2, Xh))
    out["majorant"] = [Q(m, FP) for m in M]
    return out


@lru_cache(maxsize=None)
def build_circle():
    lat, _agm, _bin, t4_up = lambda_enclosures()
    consts = tuple(Q(v, BUILD_DEN) for v in BUILD_BCD)
    return certified_circle(
        BUILD_A, BUILD_DEN, False, BUILD_W, RADIUS, 1500, Q(125869, 100000), Q(441, 200), lat[0], lat[1], consts, t4_up
    )


@lru_cache(maxsize=None)
def break_circle():
    lat, agm, _bin, t4_up = lambda_enclosures()
    consts = tuple(sqrt_bounds(Q(a * a + b * b, 10 ** 6), 12)[1] for a, b in BREAK_CONST)
    mu_lo, _ = fourth_root_bounds(BREAK_W)
    P12 = 10 ** 12
    mu_c = Q(round(mu_lo * P12), P12)
    lam_c = Q(round(agm[0] * P12), P12)
    return certified_circle(
        BREAK_P, BREAK_DEN, True, BREAK_W, RADIUS, 500, mu_c, lam_c, lat[0], lat[1], consts, t4_up
    )


# --------------------------------------------------------------------------
# 11a1 : y^2 + y = x^3 - x^2 - 10x - 20
#   t = -x/y, -1/y = t^3 V, V = 1 - t^2 V + (t^3 - 10 t^4) V^2 - 20 t^6 V^3, W = 1/V
# --------------------------------------------------------------------------
D_11A1 = [79, 20, 138, -316, 3519, 860, 10380]


@lru_cache(maxsize=None)
def ell11_series(N=331):
    V, V2, V3 = [0] * (N + 1), [0] * (N + 1), [0] * (N + 1)
    V[0] = V2[0] = V3[0] = 1
    for n in range(1, N + 1):
        v = 0
        if n >= 2:
            v -= V[n - 2]
        if n >= 3:
            v += V2[n - 3]
        if n >= 4:
            v -= 10 * V2[n - 4]
        if n >= 6:
            v -= 20 * V3[n - 6]
        V[n] = v
        V2[n] = sum(map(_mul, V[: n + 1], V[n::-1]))
        V3[n] = sum(map(_mul, V2[: n + 1], V[n::-1]))
    W = [0] * (N + 1)
    W[0] = 1
    for n in range(1, N + 1):
        W[n] = -sum(V[k] * W[n - k] for k in range(1, n + 1))
    W2 = [sum(map(_mul, W[: n + 1], W[n::-1])) for n in range(N + 1)]
    return V, W, W2


def wp_c(g2, g3, K):
    """c_k = coefficient of z^(2k-2) in wp for general (g2, g3), k = 2..K."""
    c = {2: Q(g2) / 20, 3: Q(g3) / 28}
    for n in range(4, K + 1):
        c[n] = Q(3, (2 * n + 1) * (n - 3)) * sum(c[m] * c[n - m] for m in range(2, n - 1))
    return c


# --------------------------------------------------------------------------
# Rational power series for the formal exponentials
# --------------------------------------------------------------------------
def smul(a, b, N):
    r = [Q(0)] * (N + 1)
    for i, ai in enumerate(a[: N + 1]):
        if ai == 0:
            continue
        for j, bj in enumerate(b[: N + 1 - i]):
            if bj:
                r[i + j] += ai * bj
    return r


def sinv(a, N):
    a0 = a[0]
    r = [Q(1) / a0] + [Q(0)] * N
    for n in range(1, N + 1):
        r[n] = -sum(a[k] * r[n - k] for k in range(1, min(n, len(a) - 1) + 1)) / a0
    return r


def wp_series(g2, g3, N):
    """(P, Pp) with wp = z^-2 P(z), wp' = z^-3 Pp(z) to degree N."""
    c = wp_c(g2, g3, max(3, N // 2 + 1))
    P, Pp = [Q(0)] * (N + 1), [Q(0)] * (N + 1)
    P[0], Pp[0] = Q(1), Q(-2)
    for n, cn in c.items():
        if 2 * n <= N:
            P[2 * n], Pp[2 * n] = cn, (2 * n - 2) * cn
    return P, Pp


def formal_exp_e0(N):
    """t0 = -x/y = -2 wp / wp' with (g2, g3) = (8, 0), as a series in z."""
    P, Pp = wp_series(8, 0, N)
    return [Q(0)] + [-2 * v for v in smul(P, sinv(Pp, N), N)[:N]]


def formal_exp_11a1(N):
    """x = wp + 1/3, 2y + 1 = wp', (g2, g3) = (124/3, 2501/27); t = -2 (wp + 1/3) / (wp' - 1)."""
    M = N + 3
    P, Pp = wp_series(Q(124, 3), Q(2501, 27), M)
    num, den = list(P), list(Pp)
    num[2] += Q(1, 3)
    den[3] -= 1
    return ([Q(0)] + [-2 * v for v in smul(num, sinv(den, M), M)[:M]])[: N + 1]


def spow(a, k, N):
    r = [Q(1)] + [Q(0)] * N
    for _ in range(k):
        r = smul(r, a, N)
    return r


# --------------------------------------------------------------------------
# Point counts
# --------------------------------------------------------------------------
def legendre_table(p):
    t = [-1] * p
    t[0] = 0
    for i in range(1, p):
        t[i * i % p] = 1
    return t


def trace_11a1(p):
    if p == 2:
        return p - sum((y * y + y - x ** 3 + x * x + 10 * x + 20) % p == 0 for x in range(p) for y in range(p))
    chi = legendre_table(p)
    return -sum(chi[(1 + 4 * (x ** 3 - x * x - 10 * x - 20)) % p] for x in range(p))


def trace_e0(p):
    chi = legendre_table(p)
    return -sum(chi[(x ** 3 - 2 * x) % p] for x in range(p))


@lru_cache(maxsize=None)
def supersingular_data():
    ps = primes_upto(1200)
    t11 = {p: trace_11a1(p) for p in ps if p != 11}
    t0 = {p: trace_e0(p) for p in ps if p != 2}
    ss11 = [p for p in ps if p != 11 and t11[p] % p == 0]
    ss0 = [p for p in ps if p != 2 and t0[p] % p == 0]
    return ps, t11, t0, ss11, ss0


# --------------------------------------------------------------------------
# The quintic F = T^5 - T^4 - 18 T^3 - 15 T^2 + 13 T + 3, disc 41959^2
# --------------------------------------------------------------------------
QUINTIC = [3, 13, -15, -18, -1, 1]
QUINTIC_D = [13, -30, -54, -4, 5]
SQRT_DISC = 41959


def pmulmod(a, b, m):
    """Product in (Z/m)[T]/F of two length-5 coefficient lists."""
    r = [0] * 9
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] += ai * bj
    for k in range(8, 4, -1):
        c = r[k]
        if c:
            r[k - 1] += c
            r[k - 2] += 18 * c
            r[k - 3] += 15 * c
            r[k - 4] -= 13 * c
            r[k - 5] -= 3 * c
    return [x % m for x in r[:5]]


def ppow(a, e, m):
    r = [1, 0, 0, 0, 0]
    while e:
        if e & 1:
            r = pmulmod(r, a, m)
        a = pmulmod(a, a, m)
        e >>= 1
    return r


def pcompose(a, b, m):
    """a(b(T)) in (Z/m)[T]/F."""
    r = [a[4] % m, 0, 0, 0, 0]
    for k in range(3, -1, -1):
        r = pmulmod(r, b, m)
        r[0] = (r[0] + a[k]) % m
    return r


def peval(poly, a, m):
    r = [poly[-1] % m, 0, 0, 0, 0]
    for c in reversed(poly[:-1]):
        r = pmulmod(r, a, m)
        r[0] = (r[0] + c) % m
    return r


def pinv(a, p, m):
    """Inverse in (Z/m)[T]/F for m = p or p^2: linear algebra modulo p, then one Newton step."""
    cols = [pmulmod(a, [1 if i == j else 0 for i in range(5)], p) for j in range(5)]
    Mx = [[cols[j][i] for j in range(5)] + [1 if i == 0 else 0] for i in range(5)]
    for c in range(5):
        piv = next((r for r in range(c, 5) if Mx[r][c] % p), None)
        require(piv is not None, "element is not invertible")
        Mx[c], Mx[piv] = Mx[piv], Mx[c]
        inv = pow(Mx[c][c], -1, p)
        Mx[c] = [v * inv % p for v in Mx[c]]
        for r in range(5):
            if r != c and Mx[r][c]:
                f = Mx[r][c]
                Mx[r] = [(v - f * w_) % p for v, w_ in zip(Mx[r], Mx[c])]
    x = [Mx[i][5] for i in range(5)]
    if m != p:
        ax = pmulmod(a, x, m)
        x = pmulmod(x, [(2 - ax[0]) % m] + [(-v) % m for v in ax[1:]], m)
    require(pmulmod(a, x, m) == [1, 0, 0, 0, 0], "inverse check")
    return x


def vandermonde(its, m):
    v = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            v = pmulmod(v, [(x - y) % m for x, y in zip(its[i], its[j])], m)
    return v


def frob_lift(p):
    """Hensel lift of T^p mod (p, F) to a root of F modulo p^2, its iterates by composition and the
    oriented Vandermonde product."""
    m = p * p
    a = ppow([0, 1, 0, 0, 0], p, p)
    corr = pmulmod(peval(QUINTIC, a, m), pinv(peval(QUINTIC_D, a, m), p, m), m)
    at = [(x - y) % m for x, y in zip(a, corr)]
    require(peval(QUINTIC, at, m) == [0] * 5, "lift must be a root of F modulo p^2")
    require([x % p for x in at] == a, "lift must reduce to T^p")
    its = [[0, 1, 0, 0, 0], at]
    for _ in range(4):
        its.append(pcompose(its[-1], at, m))
    require(its[5] == [0, 1, 0, 0, 0], "fifth iterate must be the identity")
    v = vandermonde(its[:5], m)
    require(v[1:] == [0, 0, 0, 0], "oriented product must be a scalar")
    return at, v[0], its[:5]


def frob_class(p):
    """Class label among 1, 2, 3, 5A, 5B of Frobenius at an unramified odd prime p."""
    a = ppow([0, 1, 0, 0, 0], p, p)
    cols = []
    for j in range(5):
        e = [1 if i == j else 0 for i in range(5)]
        img = pcompose(e, a, p) if j else [1, 0, 0, 0, 0]
        img[j] = (img[j] - 1) % p
        cols.append(img)
    Mx = [[cols[j][i] for j in range(5)] for i in range(5)]
    rank = 0
    for c in range(5):
        piv = next((r for r in range(rank, 5) if Mx[r][c] % p), None)
        if piv is None:
            continue
        Mx[rank], Mx[piv] = Mx[piv], Mx[rank]
        inv = pow(Mx[rank][c], -1, p)
        Mx[rank] = [v * inv % p for v in Mx[rank]]
        for r in range(5):
            if r != rank and Mx[r][c]:
                f = Mx[r][c]
                Mx[r] = [(v - f * w_) % p for v, w_ in zip(Mx[r], Mx[rank])]
        rank += 1
    orbits = 5 - rank
    if orbits == 5:
        return "1"
    if orbits == 3:
        return "2" if pcompose(a, a, p) == [0, 1, 0, 0, 0] else "3"
    require(orbits == 1, f"unexpected orbit count at {p}")
    its = [[0, 1, 0, 0, 0], a]
    for _ in range(3):
        its.append(pcompose(its[-1], a, p))
    v = vandermonde(its, p)
    require(v[1:] == [0, 0, 0, 0], "oriented product must be a scalar")
    if v[0] == SQRT_DISC % p:
        return "5A"
    require(v[0] == (-SQRT_DISC) % p, "oriented product must be +-41959")
    return "5B"


@lru_cache(maxsize=None)
def quintic_lifts():
    out = {}
    for p in (5, 7, 11):
        at, v, _ = frob_lift(p)
        out[p] = (tuple(at), v, v * pow(SQRT_DISC, -1, p * p) % (p * p))
    return out


# --------------------------------------------------------------------------
# A5 as permutations
# --------------------------------------------------------------------------
def _compose(p, q):
    return tuple(p[i] for i in q)


def _inverse(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def _parity(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2


def _cycle_type(p):
    seen, t = set(), []
    for i in range(len(p)):
        if i not in seen:
            n, j = 0, i
            while j not in seen:
                seen.add(j)
                j = p[j]
                n += 1
            t.append(n)
    return tuple(sorted(t))


# --------------------------------------------------------------------------
# Stage w11_03 : BUILD
# --------------------------------------------------------------------------
def w03_custody():
    status, texts = custody(["w11_03_response", "w11_03_prompt", "lean_spec"])
    n = literals(texts["lean_spec"], LEAN_CLAUSES, "archive predicates")
    text = texts["w11_03_response"]
    if text is not None:
        m = re.search(r"10\^8\(a_1,\\ldots,a_\{10\}\)=\{\}&\(\s*(.*?)\)\.", text, re.S)
        require(m is not None, "chart coefficients not found in the BUILD response")
        require([int(v) for v in re.findall(r"-?\d+", m.group(1))] == BUILD_A[1:], "chart coefficients differ")
        n += 1
    items = [r"\frac{251}{100}", "10262471", "64540391", "34999068", "125869", r"\frac{441}{200}"]
    items += [str(v.numerator) for _, v in BUILD_MAXIMA] + [str(v.denominator) for _, v in BUILD_MAXIMA]
    items += ["7507760400", "656333161", "462151683000", "12633057289", "524465", r"\frac{1875}{14641}"]
    items += ["45717319915255921", r"\frac{3717}{3700}", "1874161", "39357381", "662280192", "2997781504"]
    items += ["90749", "148225", "57476", "14369", "2^{1664}3^{496}5^{192}251^{96}", "8748s^{12}"]
    n += literals(text, items, "BUILD response")
    return {"custody": status, "literals_tied": n}


def w03_t1_exact():
    Lam, PX, PY, PQ = build_series()
    best, late = witness_maxima_real(Lam, PX, PY, PQ, BUILD_DEN, BUILD_BCD, BUILD_N)
    for (deg, val), (got, got_deg) in zip(BUILD_MAXIMA, best):
        require(got == val and got_deg == deg, "an extremal coefficient differs from the BUILD table")
        require(got < 1, "an exact coefficient reaches one")
    require(late < Q(1, 10 ** 4), "coefficients in degrees 200..255 must be below 10^-4")
    require(BUILD_W > Q(5, 2), "mu^4 must exceed 5/2")
    require(BUILD_A[1] != 0 and any(BUILD_A[j] for j in (1, 3, 5, 7, 9)), "the chart is neither even nor equivariant")
    return {
        "t1_mu4": fr(BUILD_W),
        "t1_exact_degrees": BUILD_N,
        "t1_maxima": [[deg, float(val)] for deg, val in BUILD_MAXIMA],
        "t1_late_max_200_255": float(late),
    }


def w03_t1_tail():
    lat, agm, binomial, t4_up = lambda_enclosures()
    R = RADIUS
    for lo, hi in (lat, agm, binomial):
        require(Q(11, 5) < lo and hi < Q(221, 100), "period enclosure 11/5 < lam < 221/100")
    cert = build_circle()
    # the constants stated in the response
    require(Q(14, 25) < cert["u_lo"] and cert["u_hi"] < Q(31, 20), "14/25 < |u| < 31/20 on the circle")
    require(min(cert["sep_centre"]) > Q(1, 5), "centre separators exceed 1/5")
    require(cert["delta"] < Q(1, 100), "boundary perturbation below 1/100")
    require(min(cert["sep_true"]) > Q(19, 100), "true separators exceed 19/100")
    require(cert["wind_u"] == 0 and cert["wind_D"] == [0, 0, 0, 0], "u and the separators have no zero in the disc")
    require(cert["zmax"] < Q(12, 5), "|z| < 12/5")
    require(Q(77, 25) ** 2 < 2 * lat[0] ** 2, "far periods have modulus above 77/25")
    require(t4_up <= 3 and t4_up / lat[0] ** 4 <= Q(1875, 14641), "far lattice sum at most 1875/14641")
    # exact Schur-Cohn recursions, independently of the sampling
    mu0, lam0 = Q(125869, 100000), Q(441, 200)
    u = [Q(1)] + [Q(a, BUILD_DEN) for a in BUILD_A[1:]]
    plus = [lam0 * c for c in u]
    plus[1] += mu0
    minus = [lam0 * c for c in u]
    minus[1] -= mu0
    quad = [Q(0)] * 21
    for i, a in enumerate(u):
        for j, b in enumerate(u):
            quad[i + j] += lam0 * lam0 * a * b
    quad[2] += mu0 * mu0
    for name, poly in (("u", u), ("lam0 u + mu0 s", plus), ("lam0 u - mu0 s", minus), ("lam0^2 u^2 + mu0^2 s^2", quad)):
        require(schur_cohn_zero_free(scaled([(c, 0) for c in poly], R)), f"Schur-Cohn: {name} has no zero in the disc")
    # the far-field constants and the circle bound of the response
    rho, omega, S4 = Q(12, 5), Q(77, 25), Q(1875, 14641)
    kap = rho ** 2 / omega ** 2
    far_wp = rho ** 2 * (3 - kap) / (1 - kap) ** 2 * S4
    far_dwp = 2 * rho * (3 + kap) / (1 - kap) ** 3 * S4
    require(far_wp == Q(7507760400, 656333161) and far_wp < 12, "far part of wp")
    require(far_dwp == Q(462151683000, 12633057289) and far_dwp < 37, "far part of wp'")
    mu = cert["mu_hi"]
    ub, sep = Q(31, 20), Q(19, 100)
    Xb = ub ** 2 + mu ** 2 * R ** 2 * (4 * ub ** 2 / sep ** 2 + far_wp)
    Yb = ub ** 3 + mu ** 3 * R ** 3 * (4 * ub ** 3 / sep ** 3 + far_dwp / 2)
    require(Xb < 500 and Yb < 5300, "|X| < 500 and |Y| < 5300 on the circle")
    b, c, d = (Q(v, BUILD_DEN) for v in BUILD_BCD)
    M_resp = Q(524465, 2)
    require(max(500, 5300 + b * R * 500, 500 ** 2 + c * R * 5300 + d * R * R * 500) <= M_resp, "common circle bound")
    require(M_resp < R ** 256, "M < (21/20)^256")
    # the pointwise majorant of this audit
    require(max(cert["majorant"]) < R ** (BUILD_N + 1), "pointwise majorant below (21/20)^256")
    require(max(cert["majorant"]) < 1000, "pointwise majorant is far below the response bound")
    return {
        "lam_lattice": [float(lat[0]), float(lat[1])],
        "lam_agm_30_digits": "2." + str(agm[0].numerator * 10 ** 30 // agm[0].denominator)[1:],
        "lam_binomial": [float(binomial[0]), float(binomial[1])],
        "far_lattice_sum_T4_upper": float(t4_up),
        "t1_circle_samples": cert["samples"],
        "t1_u_range": [float(cert["u_lo"]), float(cert["u_hi"])],
        "t1_sep_centre_min": float(min(cert["sep_centre"])),
        "t1_sep_true_min": float(min(cert["sep_true"])),
        "t1_perturbation": float(cert["delta"]),
        "t1_zmax": float(cert["zmax"]),
        "t1_response_bounds_X_Y": [float(Xb), float(Yb)],
        "t1_pointwise_majorant": [float(m) for m in cert["majorant"]],
        "t1_cauchy_threshold": float(R ** 256),
    }


def w03_twin_and_global():
    res = {}
    # nonreal twin u_c(s) = u(is): X_c(s) = X(is), Y_c(s) = Y(is)
    ip = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    Ac = [None] + [(BUILD_A[j] * ip[j % 4][0], BUILD_A[j] * ip[j % 4][1]) for j in range(1, 11)]
    N = 60
    LamC, CX, CY, _ = exact_xy(Ac, BUILD_DEN, BUILD_W, N, True)
    Lam, PX, PY, _ = exact_xy(BUILD_A, BUILD_DEN, BUILD_W, N, False)
    require(LamC == Lam, "twin scaling")
    for n in range(N + 1):
        e = ip[n % 4]
        require((CX[0][n], CX[1][n]) == (PX[n] * e[0], PX[n] * e[1]), "twin: X_c(s) = X(is)")
        require((CY[0][n], CY[1][n]) == (PY[n] * e[0], PY[n] * e[1]), "twin: Y_c(s) = Y(is)")
    I = GQ(0, 1)
    b, c, d = (Q(v, BUILD_DEN) for v in BUILD_BCD)
    # with sigma = i s:  b_c s = b sigma,  c_c s = c sigma,  d_c s^2 = d sigma^2
    require((I * b) * (-I) == b and (I * c) * (-I) == c and GQ(-d) * (-I) * (-I) == d, "twin witness constants")
    res["twin_degrees"] = N
    # dyadic model through the 3-torsion point (r, beta): Y^2 + a1 XY + a3 Y = X^3
    r, be, al, a, X, Y = sp.symbols("r beta alpha a X Y")
    quart = 3 * r ** 4 - 12 * r ** 2 - 4
    lhs = sp.expand(
        (a ** 3 * Y + al * a ** 2 * X + be) ** 2
        - (a ** 2 * X + r) ** 3
        + 2 * (a ** 2 * X + r)
        - a ** 6 * (Y ** 2 + (2 * al / a) * X * Y + (2 * be / a ** 3) * Y - X ** 3)
    )
    target = sp.expand(a ** 4 * (al ** 2 - 3 * r) * X ** 2 + a ** 2 * (2 * al * be - 3 * r ** 2 + 2) * X + be ** 2 - r ** 3 + 2 * r)
    require(sp.expand(lhs - target) == 0, "change of variables to the dyadic model")
    # alpha^2 = 3r follows from 2 alpha beta = 3r^2 - 2, beta^2 = r^3 - 2r and the quartic
    require(sp.rem(sp.expand((3 * r ** 2 - 2) ** 2 - 12 * r * (r ** 3 - 2 * r)), quart, r) == 0, "alpha^2 = 3r")
    # invariants: a1 = 2 alpha / a, a3 = 2 beta / a^3, a^4 = 8
    #   Delta = a3^3 (a1^3 - 27 a3) = 16 (4 (alpha beta)^3 - 27 beta^4) / a^12
    ab = (3 * r ** 2 - 2) / 2
    require(sp.rem(sp.expand(4 * ab ** 3 - 27 * (r ** 3 - 2 * r) ** 2), quart, r) == 32, "Delta numerator")
    require(Q(16 * 32, 8 ** 3) == 1, "Delta = 1")
    #   c4 = a1^4 - 24 a1 a3 = (16 alpha^4 - 96 alpha beta)/a^4, alpha^4 = 9 r^2
    require(sp.rem(sp.expand(16 * 9 * r ** 2 - 96 * ab), quart, r) == 96 and Q(96, 8) == 12, "c4 = 12")
    #   c6 = -a1^6 + 36 a1^3 a3 - 216 a3^2 = (-64 alpha^6 + 576 alpha^3 beta - 864 beta^2)/a^6
    c6n = -64 * 27 * r ** 3 + 576 * 3 * r * ab - 864 * (r ** 3 - 2 * r)
    require(sp.expand(c6n) == 0, "c6 = 0")
    require(Q(96, 2 ** 3) == 12 and Q(512, 2 ** 9) == 1, "scaling of c4 = 96 and Delta = 512 by a = 2^(3/4)")
    # dyadic valuations, v(2) = 1: Newton polygon of 3r^4 - 12r^2 - 4 has the single slope -1/2
    pts = [(0, vp_int(4, 2)), (2, vp_int(12, 2)), (4, vp_int(3, 2))]
    require(pts == [(0, 2), (2, 2), (4, 0)] and Q(pts[1][1]) > Q(pts[0][1] + pts[2][1], 2), "v(r) = 1/2")
    v_r = Q(1, 2)
    require(sp.rem(sp.expand((r ** 2 - 2) ** 2), quart, r) == sp.Rational(16, 3), "(r^2 - 2)^2 = 16/3")
    v_beta = (v_r + Q(vp_frac(Q(16, 3), 2), 2)) / 2
    v_alpha = (vp_frac(Q(3), 2) + v_r) / 2
    v_a1, v_a3 = 1 + v_alpha - Q(3, 4), 1 + v_beta - Q(9, 4)
    require((v_beta, v_alpha, v_a1, v_a3) == (Q(5, 4), Q(1, 4), Q(1, 2), Q(0)), "dyadic valuations")
    # cross-check on integral equations: A = a1^4 = 18 r^2 and B = a3^4 = r^2/6
    rho = sp.Symbol("rho")
    qr = 3 * rho ** 2 - 12 * rho - 4
    require(sp.expand((18 * rho) ** 2 - 72 * (18 * rho) - 432 - 108 * qr) == 0, "A^2 - 72A - 432 = 0")
    require(sp.expand(27 * (rho / 6) ** 2 - 18 * (rho / 6) - 1 - qr / 4) == 0, "27B^2 - 18B - 1 = 0")
    require([vp_int(v, 2) for v in (432, 72, 1)] == [4, 3, 0], "both roots A have valuation 2, so v(a1) = 1/2")
    require([vp_int(v, 2) for v in (1, 18, 27)] == [0, 1, 0], "both roots B are units, so v(a3) = 0")
    # V = 1 + a1 tau V + a3 tau^3 V^2 from tau = -X/Y, -1/Y = tau^3 V
    tau, V = sp.symbols("tau V")
    a1, a3 = sp.symbols("a1 a3")
    Xs, Ys = 1 / (tau ** 2 * V), -1 / (tau ** 3 * V)
    eq = sp.together(Ys ** 2 + a1 * Xs * Ys + a3 * Ys - Xs ** 3)
    require(sp.expand(sp.numer(eq) + (V - 1 - a1 * tau * V - a3 * tau ** 3 * V ** 2)) == 0
            or sp.expand(sp.numer(eq) - (V - 1 - a1 * tau * V - a3 * tau ** 3 * V ** 2)) == 0, "dyadic V equation")
    # field degree and the conservative discriminant bound
    x = sp.Symbol("x")
    d1 = abs(int(sp.discriminant(x ** 4 - 25100, x)))
    d2 = abs(int(sp.discriminant(x ** 4 - 2, x)))
    d3 = abs(int(sp.discriminant(x ** 4 - 36 * x ** 2 - 108, x)))
    nrel = abs(12 ** 4 * (-108) * 432 ** 2)
    require(d1 ** 32 * d2 ** 32 * d3 ** 32 * nrel ** 16 == 2 ** 1664 * 3 ** 496 * 5 ** 192 * 251 ** 96, "discriminant bound")
    require(4 * 4 * 4 * 2 == 128, "degree bound")
    # heights
    mpmath.mp.dps = 30
    log = mpmath.log
    h_low = -log(mpmath.mpf(529) / 96) / 4 - 3 * log(2) / 4
    h_old = -log(mpmath.mpf(15) / 4) / 8 - 3 * log(2) / 4
    h_new = -log(mpmath.mpf(251) / 100) / 4 - 3 * log(2) / 4
    h_supplied = -log(mpmath.mpf(1199) / 500) / 4 - 3 * log(2) / 4
    for val, txt in ((h_low, "-0.9465204455"), (h_old, "-0.6850798654"), (h_new, "-0.7499310737")):
        require(mpmath.nstr(val, 10) == txt, f"T3 constant {txt}")
    require(h_low < h_new < h_supplied < h_old, "height witnesses are ordered")
    area = mpmath.gamma(mpmath.mpf(1) / 4) ** 4 / (8 * mpmath.sqrt(2) * mpmath.pi)
    agm = lambda_enclosures()[1]
    require(abs(area - (mpmath.mpf(agm[0].numerator) / agm[0].denominator) ** 2) < mpmath.mpf(10) ** -25, "area constant = lam^2")
    res.update(
        height_lower_bound=float(h_low),
        height_witness_new=float(h_new),
        height_witness_supplied_1199_500=float(h_supplied),
        height_witness_linear=float(h_old),
        forms_constant=float(-log(area) / 2 - 2 * log(2)),
    )
    return res


def w03_ell11():
    # discriminant of W^3 - (1+t^2) W^2 + (t^3 - 10 t^4) W - 20 t^6
    t, W = sp.symbols("t W")
    cubic = W ** 3 - (1 + t ** 2) * W ** 2 + (t ** 3 - 10 * t ** 4) * W - 20 * t ** 6
    Dt = sum(c * t ** k for k, c in enumerate(D_11A1))
    require(sp.expand(sp.discriminant(cubic, W) + t ** 6 * Dt) == 0, "discriminant = -t^6 D(t)")
    r = Q(3717, 10000)
    Dc = [(c, 0) for c in D_11A1]
    require(schur_cohn_zero_free(scaled(Dc, r)), "Schur-Cohn: D has no zero in |t| <= 3717/10000")
    L = sum(k * abs(c) * r ** (k - 1) for k, c in enumerate(D_11A1) if k)
    require(winding_adaptive(Dc, r, L) == 0, "winding number of D on |t| = 3717/10000")
    r2 = Q(3718, 10000)
    L2 = sum(k * abs(c) * r2 ** (k - 1) for k, c in enumerate(D_11A1) if k)
    require(not schur_cohn_zero_free(scaled(Dc, r2)), "Schur-Cohn must fail at 3718/10000")
    require(winding_adaptive(Dc, r2, L2) == 2, "D has exactly two zeros in |t| < 3718/10000")
    _V, Ws, W2 = ell11_series()
    require(Ws[:8] == [1, 0, 1, -1, 10, 1, 9, 19], "first coefficients of W")
    # W is the inverse of V and V solves its equation; check the cubic for W through degree 40
    N = 40
    w = [Q(v) for v in Ws[: N + 1]]
    w2 = smul(w, w, N)
    w3 = smul(w2, w, N)
    c2 = [Q(0)] * (N + 1)
    c2[0], c2[2] = Q(-1), Q(-1)
    c1 = [Q(0)] * (N + 1)
    c1[3], c1[4] = Q(1), Q(-10)
    tot = [w3[n] + smul(c2, w2, N)[n] + smul(c1, w, N)[n] - (20 if n == 6 else 0) for n in range(N + 1)]
    require(all(v == 0 for v in tot), "W solves its cubic")
    mu = Q(37, 100)
    best = max((abs(Ws[n]) * mu ** n, n) for n in range(1, 332))
    best2 = max((abs(W2[n]) * mu ** n, n) for n in range(1, 332))
    require(best == (Q(1874161, 10 ** 7), 4) and best2 == (Q(39357381, 10 ** 8), 4), "maxima for W and W^2 at mu = 37/100")
    R = Q(3717, 3700)
    M = (2 + r * r) ** 2
    require(R == r / mu, "outer radius")
    require(max(1 + r * r, r ** 3 + 10 * r ** 4, 20 * r ** 6) == 1 + r * r, "Cauchy root bound |W| <= 2 + r^2")
    require(M == Q(45717319915255921, 10 ** 16) and R ** 331 < M < R ** 332, "M < R^332")
    require(mu ** 4 < Q(529, 496), "37/100 is below the universal ceiling")
    return {"ell11_mu": fr(mu), "ell11_zero_free_radius": fr(r), "ell11_exact_degrees": 331,
            "ell11_height_witness": float(mpmath.log(mpmath.mpf(100) / 37))}


def w03_product():
    _ps, t11, t0, ss11, _ss0 = supersingular_data()
    require((t0[7], t11[7]) == (0, -2), "traces at 7")
    T0, TE = formal_exp_e0(12), formal_exp_11a1(12)
    c0 = factorial(7) * spow(T0, 3, 7)[7]
    cE = factorial(7) * TE[7]
    require((c0, cE) == (12096, 54752) and c0 * cE == 662280192, "mixed jet minor at 7")
    require(12096 == 7 * 1728 and 54752 % 7 == 5 == t11[7] % 7, "order-seven coefficients modulo 7")
    require((vp_frac(c0, 7), vp_frac(cE, 7), vp_frac(c0 * cE, 7)) == (1, 0, 1), "valuations at 7")
    require(54752 ** 2 == 2997781504 and vp_int(54752 ** 2, 7) == 0, "split ordinary control")
    e = [spow(T0, j, 11)[11] for j in range(12)]
    require([j for j in range(12) if e[j] != 0] == [3, 7, 11], "nonzero power coefficients at degree 11")
    require((e[3], e[7], e[11]) == (Q(88, 25), Q(28, 5), 1), "degree-11 power coefficients")
    require(max(-vp_frac(v, 3) for v in e if v != 0) == 0 and 11 // 9 == 1, "e_11(3) = 0 against floor sum 1")
    P0, _ = wp_series(8, 0, 8)
    PE, _ = wp_series(Q(124, 3), Q(2501, 27), 8)
    xE = list(PE)
    xE[2] += Q(1, 3)
    require(P0[:5] == [1, 0, 0, 0, Q(2, 5)], "x0 = z^-2 + (2/5) z^2 + ...")
    require(xE[:7] == [1, 0, Q(1, 3), 0, Q(31, 15), 0, Q(2501, 756)], "xE = z^-2 + 1/3 + (31/15) z^2 + ...")
    require(xE[4] - P0[4] == Q(5, 3), "xE - x0 - 1/3 = (5/3) z^2 + ...")
    Mw = [[Q(0), Q(1), Q(1)], [Q(1), Q(0), Q(1, 3)], [Q(0), Q(2, 5), Q(31, 15)]]
    require(det_int(Mw) == Q(-5, 3), "Laurent window determinant")
    require(det_int([Mw[0], [3 * v for v in Mw[1]], [15 * v for v in Mw[2]]]) == -75, "row-cleared determinant")
    # the two curves are not isogenous: supersingular against ordinary reduction at 7
    require(t0[7] % 7 == 0 and t11[7] % 7 != 0, "reduction types at 7 differ")
    require(ss11 == [2, 19, 29, 199, 569, 809], "supersingular primes of 11a1 through 1200")
    lo, hi = gain_enclosure(ss11)
    require(Q(779776998099, 10 ** 12) < lo and hi < Q(779776998100, 10 ** 12), "partial reference sum")
    return {"product_minor": [int(c0), int(cE)], "product_window_det": "-5/3", "ell11_partial_gain": float(lo)}


def w03_cm_controls():
    C = [[1, 1, -1], [1, 4, 2], [16, 81, 49]]
    require(det_int(C) == 0 and all(sum(a * b for a, b in zip(row, (2, -1, 1))) == 0 for row in C), "kernel (2,-1,1)")
    cof = [C[1][0] * C[2][1] - C[1][1] * C[2][0], -(C[0][0] * C[2][1] - C[0][1] * C[2][0]), C[0][0] * C[1][1] - C[0][1] * C[1][0]]
    require(cof == [17, -65, 3], "cofactors of the third column")
    bound = sum(abs(c * row[2]) for c, row in zip(cof, C))
    require(bound == 294 < 1105 == 5 * 13 * 17, "independent bound 294 < 1105")
    pts = [(Q(-1), Q(1)), (Q(2), Q(2)), (Q(9, 4), Q(-21, 8))]
    for p, i in ((5, 2), (13, 5), (17, 4)):
        require(i * i % p == p - 1, "square root of -1")
        rows = []
        for (x, y), clear in zip(pts, (1, 1, 16)):
            xm = x.numerator * pow(x.denominator, -1, p) % p
            ym = y.numerator * pow(y.denominator, -1, p) % p
            require((ym * ym - xm ** 3 + 2 * xm) % p == 0, "sample point on the curve")
            Qp = ec_add_mod((xm, ym), ((-xm) % p, i * ym % p), -2, p)
            require(Qp is not None, "local addition")
            Xv, Zv = xm * xm % p, 2 * i * xm * Qp[0] % p
            require((Zv - Xv + 2) % p == 0, "local graph law")
            rows.append([clear % p, clear * Xv % p, clear * Zv % p])
        require(rows == [[v % p for v in row] for row in C], "local additions reproduce the cleared matrix")
        require(all((2 * a - b + c) % p == 0 for a, b, c in rows), "local kernel vector")
    minors = [det_int([[C[i][k] for k in cols] for i in rws]) for rws in itertools.combinations(range(3), 2)
              for cols in itertools.combinations(range(3), 2)]
    g = 0
    for v in minors:
        g = gcd(g, v)
    require(gcd(gcd(*C[0]), gcd(gcd(*C[1]), gcd(*C[2]))) == 1 and g == 1, "Smith form (1, 1)")
    require(17 ** 2 + 65 ** 2 + 3 ** 2 == 4523 and sp.isprime(4523), "squared primitive covolume")
    require(sum(v * v for v in minors) == 27138 == 6 * 4523, "product of nonzero squared singular values")
    require(17 * (-1) - 65 * 2 + 3 * 0 == -147, "off-graph third point (0,0)")
    mpmath.mp.dps = 30
    margin = mpmath.log(1105) - (mpmath.log(mpmath.mpf(294) / 16) + mpmath.log(16))
    require(abs(margin - mpmath.log(mpmath.mpf(1105) / 294)) < mpmath.mpf(10) ** -25 and margin > 0, "strict margin")
    # Wronskian under t = s^3 and the BMY envelope
    s = sp.Symbol("s")
    wt = sp.Matrix(4, 4, lambda i, j: sp.diff(s ** j, s, i)).det()
    ws = sp.Matrix(4, 4, lambda i, j: sp.diff(s ** (3 * j), s, i)).det()
    require(wt == 12 and sp.expand(ws - 8748 * s ** 12) == 0 and 8748 == 12 * 3 ** 6, "Wronskian exponent n(n-1)/2")

    def env(g_, s_, e_):
        return (2 * g_ - 2) * (1 - Q(1) / e_) + 3 * s_ / (e_ * e_)

    require(env(2, Q(1, 2), Q(3, 2)) == Q(4, 3), "real BMY minimum 4/3 at e = 3/2")
    A_, s_half = 2, Q(1, 2)
    require(Q(A_, 6) < s_half and A_ - Q(A_ * A_) / (12 * s_half) == Q(4, 3), "closed envelope A - A^2/(12 s) at g = 2, s = 1/2")
    require(all(env(2, Q(1, 2), Q(k, 64)) >= Q(4, 3) for k in range(64, 640)), "4/3 is the minimum on a grid")
    require(min((env(2, Q(1, 2), Q(k)), k) for k in range(1, 50)) == (Q(11, 8), 2), "integral minimum 11/8 at e = 2")
    return {"cm_bound": [1105, 294], "cm_covolume_squared": 4523, "cm_singular_product": 27138}


def w03_quintic_index():
    x = sp.Symbol("x")
    F = sum(c * x ** k for k, c in enumerate(QUINTIC))
    require(int(sp.discriminant(F, x)) == 1760557681 == SQRT_DISC ** 2, "discriminant of the quintic")
    require(sp.Poly(F, x).count_roots() == 5, "five real roots")
    for p in (5, 7, 11):
        require(frob_class(p) in ("5A", "5B"), "irreducible modulo 5, 7, 11")
    require([sum(c * v ** k for k, c in enumerate(QUINTIC)) % 3 for v in range(3)] == [0, 1, 0], "roots 0 and 2 modulo 3")
    # T (T + 1) (T^3 + T^2 + 2T + 1) modulo 3, the cubic having no root
    prod = [0] * 6
    for i, a in enumerate([0, 1, 1]):
        for j, b in enumerate([1, 2, 1, 1]):
            prod[i + j] += a * b
    require([v % 3 for v in prod] == [c % 3 for c in QUINTIC], "factorisation modulo 3")
    require(all((v ** 3 + v * v + 2 * v + 1) % 3 for v in range(3)), "cubic factor is irreducible modulo 3")
    lifts = quintic_lifts()
    table = {5: ((7, 2, 10, 18, 11), 24), 7: ((13, 44, 45, 36, 38), 1), 11: ((119, 98, 9, 78, 43), 120)}
    for p, (coeffs, eps) in table.items():
        require(lifts[p][0] == coeffs and lifts[p][2] == eps, f"Frobenius lift at {p}")
    require([1 if lifts[p][2] == 1 else -1 for p in (5, 7, 11)] == [-1, 1, -1], "orientation signs")
    require([lifts[p][2] in (1, p * p - 1) for p in (5, 7, 11)] == [True] * 3, "epsilon is +-1")
    a = 90749
    require((a % 25, a % 49, a % 121) == (24, 1, 120) and 25 * 49 * 121 == 148225, "CRT glue")
    require(a - 148225 == -57476 == -4 * 14369 and sp.isprime(14369), "smallest glue and its support")
    # carriers for f(u, v) = (0, 7(u + v))
    def indices(gens):
        (a1, b1), (a2, b2) = gens
        total = abs(a1 * b2 - a2 * b1)
        kern = next(k for k in range(1, 100) if _in_lattice((k, -k), gens))
        return total, kern, gcd(a1 + b1, a2 + b2)

    require(indices(((7, 0), (0, 1))) == (7, 7, 1), "carrier diag(7,1)")
    require(indices(((1, 0), (0, 7))) == (7, 7, 1), "carrier diag(1,7)")
    require(indices(((7, 0), (0, 7))) == (49, 7, 7), "intersection carrier")
    # oscillation: R >= kappa/sqrt(x), R <= K (1/m + c/x), m = ceil(sqrt(x)/a), a = kappa/(2K)
    count = 0
    for kn, kd, K, sn in itertools.product((1, 2, 3, 5), (7, 11, 13), (1, 2, 5), (3, 10, 37, 101, 1000)):
        kappa, sx = Q(kn, kd), Q(sn)
        aa = kappa / (2 * K)
        m = -((-sx / aa).numerator // (sx / aa).denominator)
        c_min = sx * sx * (kappa / (K * sx) - Q(1, m))
        require(c_min >= 2 * aa * sx - sx * sx / m >= aa * sx >= aa * aa * (m - 1), "oscillation chain")
        count += 1
    return {"quintic_eps": [lifts[p][2] for p in (5, 7, 11)], "oscillation_instances": count}


def _in_lattice(vec, gens):
    (a1, b1), (a2, b2) = gens
    det = a1 * b2 - a2 * b1
    return (vec[0] * b2 - vec[1] * a2) % det == 0 and (a1 * vec[1] - b1 * vec[0]) % det == 0


def stage_w11_03():
    res = {}
    for part in (w03_custody, w03_t1_exact, w03_t1_tail, w03_twin_and_global, w03_ell11, w03_product,
                 w03_cm_controls, w03_quintic_index):
        res.update(part())
    return res


# --------------------------------------------------------------------------
# Stage w11_04 : BREAK
# --------------------------------------------------------------------------
E0_LIST_HEAD = "3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107,"


def w04_custody():
    status, texts = custody(["w11_04_response", "w11_04_prompt", "lean_spec"])
    n = literals(texts["lean_spec"], LEAN_CLAUSES, "archive predicates")
    text = texts["w11_04_response"]
    listed = None
    if text is not None:
        start = text.index(E0_LIST_HEAD)
        listed = [int(v) for v in re.findall(r"\d+", text[start : text.index("```", start)])]
        n += 1
    items = [r"\frac{-39+139i}{1000}", r"\frac{-101-194i}{1000}", r"\frac{168-58i}{1000}", r"\frac{386-447i}{1000}"]
    items += [r"\frac{-525-499i}{1000}", r"\frac{-697+1053i}{1000}", r"\frac{1199}{500}", "(11,164,216,133,145)"]
    items += ["779776998099", "3032403963427", r"\frac{2+\sqrt{133}}6<\frac{113}{50}", "37657", "25097", "29769"]
    items += [r"\frac{11345}{65536}", r"\frac{3639}{16384}", "-1200", "6818", "3315", "260", "(0,2)\\longrightarrow(8,0)\\longrightarrow(19,0)"]
    items += ["DYADIC_E1_coprimality_resultant_at_q_1 654589952"]
    n += literals(text, items, "BREAK response")
    return {"custody": status, "literals_tied": n}, listed


def e0_points(count):
    """Multiples n P0 of P0 = (-1, 1) on y^2 = x^3 - 2x."""
    P0 = (Q(-1), Q(1))
    pts, P = [], None
    for _ in range(count):
        P = ec_add(P, P0, -2)
        pts.append(P)
    return pts


def graph_rows(pts, d):
    """Evaluation rows of the monomials X^a Z^b, a + b <= d, at X = x(P)^2, Z = 2 i x(P) x(P + [i]P)."""
    I = GQ(0, 1)
    rows, XZ = [], []
    for x, y in pts:
        Pg = (GQ(x), GQ(y))
        Qg = ec_add(Pg, (GQ(-x), I * y), -2)
        Z = 2 * I * x * Qg[0]
        require(Z.b == 0 and Z.a == x * x - 2, "graph identity Z = X - 2 from actual addition")
        X, Zr = x * x, Z.a
        XZ.append((X, Zr))
        rows.append([X ** a * Zr ** b for a in range(d + 1) for b in range(d + 1 - a)])
    return rows, XZ


def w04_graph():
    # doubling formula and the 2-adic descent
    xs = sp.Symbol("x")
    dbl = (xs ** 2 + 2) ** 2 / (4 * xs * (xs ** 2 - 2))
    slope = (3 * xs ** 2 - 2) / 2
    require(sp.simplify(slope ** 2 / (xs ** 3 - 2 * xs) - 2 * xs - dbl) == 0, "doubling formula")
    P0 = (Q(-1), Q(1))
    require(ec_add(P0, P0, -2) == (Q(9, 4), Q(-21, 8)), "2 P0")
    P, vals = P0, []
    for _ in range(6):
        P = ec_add(P, P, -2)
        vals.append(vp_frac(P[0], 2))
    require(vals == [-2, -4, -6, -8, -10, -12], "v_2(x(2^k P0)) = -2k")
    pts = e0_points(12)
    require(len({x * x for x, _ in pts}) == 12, "distinct X-coordinates")
    ranks = {}
    for d in (1, 2, 3):
        rows, _ = graph_rows(pts, d)
        rank, kernel = rank_kernel(rows)
        dim = (d + 1) * (d + 2) // 2
        require(rank == d + 1 and len(kernel) == dim - (d + 1) == d * (d + 1) // 2, "rank d + 1, kernel J in degree d")
        require(rank_kernel(rows[: d + 1])[0] == d + 1, "d + 1 points already give rank d + 1")
        ranks[str(d)] = [rank, dim]
    rows1, _ = graph_rows(pts, 1)
    # monomial order for d = 1 is (1, Z, X); the kernel is spanned by 2 + Z - X
    require(rank_kernel(rows1)[1] == [[Q(-2), Q(-1), Q(1)]], "degree one kernel is Z - X + 2")
    # strict rank loss replayed at d = 2 on four points: independent bound and local divisibility
    pts4 = pts[:4]
    rows, _ = graph_rows(pts4, 2)
    cleared = []
    for (x, _), row in zip(pts4, rows):
        den = x.denominator ** 4
        ints = [v * den for v in row]
        require(all(v.denominator == 1 for v in ints), "cleared row is integral")
        cleared.append([int(v) for v in ints])
    H = max(abs(v) for row in cleared for v in row)
    B = factorial(4) * H ** 4
    minors = [det_int([[row[c] for c in cols] for row in cleared]) for cols in itertools.combinations(range(6), 4)]
    require(len(minors) == 15 and all(v == 0 for v in minors), "all fifteen 4-minors vanish")
    bad = 2
    for x, y in pts4:
        bad *= x.numerator * x.denominator * y.denominator
    D, used = 1, []
    for p in primes_upto(4000):
        if p % 4 != 1 or bad % p == 0:
            continue
        i = next(v for v in range(2, p) if v * v % p == p - 1)
        for x, y in pts4:
            xm = x.numerator * pow(x.denominator, -1, p) % p
            ym = y.numerator * pow(y.denominator, -1, p) % p
            Qp = ec_add_mod((xm, ym), ((-xm) % p, i * ym % p), -2, p)
            require(Qp is not None and (2 * i * xm * Qp[0] - xm * xm + 2) % p == 0, "local graph law")
        D *= p
        used.append(p)
        if D > B:
            break
    require(D > B, "divisor exceeds the independent bound")
    require(rank_kernel(rows)[0] == 3, "the quotient by the known ideal has zero kernel")
    return {"graph_ranks": ranks, "rank_loss_replay_primes": len(used), "rank_loss_replay_largest_prime": used[-1],
            "rank_loss_replay_bound_digits": len(str(B))}


def w04_supersingular(listed):
    ps, t11, _t0, ss11, ss0 = supersingular_data()
    require(ss11 == [2, 19, 29, 199, 569, 809] and [t11[p] for p in ss11] == [-2, 0, 0, 0, 0, 0], "11a1 table")
    coeffs = [Q(p, p * p - 1) for p in ss11]
    require(coeffs == [Q(2, 3), Q(19, 360), Q(29, 840), Q(199, 39600), Q(569, 323760), Q(809, 654480)], "log coefficients")
    require(all(Q(1, p - 1) - Q(1, p * p - 1) == Q(p, p * p - 1) for p in ss11), "height-two envelope")
    lo, hi = gain_enclosure(ss11)
    require(Q(779776998099, 10 ** 12) <= lo and hi <= Q(779776998100, 10 ** 12), "11a1 enclosure")
    require(ss0 == [p for p in ps if p % 4 == 3] and len(ss0) == 100, "E0: exactly the primes 3 mod 4")
    if listed is not None:
        require(listed == ss0, "printed E0 list differs from the computed one")
    lo0, hi0 = gain_enclosure(ss0)
    require(Q(3032403963427, 10 ** 12) <= lo0 and hi0 <= Q(3032403963428, 10 ** 12), "E0 enclosure")
    # for p >= 5 supersingular means trace zero
    require(all((t11[p] % p == 0) == (t11[p] == 0) for p in ps if p >= 5 and p != 11), "trace zero criterion")
    # tail integral: antiderivative of t^(-5/4) (log t - 1)
    t = sp.Symbol("t", positive=True)
    anti = -t ** sp.Rational(-1, 4) * (4 * sp.log(t) + 12)
    require(sp.simplify(sp.diff(anti, t) - t ** sp.Rational(-5, 4) * (sp.log(t) - 1)) == 0, "tail antiderivative")
    require(sp.limit(anti, t, sp.oo) == 0, "tail antiderivative vanishes at infinity")
    for X in (5, 100):
        require(all(Q(p, p * p - 1) <= Q(X * X, X * X - 1) / p for p in ps if p > X), "p/(p^2-1) <= X^2/(X^2-1)/p")
    # density-zero model set with a divergent weighted sum: S = { p_[n log n] }
    mpmath.mp.dps = 20
    big = primes_upto(400000)
    acc = ref = mpmath.mpf(0)
    ratios = []
    for n in range(3, 3001):
        k = int(mpmath.floor(n * mpmath.log(n)))
        p = big[k - 1]
        acc += mpmath.log(p) / p
        ref += 1 / (n * mpmath.log(n))
        if n in (300, 1000, 3000):
            ratios.append(float(acc / ref))
    require(all(0.8 < v < 1.3 for v in ratios) and abs(ratios[2] - 1) < abs(ratios[0] - 1) + 0.05, "model set comparison")
    return {"ss_11a1": ss11, "ss_E0_count": len(ss0), "gain_11a1": float(lo), "gain_E0": float(lo0),
            "model_set_ratios": ratios}


def w04_c4_and_ceilings():
    s = sp.Symbol("s")
    a, b, c, d, e3, e4, u, v, w, z, y2, y3 = sp.symbols("a b c d e3 e4 u v w z y2 y3")
    A1, A2, A3, A4, A6 = sp.symbols("A1 A2 A3 A4 A6")
    X = s ** -2 + a / s + b + c * s + d * s ** 2 + e3 * s ** 3 + e4 * s ** 4
    Y = s ** -3 + u / s ** 2 + v / s + w + z * s + y2 * s ** 2 + y3 * s ** 3
    P = sp.Poly(sp.expand((Y ** 2 + A1 * X * Y + A3 * Y - X ** 3 - A2 * X ** 2 - A4 * X - A6) * s ** 6), s)
    co = {k[0]: val for k, val in P.terms()}
    sol = {}
    for deg, var in ((1, A1), (2, A2), (3, A3), (4, A4)):
        eq = sp.expand(co[deg].subs(sol))
        lin = sp.Poly(eq, var)
        require(lin.degree() == 1 and abs(lin.LC()) == 1, "each Weierstrass coefficient is solved with a unit pivot")
        sol[var] = sp.expand(-lin.eval(0) / lin.LC())
    b2 = sol[A1] ** 2 + 4 * sol[A2]
    b4 = 2 * sol[A4] + sol[A1] * sol[A3]
    c4 = sp.expand(b2 ** 2 - 24 * b4)
    claim = (9 * a ** 4 - 24 * a ** 3 * u + 16 * a ** 2 * u ** 2 + 24 * a ** 2 * v - 72 * a * c - 32 * a * u * v
             + 96 * c * u + 144 * d + 16 * v ** 2 - 96 * z)
    require(sp.expand(c4 - claim) == 0, "universal c4 polynomial")
    require(sum(abs(k) for k in sp.Poly(c4, a, c, d, u, v, z).coeffs()) == 529, "coefficient sum 529")
    # invariants of the two curves
    require(-48 * (-2) == 96 and -16 * 4 * (-2) ** 3 == 512, "c4 and Delta of E0")
    a1_, a2_, a3_, a4_, a6_ = 0, -1, 1, -10, -20
    B2, B4, B6 = a1_ ** 2 + 4 * a2_, 2 * a4_ + a1_ * a3_, a3_ ** 2 + 4 * a6_
    B8 = a1_ ** 2 * a6_ + 4 * a2_ * a6_ - a1_ * a3_ * a4_ + a2_ * a3_ ** 2 - a4_ ** 2
    require(B2 ** 2 - 24 * B4 == 496 and -B2 ** 2 * B8 - 8 * B4 ** 3 - 27 * B6 ** 2 + 9 * B2 * B4 * B6 == -(11 ** 5),
            "c4 and Delta of 11a1")
    require(vp_int(496, 11) == 0 and vp_int(11 ** 5, 2) == 0, "finite radii one: c4 is a unit at 11, Delta elsewhere")
    # four-equivariant charts: X = s^-2 + a s^2 + d s^6 + ..., Y = s^-3 + b s + e s^5 + ..., Y^2 = X^3 - 2 r X
    r, aa, dd, bb, ee, ff, gg, zz = sp.symbols("r a d b e f g z")
    Xe = s ** -2 + aa * s ** 2 + dd * s ** 6 + ff * s ** 10
    Ye = s ** -3 + bb * s + ee * s ** 5 + gg * s ** 9
    rel = sp.Poly(sp.expand((Ye ** 2 - Xe ** 3 + 2 * r * Xe) * s ** 6), s)
    co = {k[0]: val for k, val in rel.terms()}
    require(sp.expand(co[4] - (2 * bb - 3 * aa + 2 * r)) == 0, "2b = 3a - 2r")
    e_expr = sp.solve(co[8].subs(bb, (3 * aa - 2 * r) / 2), ee)[0]
    require(sp.expand(8 * e_expr.subs(dd, (zz - aa ** 2) / 2) - (6 * zz - 3 * aa ** 2 + 4 * r * aa - 4 * r ** 2)) == 0,
            "8e = 6z - 3a^2 + 4ra - 4r^2")
    xr = sp.Symbol("x")
    lower = 6 * xr ** 2 - 4 * r * xr - 3 + 4 * r ** 2
    require(sp.expand(lower.subs(xr, (2 * r - 2) / 3) - (4 * r ** 2 - sp.Rational(8, 3) * r - sp.Rational(1, 3))) == 0,
            "minimum of the real part at x = (2r - 2)/3")
    # 12 r^2 - 8 r - 43 <= 0, largest root (2 + sqrt 133)/6 < 113/50
    s133 = sqrt_bounds(Q(133))
    ceil_lo, ceil_hi = (2 + s133[0]) / 6, (2 + s133[1]) / 6
    require(12 * ceil_lo ** 2 - 8 * ceil_lo - 43 <= 0 <= 12 * ceil_hi ** 2 - 8 * ceil_hi - 43, "root of 12r^2 - 8r - 43")
    require(ceil_hi < Q(113, 50) < Q(1199, 500), "equivariant ceiling below the asymmetric disc")
    # exact grid test of the inequality |3a^2 - 4ra + 4r^2| >= 4r^2 - 8r/3 - 1/3 on the admissible region
    tested = 0
    for rv in (Q(2), Q(21, 10), Q(11, 5), Q(9, 4), Q(23, 10), Q(5, 2)):
        target = 4 * rv * rv - Q(8, 3) * rv - Q(1, 3)
        for i in range(-40, 41):
            for j in range(-40, 41):
                x, y = Q(i, 40), Q(j, 40)
                if x * x + y * y > 1 or (3 * x - 2 * rv) ** 2 + 9 * y * y > 4:
                    continue
                re_ = 3 * (x * x - y * y) - 4 * rv * x + 4 * rv * rv
                im_ = 6 * x * y - 4 * rv * y
                require(re_ * re_ + im_ * im_ >= target * target, "grid test of the equivariant inequality")
                tested += 1
    return {"c4_coefficient_sum": 529, "equivariant_ceiling": float(ceil_hi), "equivariant_grid_points": tested}


def w04_ell11_contraction():
    r, b = Q(1, 4), Q(5, 4)
    eta = r * r * b + (r ** 3 + 10 * r ** 4) * b * b + 20 * r ** 6 * b ** 3
    lip = r * r + 2 * (r ** 3 + 10 * r ** 4) * b + 60 * r ** 6 * b * b
    require((eta, lip) == (Q(11345, 65536), Q(3639, 16384)) and eta < Q(1, 4) and lip < 1, "contraction constants")
    require(Q(1, 4) / (1 - Q(1, 4)) == Q(1, 3) and Q(1, 3) * (2 + Q(1, 3)) == Q(7, 9), "|U - 1| <= 1/3, |U^2 - 1| <= 7/9")
    _V, Ws, W2 = ell11_series()
    mu = Q(1, 4)
    require(all(abs(Ws[n]) * mu ** n <= Q(1, 3) for n in range(1, 332)), "coefficients of U(s/4)")
    require(all(abs(W2[n]) * mu ** n <= Q(7, 9) for n in range(1, 332)), "coefficients of U(s/4)^2")
    require(Q(3, 16) < mu and mu ** 4 < Q(529, 496), "3/16 < 1/4 below the ceiling")
    return {"ell11_break_mu": "1/4"}


def w04_e0_chart():
    Lam, PX, PY, PQ = break_series()
    best = witness_maxima_complex(Lam, PX, PY, PQ, BREAK_DEN, BREAK_CONST, 1000, BREAK_N)
    require(all(v < Q(89, 100) for v, _ in best), "squared moduli below 89/100 through exponent 256")
    R = RADIUS
    cert = break_circle()
    require(cert["u_lo"] > Q(2, 3), "|P| > 2/3 on the circle")
    require(cert["wind_u"] == 0 and cert["wind_D"] == [0, 0, 0, 0], "P and the separators have no zero in the disc")
    require(max(cert["majorant"]) < R ** (BREAK_N + 1), "pointwise majorant below (21/20)^261")
    # the majorant A_n <= 5 (n+1)/16^n and the response's own boundary bound
    A = wp_coeffs_e0(70)
    require(all(A[n] <= Q(5 * (n + 1), 16 ** n) for n in range(1, 71)), "majorant through n = 70")
    for n in range(2, 60):
        require(sum((j + 1) * (n - j + 1) for j in range(1, n)) == Q((n - 1) * (n + 1) * (n + 6), 6), "convolution sum")
    require(all(11 * n * n - 45 * n + 24 >= 0 for n in range(4, 500)) and 11 * 9 - 135 + 24 < 0, "induction step from n = 4")
    absp = [Q(1)] + [sqrt_bounds(Q(x * x + y * y, 10 ** 6), 20)[1] for x, y in BREAK_P[1:]]
    require(sum(absp[j] * R ** j for j in range(1, 4)) < 1, "|P - 1| < 1 on the closed disc")
    Pmax = sum(absp[j] * R ** j for j in range(4))
    hmax = R / Q(2, 3)
    q = BREAK_W * hmax ** 4 / 16
    require(q < 1, "the Laurent series of X_r converges on the image of the disc")
    Xb = Pmax ** 2 / R ** 2 + 5 * (1 / (1 - q) ** 2 - 1) / hmax ** 2
    Yb = Pmax ** 3 / R ** 3 + 5 * (2 * q * (1 + q) / (1 - q) ** 3 + q / (1 - q) ** 2 - q / (1 - q)) / hmax ** 3
    lam, alp, bet = (sqrt_bounds(Q(x * x + y * y, 10 ** 6), 12)[1] for x, y in BREAK_CONST)
    bound = max(Xb, Yb + lam * Xb, Xb ** 2 + alp * Yb + bet * Xb)
    require(bound < 200000 < R ** 257, "boundary bound below 200000 < (21/20)^257")
    return {
        "e0_break_mu4": fr(BREAK_W),
        "e0_break_squared_maxima": [[n, float(v)] for v, n in best],
        "e0_break_P_min": float(cert["u_lo"]),
        "e0_break_pointwise_majorant": [float(m) for m in cert["majorant"]],
        "e0_break_response_bound": float(bound),
    }


def lower_hull(points):
    hull = []
    for p in sorted(points):
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (p[0] - x1) >= (p[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(p)
    return hull


def w04_dyadic():
    t, u, q, x, y = sp.symbols("t u q x y")

    def gauss_v2(expr):
        return min(vp_int(c, 2) for c in sp.Poly(expr, q).coeffs() if c != 0)

    # y^2 = x^3 - x in t = x - 1, u = (y - t - t^2)/t^2, v = t - u^2
    G = (1 + u) ** 2 * t ** 3 + (1 + 2 * u) * t ** 2 - 2 * t - 2
    yy = t + t ** 2 + u * t ** 2
    require(sp.expand(sp.cancel((yy ** 2 - ((t + 1) ** 3 - (t + 1))) / t) - G) == 0, "curve relation")
    Dt = 2 * yy
    Dy = 3 * (t + 1) ** 2 - 1
    require(sp.expand(Dt - 2 * t * (1 + (1 + u) * t)) == 0, "Dt")
    Du = (Dy - Dt - 2 * t * Dt) / t ** 2 - 2 * (yy - t - t ** 2) * Dt / t ** 3
    num = sp.numer(sp.together(Du - (-4 * (1 + t) / t ** 2 - u ** 2 * t / (1 + t))))
    require(sp.rem(sp.Poly(sp.expand(num), t), sp.Poly(G, t)).is_zero, "Du modulo the curve relation")
    vv = t - u ** 2
    require(sp.expand(u ** 2 * t ** 3 + 4 * (1 + t) ** 2 - ((t ** 2 - 2) ** 2 + 8 * t * (1 + t) - vv * t ** 3)) == 0,
            "last identity")
    require(sp.rem(sp.Poly(sp.expand(t ** 2 - 2 + (1 + u) ** 2 * t ** 3 + 2 * u * t ** 2 - 2 * t), t), sp.Poly(G, t)).is_zero,
            "t^2 - 2 = -(1+u)^2 t^3 - 2 u t^2 + 2 t on the curve")
    # eliminant of q u^5 = (t - u^2)^2 against the curve relation
    Rq = sp.Poly(sp.resultant(G, (t - u ** 2) ** 2 - q * u ** 5, t), u)
    pts = sorted((k, gauss_v2(cf)) for (k,), cf in Rq.terms())
    hull = lower_hull(pts)
    require(Rq.degree() == 19 and hull == [(0, 2), (8, 0), (19, 0)], "Newton polygon (0,2) -> (8,0) -> (19,0)")
    # the logged coprimality resultant at q = 1 (definition inferred by this audit): reducing the curve
    # relation modulo (t - u^2)^2 - u^5 in t leaves a1(u) t + a0(u), and Res_u(a1, a0) is the logged integer;
    # it is nonzero, so t is a rational function of u on the specialised eliminant
    remq = sp.rem(sp.Poly(G, t), sp.Poly((t - u ** 2) ** 2 - u ** 5, t))
    a1c, a0c = remq.coeff_monomial(t), remq.coeff_monomial(1)
    require(sp.expand(a1c - (u ** 7 + 5 * u ** 6 + 7 * u ** 5 + 3 * u ** 4 + 4 * u ** 3 + 2 * u ** 2 - 2)) == 0,
            "t-coefficient of the reduced curve relation")
    require(sp.expand(a0c - (2 * u ** 9 + 2 * u ** 8 - 2 * u ** 7 - u ** 5 - u ** 4 - 2)) == 0,
            "constant coefficient of the reduced curve relation")
    require(int(sp.resultant(a1c, a0c, u)) == 654589952 == 2 ** 14 * 39953, "coprimality resultant at q = 1")
    w_u = Q(2, 8)  # eight roots on the segment (0,2) -> (8,0)
    w_v = Q(5, 2) * w_u  # q u^5 = v^2 with w(q) = 0
    require((w_u, w_v) == (Q(1, 4), Q(5, 8)), "w(u) = 1/4, w(v) = 5/8")
    vals = [j * w_u for j in range(4)] + [w_v + j * w_u for j in range(4)]
    require(len({v % 1 for v in vals}) == 8, "eight basis elements with distinct valuation classes")
    # valuations in that place: w(t) = 1/2, w(Du/u) = w(Dv/v) = 7/8
    w_t = min(w_v, 2 * w_u)
    w_Du = min(w_v + 3 * w_t, 3 + w_t, 2 * Q(3, 2)) - 2 * w_t
    w_Dv = min(1 + w_t, 1 + w_u + w_Du)
    require((w_t, w_Du - w_u, w_Dv - w_v) == (Q(1, 2), Q(7, 8), Q(7, 8)), "logarithmic derivatives at slope 7/8")
    m = 8
    require((-(-3 * m // 4), -(-7 * m // 8), m) == (6, 7, 8), "rival predictions at m = 8")
    # y^2 = x^3 - 2x with q = (3x^2 - 2)/y^2
    C = q * x ** 3 - 3 * x ** 2 - 2 * q * x + 2
    require(sp.expand(q * (x ** 3 - 2 * x) - (3 * x ** 2 - 2) - C) == 0, "E0 cubic")
    hull0 = lower_hull((k, gauss_v2(cf)) for (k,), cf in sp.Poly(C, x).terms())
    require(hull0 == [(0, 1), (2, 0), (3, 0)], "E0 Newton polygon: two roots with w(x) = 1/2")
    Dq = sp.together(sp.diff((3 * x ** 2 - 2) / y ** 2, x) * 2 * y + sp.diff((3 * x ** 2 - 2) / y ** 2, y) * (3 * x ** 2 - 2))
    require(sp.simplify(Dq / ((3 * x ** 2 - 2) / y ** 2) - (12 * x * y / (3 * x ** 2 - 2) - 2 * (3 * x ** 2 - 2) / y)) == 0,
            "Dq/q on E0")
    # with Yv = y^2: q Yv + 2 = 3x^2 and q Yv - 4 = 3(x^2 - 2), so 27 Yv^2 = (q Yv + 2)(q Yv - 4)^2
    Yv = sp.Symbol("Yv")
    require(sp.expand(3 * x ** 2 * (3 * x ** 2 - 6) ** 2 - 27 * (x ** 3 - 2 * x) ** 2) == 0, "E0 relation for y^2")
    cubicY = sp.expand((q * Yv + 2) * (q * Yv - 4) ** 2 - 27 * Yv ** 2)
    require(sp.expand(cubicY - (q ** 3 * Yv ** 3 - (6 * q ** 2 + 27) * Yv ** 2 + 32)) == 0, "E0 cubic for y^2")
    hullY = lower_hull((k, gauss_v2(cf)) for (k,), cf in sp.Poly(cubicY, Yv).terms())
    require(hullY == [(0, 5), (2, 0), (3, 0)], "E0 Newton polygon: two roots with w(y^2) = 5/2")
    w_x, w_y = Q(1, 2), Q(5, 4)
    require(len({v % 1 for v in (Q(0), w_x, w_y, w_x + w_y)}) == 4, "basis 1, x, y, xy on E0")
    require(min(2 + w_x + w_y - 2 * w_y, 1 + 2 * w_y - w_y) == Q(5, 4), "w(Dq/q) = 5/4 on E0")
    require((1 + w_y - w_x, 2 * w_y - w_y) == (Q(7, 4), Q(5, 4)), "w(Dx/x), w(Dy/y) on E0")
    # conductor exponents 8 and 5: (f + 2)/8 fits both curves, (v(Delta) + swan)/12 only the first
    require((Q(8 + 2, 8), Q(5 + 2, 8)) == (Q(5, 4), Q(7, 8)), "rival formula (f_2 + 2)/8")
    require((Q(9 + 6, 12), Q(6 + 3, 12)) == (Q(5, 4), Q(3, 4)), "Hypothesis S fits E0 and predicts 3/4")
    require(Q(vp_int(512, 2), 12) == Q(3, 4) and Q(vp_int(64, 2), 12) == Q(1, 2), "finite-radius exponents")
    return {"dyadic_newton_polygon": [list(p) for p in hull], "dyadic_slope_x3_minus_x": "7/8", "dyadic_slope_E0": "5/4",
            "dyadic_coprimality_resultant_q1": 654589952}


def w04_matrix_controls():
    def detA(a, b, c):
        return det_int([[1, 1, a], [1, 4, b], [16, 81, c]])

    aS, bS, cS = sp.symbols("a b c")
    require(sp.expand(sp.Matrix([[1, 1, aS], [1, 4, bS], [16, 81, cS]]).det() - (17 * aS - 65 * bS + 3 * cS)) == 0,
            "det A(a,b,c) = 17a - 65b + 3c")
    require(detA(-1, 2, 49) == 0 and detA(-1, -2, 49) == 260 and detA(-1, 2, 49 + 1105) == 3315 == 3 * 1105, "mutations")
    require(260 % 5 == 0 and 260 % 13 == 0 and 260 % 17 != 0 and 260 < 294, "off-graph row loses a congruence")
    require(3315 % 1105 == 0 and 3315 > 294, "shifted lift keeps the congruences and loses the bound")
    A = [[1, 1, -1], [1, 4, 2], [16, 81, 49]]
    rank, kernel = rank_kernel(A)
    require(rank == 2 and kernel == [[Q(2), Q(-1), Q(1)]], "kernel Q(2,-1,1)")
    # uncleared third row (1, 81/16, 49/16): wedge of the first two columns
    c1, c2 = [Q(1), Q(1), Q(1)], [Q(1), Q(4), Q(81, 16)]
    wedge = [c1[0] * c2[1] - c1[1] * c2[0], c1[0] * c2[2] - c1[2] * c2[0], c1[1] * c2[2] - c1[2] * c2[1]]
    require(sorted(abs(v) for v in wedge) == [Q(17, 16), Q(3), Q(65, 16)], "uncleared Pluecker vector")
    require(17 ** 2 + 65 ** 2 + 48 ** 2 == 6818 and gcd(17, gcd(65, 48)) == 1, "primitive vector (17,-65,48)")
    require(sum(v * v for v in wedge) == Q(6818, 256), "uncleared squared volume 6818/256")
    # the three elementary countermodels to a bridge without uniform vanishing, degree control or enough samples
    samples = [Q(j) for j in range(1, 8)]
    require([x - 3 == 0 for x in samples].count(True) == 1, "X - a kills one sample only")
    for N in (3, 5, 7):
        vals = [x for x in samples if all(x != j for j in range(1, N + 1))]
        require(len(vals) == 7 - N and all(x > N for x in vals), "prod (X - j), j <= N, kills exactly the first N samples")
    for d in (2, 3, 5):
        for n in range(1, d + 1):
            rk, ker = rank_kernel([[x ** k for k in range(d + 1)] for x in samples[:n]])
            require(rk == n and len(ker) == d + 1 - n >= 1, "n <= d samples leave an interpolation kernel")
    # exact sequence [L : Lc] = [K : K cap Lc][I : f(Lc)] on all small sublattices for f(u, v) = (0, 7(u + v))
    checked = 0
    for a1, b1, a2, b2 in itertools.product(range(-3, 4), repeat=4):
        det = abs(a1 * b2 - a2 * b1)
        if det == 0:
            continue
        gens = ((a1, b1), (a2, b2))
        kern = next(k for k in range(1, det + 1) if _in_lattice((k, -k), gens))
        require(det == kern * gcd(a1 + b1, a2 + b2), "index formula")
        checked += 1
    return {"exact_sequence_sublattices": checked}


def w04_quintic():
    # census through 5000
    counts = {}
    for p in primes_upto(5000):
        if p == 2:
            _, v, _ = frob_lift(2)
            label = "5A" if v == SQRT_DISC % 4 else "5B"
            require(v in (SQRT_DISC % 4, (-SQRT_DISC) % 4), "oriented product at 2")
        else:
            label = frob_class(p)
        counts[label] = counts.get(label, 0) + 1
    census = [counts.get(k, 0) for k in ("1", "2", "3", "5A", "5B")]
    require(census == [11, 164, 216, 133, 145] and sum(census) == 669, "census through 5000")
    require(all((v ** 5 - v ** 4 - 18 * v ** 3 - 15 * v * v + 13 * v + 3) % 2 for v in range(2)), "no root modulo 2")
    # irreducible modulo 2: no linear factor and not divisible by T^2 + T + 1
    rem = [c % 2 for c in QUINTIC]
    for k in range(5, 1, -1):
        if rem[k]:
            rem[k] ^= 1
            rem[k - 1] ^= 1
            rem[k - 2] ^= 1
    require(any(rem[:2]), "irreducible modulo 2")
    lifts = quintic_lifts()
    table = {5: ((7, 2, 10, 18, 11), 16), 7: ((13, 44, 45, 36, 38), 15), 11: ((119, 98, 9, 78, 43), 28)}
    for p, (coeffs, delta) in table.items():
        require(lifts[p][0] == coeffs and lifts[p][1] == delta, f"Hensel lift and oriented product at {p}")
    labels = {5: "5B", 7: "5A", 11: "5B"}
    require(all(frob_class(p) == labels[p] for p in labels), "classes at 5, 7, 11")
    # parity of sigma -> sigma^k on the oriented product
    par = []
    for k in (1, 2, 3, 4):
        par.append(1 if _parity(tuple(k * i % 5 for i in range(5))) == 0 else -1)
    require(par == [1, -1, -1, 1], "generator-power parities")
    _, _, its = frob_lift(7)
    m = 49
    v1 = vandermonde(its, m)
    v2 = vandermonde([its[2 * i % 5] for i in range(5)], m)
    require(v2 == [(-c) % m for c in v1], "sigma^2 reverses the oriented product")
    # A5: normaliser of the point stabiliser, centre, classes, the character form
    A5 = [p for p in itertools.permutations(range(5)) if _parity(p) == 0]
    A4 = [g for g in A5 if g[0] == 0]
    norm = [g for g in A5 if all(_compose(_compose(g, h), _inverse(g))[0] == 0 for h in A4)]
    centre = [g for g in A5 if all(_compose(g, h) == _compose(h, g) for h in A5)]
    require(len(A5) == 60 and len(A4) == 12 and sorted(norm) == sorted(A4) and len(centre) == 1, "normaliser and centre")
    c5 = (1, 2, 3, 4, 0)
    conj = {_compose(_compose(g, c5), _inverse(g)) for g in A5}
    require(len(conj) == 12 and _compose(c5, c5) not in conj and _compose(c5, _compose(c5, _compose(c5, c5))) in conj,
            "sigma and sigma^2 lie in different classes, sigma and sigma^4 in the same")

    def cls(p):
        ct = _cycle_type(p)
        if ct == (1, 1, 1, 1, 1):
            return 0
        if ct == (1, 2, 2):
            return 1
        if ct == (1, 1, 3):
            return 2
        return 3 if p in conj else 4

    sizes = [sum(1 for g in A5 if cls(g) == k) for k in range(5)]
    require(sizes == [1, 15, 20, 12, 12], "class sizes")
    # values doubled: (a, b) stands for (a + b sqrt 5)/2
    chi3 = [(6, 0), (-2, 0), (0, 0), (1, 1), (1, -1)]
    chi3p = [(6, 0), (-2, 0), (0, 0), (1, -1), (1, 1)]
    chi4 = [(8, 0), (0, 0), (2, 0), (-2, 0), (-2, 0)]
    theta = [(-x_[0] + y_[0] + z_[0], -x_[1] + y_[1] + z_[1]) for x_, y_, z_ in zip(chi3, chi3p, chi4)]
    require(theta == [(8, 0), (0, 0), (2, 0), (-2, -2), (-2, 2)], "Theta = (4, 0, 1, -1 - sqrt5, -1 + sqrt5)")

    def inner(c1, c2):
        return (
            Q(sum(s_ * (x_[0] * y_[0] + 5 * x_[1] * y_[1]) for s_, x_, y_ in zip(sizes, c1, c2)), 240),
            Q(sum(s_ * (x_[0] * y_[1] + x_[1] * y_[0]) for s_, x_, y_ in zip(sizes, c1, c2)), 240),
        )

    require(inner(chi3, chi3) == (1, 0) and inner(chi3, chi3p) == (0, 0) and inner(chi4, chi4) == (1, 0), "orthogonality")
    require(inner(theta, chi3) == (-1, 0), "<Theta, chi3> = -1")
    label = {g: cls(g) for g in A5}
    inv = {g: _inverse(g) for g in A5}
    tot = [0, 0]
    for g in A5:
        vg, gi = chi3[label[g]], inv[g]
        for h in A5:
            th, vh = theta[label[_compose(gi, h)]], chi3[label[h]]
            a1, b1 = vg[0] * th[0] + 5 * vg[1] * th[1], vg[0] * th[1] + vg[1] * th[0]
            tot[0] += a1 * vh[0] + 5 * b1 * vh[1]
            tot[1] += a1 * vh[1] + b1 * vh[0]
    require((Q(tot[0], 8), Q(tot[1], 8)) == (-1200, 0), "v^T K v = -1200")
    # the ramified prime
    p = SQRT_DISC
    require(sp.isprime(p) and p % 3 == 1, "41959 is prime and tame for inertia of order 3")
    prod = [1]
    for root in (37657, 37657, 37657, 25097, 29769):
        prod = [(a_ - root * b_) % p for a_, b_ in zip([0] + prod, prod + [0])]
    require(prod == [c % p for c in QUINTIC], "F = (T - 37657)^3 (T - 25097)(T - 29769) modulo 41959")
    require(Q(4 + 2 * 1, 3) == 2 and 4 - 2 == 2, "inertia invariants and conductor exponent of Theta")
    # permutation characters cannot separate sigma from sigma^2
    fix = lambda g: sum(1 for i in range(5) if g[i] == i)
    pairs = list(itertools.combinations(range(5), 2))
    fix2 = lambda g: sum(1 for a_, b_ in pairs if {g[a_], g[b_]} == {a_, b_})
    s2 = _compose(c5, c5)
    require(fix(c5) == fix(s2) and fix2(c5) == fix2(s2), "permutation characters agree on sigma and sigma^2")
    return {"quintic_census_5000": census, "theta_form": -1200}


def w04_index_cost():
    def indices(gens):
        (a1, b1), (a2, b2) = gens
        return (abs(a1 * b2 - a2 * b1), next(k for k in range(1, 100) if _in_lattice((k, -k), gens)), gcd(a1 + b1, a2 + b2))

    require([indices(g) for g in (((7, 0), (0, 1)), ((1, 0), (0, 7)), ((7, 0), (0, 7)))] == [(7, 7, 1), (7, 7, 1), (49, 7, 7)],
            "carrier table at 7")
    ceil_tests = alpha_tests = 0
    for kn, kd, K, sn, sd in itertools.product((1, 2, 3, 5), (7, 11, 13), (1, 2, 5), (3, 10, 37, 101, 1000), (1, 3, 7)):
        kappa, sx = Q(kn, kd), Q(sn, sd)
        aa = kappa / (2 * K)
        val = 2 * K * sx / kappa
        m = -((-val.numerator) // val.denominator)
        require(m >= sx / aa and m - 1 < sx / aa, "ceiling")
        c_min = sx * sx * (kappa / (K * sx) - Q(1, m))
        require(c_min >= aa * sx > aa * aa * (m - 1), "cost bound on the ceiling pair")
        ceil_tests += 1
        for alpha in (Q(1), Q(3, 2), Q(2), Q(5), Q(17, 3)):
            mm = alpha * sx
            c_alpha = sx * sx * (kappa / (K * sx) - 1 / mm)
            require(c_alpha / mm == kappa / (K * alpha) - 1 / alpha ** 2, "alpha form")
            require((c_alpha > 0) == (alpha > K / kappa), "positivity exactly for alpha > K/kappa")
            alpha_tests += 1
    require(all(Q(2) <= K / kappa for K, kappa in ((2, Q(1)), (5, Q(2, 3)))), "no positive cost on [1,2] when K >= 2 kappa")
    x, logb, C1, C4, m = 100, 10, 2, 5, 50
    require(C1 * m * m == 5000 <= x * logb * logb == 10000 < C4 * m * m == 12500, "B1 passes and B4 fails")
    require(not (10 <= m <= 20), "m = 50 lies outside the original window")
    require((1 - Q(4, 10 ** 2)) * 100 == 96 and not 95 >= 96, "coverage needs rank 96")
    r0 = 0
    for an, K2, sn in itertools.product(range(1, 6), range(1, 8), range(1, 16)):
        a0 = Q(an, 3)
        K = 2 * a0 * K2
        sx = Q(sn)
        for mm in (sx, Q(3, 2) * sx, 2 * sx):
            require(a0 / sx <= K / mm, "R0(x) = a/sqrt(x) satisfies the bound with c = 0")
            r0 += 1
    return {"ceiling_tests": ceil_tests, "alpha_tests": alpha_tests, "countermodel_instances": r0}


def stage_w11_04():
    res, listed = w04_custody()
    res.update(w04_graph())
    res.update(w04_supersingular(listed))
    for part in (w04_c4_and_ceilings, w04_ell11_contraction, w04_e0_chart, w04_dyadic, w04_matrix_controls,
                 w04_quintic, w04_index_cost):
        res.update(part())
    return res


# --------------------------------------------------------------------------
# Stage clash : head-to-head
# --------------------------------------------------------------------------
def clash_e0_ladder():
    """Radii |mu|^4 at the complex place of E0, in increasing order."""
    s3, s133, s15 = sqrt_bounds(Q(3)), sqrt_bounds(Q(133)), sqrt_bounds(Q(15, 4))
    ladder = [
        ("linear chart z = mu s, sqrt(15/4)", s15[0], s15[1]),
        ("ceiling, real four-equivariant charts, (1 + 2 sqrt 3)/2", (1 + 2 * s3[0]) / 2, (1 + 2 * s3[1]) / 2),
        ("ceiling, complex four-equivariant charts (BREAK), (2 + sqrt 133)/6", (2 + s133[0]) / 6, (2 + s133[1]) / 6),
        ("asymmetric certified disc (supplied value, BREAK complex chart), 1199/500", BREAK_W, BREAK_W),
        ("former four-equivariant ceiling and T1 threshold, 5/2", Q(5, 2), Q(5, 2)),
        ("certified disc of BUILD, 251/100", BUILD_W, BUILD_W),
        ("ceiling, even charts, 8/3", Q(8, 3), Q(8, 3)),
        ("ceiling, all charts, 529/96", Q(529, 96), Q(529, 96)),
    ]
    for (_, _, hi), (_, lo, _) in zip(ladder, ladder[1:]):
        require(hi < lo, "E0 ladder must be strictly increasing")
    # both discs are certified
    Lam, PX, PY, PQ = build_series()
    best, _ = witness_maxima_real(Lam, PX, PY, PQ, BUILD_DEN, BUILD_BCD, BUILD_N)
    require(all(v < 1 for v, _ in best) and max(build_circle()["majorant"]) < RADIUS ** 256, "BUILD disc certified")
    LamB, BX, BY, BQ = break_series()
    bestB = witness_maxima_complex(LamB, BX, BY, BQ, BREAK_DEN, BREAK_CONST, 1000, BREAK_N)
    require(all(v < 1 for v, _ in bestB) and max(break_circle()["majorant"]) < RADIUS ** 261, "BREAK disc certified")
    require((BREAK_W, BUILD_W) == (Q(1199, 500), Q(251, 100)), "the certified values are the ones in the ladder")
    lo4, hi4 = fourth_root_bounds(BUILD_W)[0], fourth_root_bounds(Q(529, 96))[1]
    thr = fourth_root_bounds(Q(5, 2))
    require(thr[1] < lo4, "T1: the supremum exceeds (5/2)^(1/4)")
    require(hi4 - lo4 > Q(1, 4), "T1: the four-digit value is not determined")
    return {
        "e0_ladder": [[name, float(lo)] for name, lo, _ in ladder],
        "t1_decision": "YES: sup |mu| >= (251/100)^(1/4) > (5/2)^(1/4)",
        "t1_bracket_mu": [float(lo4), float(hi4)],
        "t1_gap_equivariant_vs_all": float(BUILD_W - (2 + s133[1]) / 6),
    }


def clash_ell11():
    """11a1: both lower bounds, the t-scaling class, and the audit's chart z = mu s."""
    _V, Ws, _W2 = ell11_series()
    # the scaling chart t = mu s forces the order-two witness up to its constant; it fails at 39/100
    mu_bad = Q(39, 100)
    first = next(n for n in range(1, 332) if n != 2 and abs(Ws[n]) * mu_bad ** n > 1)
    require(first == 178, "first coefficient above one for t = (39/100) s")
    require(all(abs(Ws[n]) * Q(37, 100) ** n < 1 for n in range(1, 332)), "t = (37/100) s stays below one")
    # chart z = mu s in the uniformising coordinate: x = wp + 1/3, 2y + 1 = wp'
    g2, g3 = Q(124, 3), Q(2501, 27)
    K = 60
    c = wp_c(g2, g3, K)
    require((c[2], c[3], c[4]) == (Q(31, 15), Q(2501, 756), Q(961, 675)), "Laurent coefficients of wp")
    # the formal identity wp'^2 = 4 wp^3 - g2 wp - g3 through degree 12
    N = 12
    P = [Q(0)] * (N + 1)
    D = [Q(0)] * (N + 1)
    P[0], D[0] = Q(1), Q(-2)
    for k in range(2, N // 2 + 1):
        P[2 * k], D[2 * k] = c[k], (2 * k - 2) * c[k]
    P3 = smul(P, smul(P, P, N), N)
    lhs = smul(D, D, N)
    z4P = [Q(0)] * 4 + P[: N - 3]
    require(lhs == [4 * P3[n] - g2 * z4P[n] - (g3 if n == 6 else 0) for n in range(N + 1)], "Weierstrass equation")
    # completing the square: (2y+1)^2 = 4 (x^3 - x^2 - 10x - 20) + 1 with x = wp + 1/3
    ws = sp.Symbol("w")
    require(sp.expand(4 * ((ws + sp.Rational(1, 3)) ** 3 - (ws + sp.Rational(1, 3)) ** 2 - 10 * (ws + sp.Rational(1, 3)) - 20) + 1
                      - (4 * ws ** 3 - sp.Rational(124, 3) * ws - sp.Rational(2501, 27))) == 0, "g2, g3 of 11a1")
    # majorant c_k <= 2 (2k - 1) (7/10)^k: base cases k = 2, 3 and the induction step for n >= 4
    theta = Q(7, 10)
    require(all(c[k] <= 2 * (2 * k - 1) * theta ** k for k in range(2, K + 1)), "majorant through k = 60")
    for n in range(4, 200):
        S = sum((2 * m - 1) * (2 * (n - m) - 1) for m in range(2, n - 1))
        require(6 * S == 4 * n ** 3 - 12 * n * n - 10 * n + 30 and 6 * S <= (4 * n * n - 1) * (n - 3), "induction step")

    def chart(mu):
        p = {0: Q(1), 1: Q(0)}
        for k in range(2, K + 1):
            p[k] = c[k] * mu ** (2 * k)
        f2 = max(p[k] for k in range(2, K + 1))
        f3 = max((k - 1) * p[k] for k in range(2, K + 1))
        f4 = max(sum(p[i] * p[n - i] for i in range(n + 1)) for n in range(3, K + 1))
        return f2, f3, f4

    mu = Q(729, 1000)
    f2, f3, f4 = chart(mu)
    require(max(f2, f3, f4) < 1, "all exact coefficients below one at mu = 729/1000")
    qq = theta * mu * mu
    require(qq < Q(2, 5), "geometric ratio of the tail")
    tail3 = 2 * K * (2 * K + 1) * qq ** (K + 1) / (1 - Q(3, 2) * qq)
    tail4 = 4 * qq ** (K + 1) * ((2 * K + 1) + Q(K * (2 * (K + 1) ** 2 - 4 * (K + 1) + 3), 3)) / (1 - 2 * qq)
    require(tail3 < Q(1, 10 ** 15) and tail4 < Q(1, 10 ** 15), "majorant tail beyond k = 60")
    mu1 = Q(73, 100)
    bad = chart(mu1)
    require(bad[1] > 1 and (g3 / 14) * mu1 ** 6 > 1, "the chart fails at 73/100")
    require(Q(378, 2501) == 14 / g3 and mu ** 6 < Q(378, 2501) < mu1 ** 6, "class supremum (378/2501)^(1/6)")
    # every coefficient is increasing in mu, and at 73/100 the only ones above one are the two equal to
    # 2 c_3 mu^6 (order three at s^3, order four at s^2); the order-three one cannot be adjusted because
    # the order-two witness is even.  Hence the class supremum is exactly (378/2501)^(1/6), attained.
    p1 = {0: Q(1), 1: Q(0)}
    for k in range(2, K + 1):
        p1[k] = c[k] * mu1 ** (2 * k)
    require(max(p1[k] for k in range(2, K + 1)) < 1, "order two at 73/100")
    require(max((k - 1) * p1[k] for k in range(2, K + 1) if k != 3) < 1, "order three at 73/100 away from s^3")
    require(max(sum(p1[i] * p1[n - i] for i in range(n + 1)) for n in range(4, K + 1)) < 1,
            "order four at 73/100 away from s^2")
    require(2 * p1[3] == sum(p1[i] * p1[3 - i] for i in range(4)) > 1, "the two binding coefficients coincide")
    q1 = theta * mu1 * mu1
    require(q1 < Q(2, 5) and 4 * q1 ** (K + 1) * ((2 * K + 1) + Q(K * (2 * (K + 1) ** 2 - 4 * (K + 1) + 3), 3))
            / (1 - 2 * q1) < Q(1, 10 ** 15), "majorant tail at 73/100")
    top = fourth_root_bounds(Q(529, 496))[0]
    ladder = [Q(3, 16), Q(1, 4), Q(37, 100), Q(3717, 10000), Q(39, 100), mu, Q(73, 100), top]
    require(all(a < b for a, b in zip(ladder, ladder[1:])), "11a1 ladder")
    mpmath.mp.dps = 20
    return {
        "ell11_t_scaling_fails_at_39_100_degree": first,
        "ell11_audit_chart_mu": fr(mu),
        "ell11_audit_chart_maxima": [float(f2), float(f3), float(f4)],
        "ell11_z_scaling_supremum": float(mpmath.mpf(378) / 2501) ** (1.0 / 6),
        "ell11_height_witnesses": {"BREAK log 4": float(mpmath.log(4)), "BUILD log(100/37)": float(mpmath.log(mpmath.mpf(100) / 37)),
                                   "audit log(1000/729)": float(mpmath.log(mpmath.mpf(1000) / 729))},
        "ell11_height_lower_bound": float(-mpmath.log(mpmath.mpf(529) / 496) / 4),
    }


def clash_frobenius_and_index():
    lifts = quintic_lifts()
    build_eps = {5: 24, 7: 1, 11: 120}
    break_delta = {5: 16, 7: 15, 11: 28}
    for p in (5, 7, 11):
        m = p * p
        require(lifts[p][2] == build_eps[p] and lifts[p][1] == break_delta[p], "both tables against the lift")
        require(build_eps[p] * SQRT_DISC % m == break_delta[p], "epsilon * 41959 = Delta_sigma modulo p^2")
    # the two ceilings coincide: ceil(sqrt(x)/a) with a = kappa/(2K) is ceil(2 K sqrt(x)/kappa)
    for kn, kd, K, sn in itertools.product((1, 2, 3), (5, 7), (1, 2, 3), (4, 9, 50)):
        kappa, sx = Q(kn, kd), Q(sn)
        v1, v2 = sx / (kappa / (2 * K)), 2 * K * sx / kappa
        require(v1 == v2, "ceiling arguments agree")
    return {"frobenius_tables_agree": True, "index_tables_agree": True}


def clash_rank_loss():
    """Strict rank loss beyond the [1+i] graph."""
    # (a) the calibration: divisor 1105 and bound 294 on the same minor; mutations break exactly one hypothesis
    def detA(a, b, c):
        return det_int([[1, 1, a], [1, 4, b], [16, 81, c]])

    require(detA(-1, 2, 49) == 0 and 294 < 1105, "calibration")
    require(detA(-1, 2, 0) == -147 and detA(-1, -2, 49) == 260 and detA(-1, 2, 1154) == 3315, "mutations of both responses")
    require(all(v % 1105 != 0 for v in (-147, 260)) and 3315 % 1105 == 0 and 3315 > 294, "which hypothesis each mutation breaks")
    # (b) the product window of BUILD has full rank
    require(det_int([[Q(0), Q(1), Q(1)], [Q(1), Q(0), Q(1, 3)], [Q(0), Q(2, 5), Q(31, 15)]]) == Q(-5, 3), "no rank loss on the product")
    # (c) the graph of multiplication by 2: X = x(P)^2, Z2 = x(P) x(2P), relation 4 (X - 2) Z2 = (X + 2)^2
    pts = e0_points(14)
    rows = []
    for n in range(1, 8):
        x = pts[n - 1][0]
        x2 = pts[2 * n - 1][0]
        require(ec_add(pts[n - 1], pts[n - 1], -2)[0] == x2, "2 (n P0) = (2n) P0")
        X, Z2 = x * x, x * x2
        require(4 * (X - 2) * Z2 == (X + 2) ** 2, "relation on the graph of [2]")
        rows.append([Q(1), X, Z2, X * X, X * Z2, Z2 * Z2])
    rank, kernel = rank_kernel(rows)
    require(rank == 5 and len(kernel) == 1, "degree two on the graph of [2]: rank 5 of 6")
    k = kernel[0]
    scale = Q(-4) / k[0]
    require([v * scale for v in k] == [-4, -4, -8, -1, 4, 0], "the kernel is the multiplication-by-2 relation")
    rank1, _ = rank_kernel([r[:3] for r in rows])
    require(rank1 == 3, "no degree one relation on the graph of [2]")
    # (d) the graph of translation by P0, Z3 = x(P) x(P + P0): its plane image has degree above two,
    #     so degree two shows no rank loss at all
    rows3 = []
    for n in range(1, 8):
        x, xn = pts[n - 1][0], pts[n][0]
        X, Z3 = x * x, x * xn
        rows3.append([Q(1), X, Z3, X * X, X * Z3, Z3 * Z3])
    require(rank_kernel(rows3)[0] == 6, "translate pairing: full rank in degree two")
    return {"rank_loss_graph_of_2": [rank, 6], "rank_loss_translate_pairing": [6, 6]}


def clash_scoreboard():
    lat, _agm, _bin, _t4 = lambda_enclosures()
    require(lat[0] > 2, "period enclosure available")
    board = {
        "E0 lower bound": "BUILD 251/100 > BREAK 1199/500 (supplied value)",
        "E0 four-equivariant ceiling": "BREAK (2+sqrt133)/6 < supplied 5/2",
        "11a1 lower bound": "audit 729/1000 > BUILD 37/100 > BREAK 1/4 > supplied 3/16",
        "T1": "decision YES (BUILD); four-digit value OPEN",
        "T2": "slope 7/8 on y^2 = x^3 - x (BREAK); BUILD abstains",
        "T3": "directions verified; new witness -0.7499310737 (BUILD)",
        "unexpected relation": "none in either response; graph class excluded in every degree (BREAK)",
        "Frobenius tables": "agree at 5, 7, 11",
        "IndexLe tables": "agree at 7",
    }
    return {"scoreboard": board}


def stage_clash():
    res = {}
    for part in (clash_e0_ladder, clash_ell11, clash_frobenius_and_index, clash_rank_loss, clash_scoreboard):
        res.update(part())
    return res


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("w11_03", stage_w11_03),
    ("w11_04", stage_w11_04),
    ("clash", stage_clash),
]


def max_rss_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def atomic_write_json(path, payload):
    path = Path(path)
    with tempfile.NamedTemporaryFile("w", dir=str(path.parent), prefix=".ckpt_", suffix=".json", delete=False) as fh:
        json.dump(payload, fh, indent=1, sort_keys=True)
        tmp = fh.name
    os.replace(tmp, path)


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    ground = str(sp.polys.domains.GROUND_TYPES)
    saved = {}
    if args.resume and args.checkpoint and args.checkpoint.exists():
        data = json.loads(args.checkpoint.read_text())
        if data.get("sha256_prefix") == sha[:16] and data.get("ground_types") == ground:
            saved = data.get("stages", {})
    selected = [s for s in STAGES if args.stage in ("all", s[0])]
    done, resumed = dict(saved), []
    signal.signal(signal.SIGALRM, _alarm)
    for name, fn in selected:
        if name in saved:
            resumed.append(name)
            if emit:
                print(f"[STAGE {name}] RESUMED | saved_time={saved[name]['time']:.3f}s", file=sys.stderr)
            continue
        t0 = time.perf_counter()
        signal.alarm(args.stage_timeout)
        try:
            result = json.loads(json.dumps(fn()))
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": result, "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(
                args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done}
            )
    runtime = time.perf_counter() - t_start
    summary = {
        "script": SCRIPT_NAME,
        "stage": args.stage,
        "ground_types": ground,
        "sha256": sha,
        "resumed": resumed,
        "results": {name: done[name]["result"] for name, _ in selected},
    }
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(
            f"PASS: {SCRIPT_NAME} | stage={args.stage} | ground={ground} | sha256={sha[:16]} | "
            f"runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB"
        )
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "clash", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["clash"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"], "resumed results differ from computed results")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)
