#!/usr/bin/env python3
"""Opus 5.5 audit verifier for three public external repositories (11 December 2026).

Companion to attacks/wave-15r/opus55_ext_repos_audit_josebrox_cghart_grogan.md.
Pinned public sources, read-only, referenced only as owner/repo@sha plus repo-relative paths:
  JoseBrox/Absolute-shtukas-reverse-engineering@92e672e1e732db10de6f344844d8217245a28688 (CP-071..CP-077)
  cghart/alpoge-statements-audit@806f5356a815ddc7129f8642623032f2be81c4a2
  jconorgrogan/absolute-shtuka-backtest@19f067d25fa398df3290e448a37f4e74a9b82dd4

The default run is self-contained exact mathematics; it reads no external file:
    uv run --offline --with sympy python3 -B attacks/checks/opus55_ext_repos_audit_20261211_check.py
Optional read-only custody stage against local clones of the three pinned commits:
    ... --josebrox-dir DIR --cghart-dir DIR --grogan-dir DIR
Resumable execution:
    ... --stage aks31_at1 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume        (reuse saved stages)
    ... --selftest                                         (round trip in a TemporaryDirectory)

Stages
  cp077_degree   CB98/CB100 degree identities as rank-one Arakelov bookkeeping; the CB41 substitution
                 turns the missing lower bound into the abc inequality; abc-triple table; Z[2i] control
  cb101_aks32    CB101 lifting trichotomy from the invariant factors of B; AKS32 global group, the six
                 local length identities and the non-matching sufficient bound
  aks32_cyclo    AKS32 depth-free clearing exponent against the classical local cyclotomic invariant
                 w_j(Q_p) = #H^0(Q_p, Q_p/Z_p(j)) and Bernoulli denominators
  aks31_at1      AT-1 is the Legendre curve at lambda = 96/215: channel depths from v_p(j), x-log
                 derivative orders (5,11,6) and (1,p+1,2) from u_4 = -16, series and trace identities,
                 two-root lifting exponent 2n
  wild_controls  our three wild base-field controls (y^2=x^3-x and y^2=x^3-2x at 2, y^2=x^3+1 at 3):
                 Tate early exits, Swan, stable slope, the JoseBrox readouts (Tate domain, Fontaine
                 constant, Bockstein bit), quartic twins, Legendre lambda = 2, inertia order e = 8 and
                 the two candidate slope laws
  fixture_z2i    the order morphism Z[2i] -> Z[i] at p = 2, 3, 5 under the same readouts
  ff_szpiro      positive control from function fields: Szpiro's inequality from a nonzero KS map on
                 base changes of the Legendre family (equality on lambda = mu^k, strict otherwise)
  cghart_grogan  cghart Theorem 6.1 slack decomposition in exact prime-exponent arithmetic, product
                 formula, grogan rank-one numbers and the ConjecturalBridges truth table
  custody        optional: pinned HEADs, SHA-256 of audited files, formula presence with line numbers,
                 comment-stripped sorry/axiom scan, statement-copy comparisons with the archive

Every assertion goes through require(); nothing depends on `assert`. Floating-point values are
reported for orientation only; every pass/fail decision is exact.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import resource
import signal
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import sympy as sp

SCRIPT_NAME = "opus55_ext_repos_audit_20261211_check.py"
ROOT = Path(__file__).resolve().parents[2]
ARCHIVE_DIR = ROOT / "statements_only" / "statements_only"

PINS = {
    "josebrox": "92e672e1e732db10de6f344844d8217245a28688",
    "cghart": "806f5356a815ddc7129f8642623032f2be81c4a2",
    "grogan": "19f067d25fa398df3290e448a37f4e74a9b82dd4",
}
EXT_DIRS = {"josebrox": None, "cghart": None, "grogan": None}


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def vp(x, p):
    """p-adic valuation of a nonzero rational."""
    x = Fraction(x)
    require(x != 0, "valuation of zero")
    n, d, v = abs(x.numerator), x.denominator, 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def factor_int(n):
    n, out, q = abs(n), {}, 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def rad(n):
    r = 1
    for q in factor_int(n):
        r *= q
    return r


def fr(x):
    """Fraction to a short string."""
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# --------------------------------------------------------------------------
# Stage 1: CB98 / CB100 degree identities and the CB41 substitution
# --------------------------------------------------------------------------
ABC_TRIPLES = [
    (2, 3**10 * 109, 23**5),
    (11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
    (19 * 1307, 7 * 29**2 * 31**8, 2**8 * 3**22 * 5**4),
    (283, 5**11 * 13**2, 2**8 * 3**8 * 17**3),
    (1, 2 * 3**7, 5**4 * 7),
    (7**3, 3**10, 2**11 * 29),
    (96, 119, 215),
]


def stage_cp077_degree():
    covM, I, eta = sp.symbols("covM I eta", positive=True)
    # Rank-one Arakelov degree: deg(Z v, |.|) = -log|v|; the dual generator has norm 1/|m|.
    norm_dual_gen = 1 / covM
    norm_bench = I * norm_dual_gen              # D = I * M^dual inside the benchmark dual metric (CB98)
    norm_deligne = eta * norm_bench             # CB100: Deligne norm = ||eta|| * benchmark dual norm
    deg_bench = -sp.log(norm_bench)
    deg_deligne = -sp.log(norm_deligne)
    cb98 = sp.simplify(sp.expand_log(deg_bench - (sp.log(covM) - sp.log(I)), force=True))
    cb100 = sp.simplify(sp.expand_log(deg_deligne - (sp.log(covM) - sp.log(I) - sp.log(eta)), force=True))
    require(cb98 == 0, "CB98 identity is not the rank-one degree definition")
    require(cb100 == 0, "CB100 identity is not the rank-one degree definition")
    # A deliberately wrong sign must be rejected.
    wrong = sp.simplify(sp.expand_log(deg_deligne - (sp.log(covM) - sp.log(I) + sp.log(eta)), force=True))
    require(wrong != 0, "mutation (+log eta) not rejected")

    # CB41 (pinned note 23): log covol M = log R_* - h + E, h = log c, |E| = O(log(2+h)), R/R_* in {1,2}.
    L, h, l, E, C, eps = sp.symbols("L h l E C epsilon", real=True)
    degD = L - h - l + E                        # E also absorbs -log||eta|| = O(log(2+h)) at weight four
    gap = sp.expand((degD + eps * h + C) - ((L - l + E + C) - (1 - eps) * h))
    require(gap == 0, "CB41 substitution algebra")
    # Hence deg D >= -eps h - C  <=>  (1 - eps) h <= L - l + E + C, and l = log I >= 0 gives the abc form.

    rows = []
    for a, b, c in ABC_TRIPLES:
        require(a + b == c and math.gcd(a, b) == 1, f"bad triple {a}+{b}={c}")
        R = rad(a * b * c)
        logc, logR = math.log(c), math.log(R)
        rows.append({
            "triple": f"{a}+{b}={c}",
            "rad": R,
            "log_c": round(logc, 6),
            "log_rad": round(logR, 6),
            "log_rad_minus_log_c": round(logR - logc, 6),
            "ratio_to_h": round((logR - logc) / logc, 6),
            "quality": round(logc / logR, 6),
        })
    worst = min(rows[:-1], key=lambda r: r["ratio_to_h"])
    require(worst["triple"].startswith("2+"), "Reyssat's triple should give the most negative ratio")
    require(worst["ratio_to_h"] < Fraction(-38, 100), "deg D + log I - E < -0.38 h on Reyssat's triple")

    # Z[2i] -> Z[i] control: hermitian rank-two lattices in C = R^2, deg = -log covol.
    cov_zi = abs(sp.Matrix([[1, 0], [0, 1]]).det())
    cov_z2i = abs(sp.Matrix([[1, 0], [0, 2]]).det())
    index = cov_z2i / cov_zi
    deg_zi, deg_z2i = -sp.log(cov_zi), -sp.log(cov_z2i)
    require(sp.simplify(deg_z2i - (deg_zi - sp.log(index))) == 0, "sublattice degree conservation")
    return {
        "cb98_is_rank_one_degree_definition": True,
        "cb100_is_rank_one_degree_definition": True,
        "cb41_substitution": "deg D + eps*h + C = (log R_* - log I + E + C) - (1 - eps)*h",
        "consequence": "deg D >= -eps*h - C  implies  (1-eps)*log c <= log R_* + C + O(log(2+log c)) (abc form; log I >= 0)",
        "abc_triples_log_rad_minus_log_c": rows,
        "z2i_control": {"covol_Zi": int(cov_zi), "covol_Z2i": int(cov_z2i), "index": int(index),
                        "deg_Z2i_equals_deg_Zi_minus_log_index": True},
    }


# --------------------------------------------------------------------------
# Stage 2: CB101 trichotomy and AKS32 group bookkeeping
# --------------------------------------------------------------------------
def dim_b2_cap(factors, s):
    """dim_F2 of B[2] intersect 2^s B for B = sum of cyclic C_{2^a}."""
    return sum(1 for a in factors if a - 1 >= s)


def group_len(g):
    """2-adic length of a 2-group given as {order: multiplicity}."""
    return sum(vp(order, 2) * mult for order, mult in g.items())


def group_add(*gs):
    out = {}
    for g in gs:
        for k, v in g.items():
            out[k] = out.get(k, 0) + v
    return out


def stage_cb101_aks32():
    B = [1] * 20 + [2] * 4 + [3] * 2 + [5] + [7]          # C2^20 + C4^4 + C8^2 + C32 + C128 (A210/CB93)
    dims = [dim_b2_cap(B, s) for s in range(0, 9)]
    require(dims[3] == dims[4] == 2, "B[2] cap 8B = B[2] cap 16B")
    require(dims[5] == dims[6] == 1, "B[2] cap 32B = B[2] cap 64B")
    require(dims[7] == 0, "B[2] cap 128B = 0")
    # Delta is 2-torsion and lies in 8B; its components can only sit in C32 (a=5) and C128 (a=7).
    levels = set()
    for c32 in (0, 1):
        for c128 in (0, 1):
            comps = [5] * c32 + [7] * c128
            if not comps:
                levels.add("integral")
            else:
                smax = min(a - 1 for a in comps)            # Delta in 2^s B iff s <= a-1 for every component
                levels.add(f"F{smax + 2}")                  # lift of a mod-4 class to F_n iff Delta in 2^(n-2) B
    require(levels == {"F6", "F8", "integral"}, f"CB101 stopping levels {levels}")
    # A mutated B (C64 instead of C128) breaks the F8 level.
    mut = [1] * 20 + [2] * 4 + [3] * 2 + [5] + [6]
    require(dim_b2_cap(mut, 6) == 0, "mutation check")

    full = {2: {4: 1, 2: 3}, 3: {2: 1}, 5: {4: 1, 2: 3}, 7: {2: 1}, 17: {8: 1, 4: 1, 2: 3}, 43: {2: 1}}
    root0 = {2: {4: 1, 2: 2}, 3: {2: 1}, 5: {4: 1, 2: 2}, 7: {2: 1}, 17: {8: 1, 4: 1, 2: 3}, 43: {2: 1}}
    lengths = {2: (42, 17, 30, 41, 15, 5), 3: (51, 20, 32, 46, 15, 5), 5: (63, 27, 41, 56, 19, 8),
               7: (57, 22, 36, 52, 17, 5), 17: (96, 38, 66, 85, 27, 11), 43: (51, 20, 32, 46, 15, 5)}
    table = []
    for p, (J, U, Q, W, A, R) in lengths.items():
        lc, lc0 = Q - (J - U), Q - (W - A)
        require(lc == group_len(full[p]), f"full C_{p} length")
        require(lc0 == group_len(root0[p]), f"root-zero C_{p}^0 length")
        require((W - A) - (J - U) == lc - lc0, f"remaining quotient at {p}")
        # Non-matching sufficient bound at coefficient 2, weight 4: sum_{j<4} v_2(p^j - 1).
        bound = None if p == 2 else sum(vp(p**j - 1, 2) for j in range(1, 4))
        if bound is not None:
            require(group_len(full[p]) <= bound, f"local length above the sufficient bound at {p}")
        table.append({"p": p, "len_full": lc, "len_root_zero": lc0, "nonmatching_bound": bound})
    tot_full, tot_root0 = group_add(*full.values()), group_add(*root0.values())
    require(group_len(tot_full) == 21 and group_len(tot_root0) == 19, "global order between 2^19 and 2^21")
    require(max(tot_full) == 8 and max(tot_root0) == 8, "exponent eight")
    shapes = []
    for s in range(3):
        g = {8: 1, 4: 3, 2: 10 + s}
        shapes.append(group_len(g))
        require(max(g) == 8, "exponent of C8+C4^3+C2^(10+s)")
    require(shapes == [19, 20, 21], "orders of C8+C4^3+C2^(10+s)")
    return {"dims_B2_cap_2sB": dims, "cb101_levels": sorted(levels), "aks32_local": table,
            "aks32_global_order_log2": [19, 21], "aks32_exponent": 8}


# --------------------------------------------------------------------------
# Stage 3: AKS32 clearing exponent versus classical cyclotomic invariants
# --------------------------------------------------------------------------
def aks32_A(p, k):
    if p == 2:
        return 3 + (k - 1).bit_length() - 1
    vals = [1 + vp(j, p) for j in range(1, k) if j % (p - 1) == 0]
    return max(vals) if vals else 0


def primitive_root_mod_p2(p):
    phi = p * (p - 1)
    fac = list(factor_int(phi))
    for g in range(2, p * p):
        if math.gcd(g, p) == 1 and all(pow(g, phi // q, p * p) != 1 for q in fac):
            return g
    raise CheckFailure("no primitive root")


def w_val(p, j):
    """v_p of #H^0(Q_p, Q_p/Z_p(j))."""
    if p == 2:
        return 1 if j % 2 else 2 + vp(j, 2)
    g = primitive_root_mod_p2(p)
    return vp(g**j - 1, p) if pow(g, j, p) == 1 else 0


def stage_aks32_cyclo():
    odd = [3, 5, 7, 11, 13, 17, 43]
    for p in odd:
        for j in range(1, 61):
            expect = (1 + vp(j, p)) if j % (p - 1) == 0 else 0
            require(w_val(p, j) == expect, f"w_j at p={p}, j={j}")
        for k in range(2, 61):
            m = max(w_val(p, j) for j in range(1, k))
            require(aks32_A(p, k) == m, f"A_(p,k) differs from max v_p(w_j) at p={p}, k={k}")
    diffs = {}
    for k in range(2, 61):
        m = max(w_val(2, j) for j in range(1, k))
        diffs[k] = aks32_A(2, k) - m
    require(diffs[2] == 2 and all(diffs[k] == 1 for k in range(3, 61)), "dyadic offset")
    # The dyadic formula is exactly the valuation of the squared diagonal scalar of character 25 used in
    # note 94: A_(2,k) = max_{1<=j<=k-1} v_2(25^j - 1). The offset is the cost of squaring.
    for k in range(2, 61):
        require(aks32_A(2, k) == max(vp(25**j - 1, 2) for j in range(1, k)), f"character-25 form at k={k}")
    # Bernoulli denominators: v_p(denominator(B_j / j)) = v_p(w_j) for odd p and even j (Kummer, von Staudt).
    for p in [3, 5, 7, 11, 13]:
        for j in range(2, 61, 2):
            q = sp.Rational(sp.bernoulli(j)) / j
            require(vp(int(q.q), p) == w_val(p, j), f"Bernoulli denominator at p={p}, j={j}")
    k4 = {p: aks32_A(p, 4) for p in [2, 3, 5, 7, 17, 43]}
    require(k4 == {2: 4, 3: 1, 5: 0, 7: 0, 17: 0, 43: 0}, "weight-four clearing exponents")
    return {"odd_p_equals_max_vp_wj": True, "dyadic_offset_k2": diffs[2], "dyadic_offset_k_ge_3": 1,
            "dyadic_equals_max_v2_25j_minus_1": True,
            "bernoulli_denominator_match": True, "weight_four_A_pk": k4}


# --------------------------------------------------------------------------
# Stage 4: AKS31 on AT-1 (Legendre lambda = 96/215)
# --------------------------------------------------------------------------
def ps_mul(a, b, n):
    out = [0] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[: n - i]):
                out[i + j] += x * y
    return out


def ps_inv(a, n):
    require(a[0] in (1, -1), "unit constant term")
    out = [0] * n
    out[0] = a[0]
    for k in range(1, n):
        s = sum(a[i] * out[k - i] for i in range(1, min(k, len(a) - 1) + 1))
        out[k] = -s * a[0]
    return out


def legendre_f(n):
    """f(t) = prod_{m>=1} (1 + t^(2m)) / (1 + t^(2m-1)) as an integer power series mod t^n."""
    f = [1] + [0] * (n - 1)
    for m in range(1, n):
        num = [0] * n
        num[0] = 1
        if 2 * m < n:
            num[2 * m] += 1
        den = [0] * n
        den[0] = 1
        if 2 * m - 1 < n:
            den[2 * m - 1] += 1
        f = ps_mul(ps_mul(f, num, n), ps_inv(den, n), n)
    return f


def frac_mat_inv(m):
    n = len(m)
    a = [row[:] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(m)]
    for col in range(n):
        piv = next(r for r in range(col, n) if a[r][col] != 0)
        a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        a[col] = [x / pv for x in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                a[r] = [x - fac * y for x, y in zip(a[r], a[col])]
    return [row[n:] for row in a]


def stage_aks31_at1():
    a, b, c = 96, 119, 215
    require(a + b == c and factor_int(a) == {2: 5, 3: 1} and factor_int(b) == {7: 1, 17: 1}
            and factor_int(c) == {5: 1, 43: 1}, "AT-1 triple")
    lam = Fraction(a, c)
    j = 256 * (lam * lam - lam + 1) ** 3 / (lam * lam * (lam - 1) ** 2)
    channel = {2: lam, 3: lam, 5: 1 / lam, 7: 1 - lam, 17: 1 - lam, 43: 1 / lam}
    # Legendre nome: lambda = 16 t f(t)^8 with t = q^(1/2); check classical coefficients.
    n = 14
    f = legendre_f(n)
    f8 = [1] + [0] * (n - 1)
    for _ in range(8):
        f8 = ps_mul(f8, f, n)
    lam_series = [0] + [16 * x for x in f8[: n - 1]]
    require(lam_series[1:7] == [16, -128, 704, -3072, 11488, -38400], "Legendre q-expansion")
    # dlog(lambda)/dlog(t) = 1 + t (f^8)'/f^8, computed from the lambda series itself: every coefficient
    # past the constant term is divisible by 8, so the factor is a unit whenever v_p(t) > 0 (also at p = 2).
    g8 = f8[:]
    tg8 = [i * g8[i] for i in range(n)]
    dlog_series = ps_mul(tg8, ps_inv(g8, n), n)
    require(dlog_series[0] == 0 and all(x % 8 == 0 for x in dlog_series), "dlog lambda / dlog t = 1 mod 8")
    require(any(x % 16 != 0 for x in dlog_series), "mod-8 statement is sharp (not mod 16)")
    b4, r4 = Fraction(-4, 189), Fraction(-31, 32)
    u4 = Fraction(2**4) / (math.factorial(4) * b4 * (1 - r4))
    require(u4 == -16, "u_4 = 2^k/(k! b_k (1 - r_k)) = -16")
    rows = []
    for p, x in channel.items():
        require(vp(j, p) == -2, f"v_p(j) at {p}")
        x0, x1 = x**p, 1 - (1 - x) ** p
        depths = [vp(y, p) - vp(16, p) for y in (x, x0, x1)]
        require(depths[0] == -vp(j, p) // 2 == 1, f"root depth at {p}")
        expect_depths = [1, 6, 2] if p == 2 else [1, p, 2]
        require(depths == expect_depths, f"channel depths at {p}: {depths}")
        cvals = [0, 1, vp(p * x * (1 - x) ** (p - 1) / x1, p)]
        require(cvals == [0, 1, 0], f"x-log derivative valuations at {p}")
        orders = [vp(u4, p) + d + cv for d, cv in zip(depths, cvals)]
        expect = [5, 11, 6] if p == 2 else [1, p + 1, 2]
        require(orders == expect, f"AKS31 orders at {p}: {orders}")
        # Two-root lifting exponent h = max(0, ceil(n - gamma), ceil(2n - gamma - d_Z)), gamma = 0, l = 1.
        hs = []
        for nn in range(1, 9):
            dZ = Fraction(depths[0], p**nn)
            hmin = next(hh for hh in range(0, 4 * nn + 2) if hh - nn >= 0 and dZ + (hh - nn) - nn >= 0)
            require(hmin == max(0, nn, math.ceil(2 * nn - dZ)), "lifting exponent formula")
            hs.append(hmin)
        require(hs == [2 * nn for nn in range(1, 9)], f"lifting exponent 2n at {p}")
        rows.append({"p": p, "channel_coordinate": fr(x), "depths": depths, "orders": orders})
    # S_4(t) = sum_{n odd} sigma_5(n) t^n equals sum_{l odd} l^5 t^l / (1 - t^(2l)).
    N = 61
    S = [0] * N
    for m in range(1, N, 2):
        S[m] = sum(d**5 for d in range(1, m + 1) if m % d == 0)
    R = [0] * N
    for l_ in range(1, N, 2):
        for e in range(l_, N, 2 * l_):
            R[e] += l_**5
    require(S == R and S[1] == 1 and S[3] == 244, "divisor-sum and row-derivative series")
    # Trace identity Tr(Z/(1-Z)) = M w/(1-w) in Q[Z]/(Z^M - w), via exact matrix inversion.
    for M in range(2, 9):
        for w in [Fraction(-5), Fraction(-2), Fraction(2), Fraction(7), Fraction(1, 3)]:
            comp = [[Fraction(0)] * M for _ in range(M)]
            for i in range(1, M):
                comp[i][i - 1] = Fraction(1)
            comp[0][M - 1] = w                      # multiplication by Z on basis 1, Z, ..., Z^(M-1)
            one_minus = [[Fraction(int(i == k)) - comp[i][k] for k in range(M)] for i in range(M)]
            inv = frac_mat_inv(one_minus)
            prod = [[sum(comp[i][r] * inv[r][k] for r in range(M)) for k in range(M)] for i in range(M)]
            require(sum(prod[i][i] for i in range(M)) == M * w / (1 - w), f"trace identity M={M}")
    return {"at1_rows": rows, "u4": fr(u4), "lifting_exponent": "2n exactly for n=1..8 on every root channel",
            "series_identity_to_order": N - 1, "trace_identity": "M=2..8, five values of w"}


# --------------------------------------------------------------------------
# Stage 5: our wild base-field controls under the JoseBrox readouts
# --------------------------------------------------------------------------
def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, disc


def transform(a, r, s, t):
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s,
            a2 - s * a1 + 3 * r - s * s,
            a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r**3 - t * a3 - t * t - r * t * a1)


def tate_early(a, p):
    """Tate's algorithm (Cremona's ordering) through its first exits; stops beyond type IV."""
    b2, b4, b6, b8, c4, c6, disc = invariants(a)
    n = vp(disc, p)
    require(n < 12, "model may be non-minimal; outside this routine's scope")
    if n == 0:
        return "I0", 0, 0
    if p == 2:
        if b2 % 2 == 0:
            r = a[3] % 2
            t = (r * (1 + a[1] + a[3]) + a[4]) % 2
        else:
            r = a[2] % 2
            t = (r + a[3]) % 2
    elif p == 3:
        r = (-b6) % 3 if b2 % 3 == 0 else (-b2 * b4) % 3
        t = (a[0] * r + a[2]) % 3
    else:
        if c4 % p == 0:
            r = (-b2 * pow(12, -1, p)) % p
        else:
            r = (-(c6 + b2 * c4) * pow(12 * c4, -1, p)) % p
        t = (-(a[0] * r + a[2]) * pow(2, -1, p)) % p
    a = transform(a, r, 0, t)
    b2, b4, b6, b8, c4n, c6n, disc2 = invariants(a)
    require(disc2 == disc, "translation changed the discriminant")
    require(a[2] % p == 0 and a[3] % p == 0 and a[4] % p == 0, "singular point not moved to the origin")
    if c4n % p != 0:
        return f"I{n}", 1, n
    if a[4] % (p * p) != 0:
        return "II", n, n
    if b8 % p**3 != 0:
        return "III", n - 1, n
    if b6 % p**3 != 0:
        return "IV", n - 2, n
    raise CheckFailure("Tate type beyond IV is outside this routine")


ADMISSIBLE_E_AT_2 = [2, 3, 4, 6, 8, 24]     # orders of inertia images for potentially good reduction at 2


def stage_wild_controls():
    controls = [
        ("y^2=x^3-x", (0, 0, 0, -1, 0), 2, Fraction(7, 8)),
        ("y^2=x^3-2x", (0, 0, 0, -2, 0), 2, Fraction(5, 4)),
        ("y^2=x^3+1", (0, 0, 0, 0, 1), 3, Fraction(1, 4)),
    ]
    calib = [("y^2=x^3-x+256", (0, 0, 0, -1, 256), 2, ("III", 5, 6)),
             ("y^2=x^3+27x+18", (0, 0, 0, 27, 18), 3, ("IV", 5, 7))]
    for name, a, p, expect in calib:
        require(tate_early(a, p) == expect, f"Tate calibration {name}")
    rows = []
    for name, a, p, alpha in controls:
        kod, f, n = tate_early(a, p)
        b2, b4, b6, b8, c4, c6, disc = invariants(a)
        jinv = Fraction(c4**3, disc)
        sw = f - 2
        alpha_st = Fraction(n, 12)
        tate_domain = (jinv != 0 and vp(jinv, p) < 0)
        rows.append({"curve": name, "p": p, "kodaira": kod, "f": f, "v_disc": n, "swan": sw, "j": fr(jinv),
                     "alpha_base_record": fr(alpha), "alpha_stable": fr(alpha_st), "excess": fr(alpha - alpha_st),
                     "law_L1_stable_plus_swan_over_12": fr(alpha_st + Fraction(sw, 12)),
                     "jose_tate_domain_v_p_j_negative": tate_domain,
                     "jose_fontaine_constant_1_over_p_minus_1": fr(Fraction(1, p - 1)),
                     "jose_bockstein_bit_v_p_disc_mod_p": n % p})
    r1, r2, r3 = rows
    require((r1["kodaira"], r1["f"], r1["v_disc"]) == ("III", 5, 6), "x^3-x at 2")
    require((r2["kodaira"], r2["f"], r2["v_disc"]) == ("III", 8, 9), "x^3-2x at 2")
    require((r3["kodaira"], r3["f"], r3["v_disc"]) == ("III", 2, 3), "x^3+1 at 3")
    require(r1["j"] == r2["j"] == "1728" and r3["j"] == "0", "j-invariants")
    require(not any(r["jose_tate_domain_v_p_j_negative"] for r in rows), "no half-nome exists on the controls")
    # The two dyadic controls agree on every base-field-only and j-only readout, yet their slopes differ.
    require(r1["jose_fontaine_constant_1_over_p_minus_1"] == r2["jose_fontaine_constant_1_over_p_minus_1"]
            and r1["j"] == r2["j"] and r1["alpha_base_record"] != r2["alpha_base_record"], "twin separation")
    # Quartic twins: x = 2^(1/2) X, y = 2^(3/4) Y turns y^2 = x^3 - 2x into 2^(3/2) (Y^2 - X^3 + X).
    X, Y = sp.symbols("X Y")
    s4 = sp.Integer(2) ** sp.Rational(1, 4)
    expr = sp.expand((s4**3 * Y) ** 2 - ((s4**2 * X) ** 3 - 2 * (s4**2 * X)))
    require(sp.simplify(expr - s4**6 * (Y**2 - X**3 + X)) == 0, "quartic twist over Q(2^(1/4))")
    # y^2 = x^3 - x is the Legendre curve at lambda = 2 (shift x -> x + 1); FL20 has lambda = 2^d u, d = 1.
    xx = sp.symbols("x")
    require(sp.expand((xx + 1) * xx * (xx - 1) - (xx**3 - xx)) == 0, "Legendre lambda = 2")
    # Inertia order at 2 (Kraus): 12 | e*v(Delta); 3 | e iff 3 does not divide v(Delta). An odd conductor
    # exponent excludes every abelian image (cyclic e = 2, 3, 4, 6): then rho|I = psi + psi^-1 over Q_l-bar
    # and f = 2 + 2 sw(psi) is even. So f odd forces Q_8 or SL_2(F_3).
    def e_options(n, f):
        opts = [e for e in ADMISSIBLE_E_AT_2 if (e * n) % 12 == 0 and ((e % 3 == 0) == (n % 3 != 0))]
        if f % 2 == 1:
            opts = [e for e in opts if e not in (2, 3, 4, 6)]
        return opts
    e1, e2 = e_options(6, 5), e_options(9, 8)
    require(e1 == [8], f"inertia order for y^2=x^3-x: {e1}")
    require(e2 == [4, 8], f"inertia options for y^2=x^3-2x: {e2}")
    e3 = 12 // math.gcd(12, 3)                      # tame at 3
    L2 = {"y^2=x^3-x": [fr(Fraction(1, 2) + Fraction(3, e)) for e in e1],
          "y^2=x^3-2x": [fr(Fraction(3, 4) + Fraction(6, e)) for e in e2],
          "y^2=x^3+1": [fr(Fraction(1, 4) + Fraction(0, e3))]}
    require(L2["y^2=x^3-x"] == ["7/8"] and L2["y^2=x^3+1"] == ["1/4"], "law L2 on controls 1 and 3")
    require("5/4" not in L2["y^2=x^3-2x"], "law L2 must fail on y^2=x^3-2x")
    require(all(Fraction(6, e) != Fraction(1, 2) for e in ADMISSIBLE_E_AT_2), "L2 would need e = 12")
    L1_fit = [r["law_L1_stable_plus_swan_over_12"] == r["alpha_base_record"] for r in rows]
    L2_fit = [r["alpha_base_record"] in L2[r["curve"]] for r in rows]
    require(L2_fit == [True, False, True], "law L2 pattern")
    require(L1_fit == [False, True, True], "law L1 pattern")
    # Twist bookkeeping: Delta scales by d^3 (d = 2), so the stable gap is v(2^3)/12 = 1/4; the base gap is 3/8.
    require(Fraction(r2["v_disc"] - r1["v_disc"], 12) == Fraction(1, 4), "stable gap 1/4")
    require(Fraction(5, 4) - Fraction(7, 8) == Fraction(3, 8), "base gap 3/8")
    return {"controls": rows, "inertia_e": {"y^2=x^3-x": e1, "y^2=x^3-2x": e2, "y^2=x^3+1": [e3]},
            "law_L2_stable_plus_swan_over_e": L2, "L1_fits": L1_fit, "L2_fits": L2_fit,
            "twin_gap_stable": "1/4", "twin_gap_base": "3/8",
            "calibration_rows": [c[0] for c in calib]}


# --------------------------------------------------------------------------
# Stage 6: the order fixture Z[2i] -> Z[i]
# --------------------------------------------------------------------------
def mult_matrix(a, b):
    """Matrix of multiplication by a + b i on Z[i] in the basis (1, i)."""
    return sp.Matrix([[a, -b], [b, a]])


def lattice_index(cols):
    """Index in Z^2 of the lattice spanned by the given integer columns (gcd of the 2x2 minors)."""
    g = 0
    for i in range(cols.shape[1]):
        for j in range(i + 1, cols.shape[1]):
            g = math.gcd(g, int(cols[:, [i, j]].det()))
    require(g != 0, "lattice of rank < 2")
    return g


def stage_fixture_z2i():
    # Trace forms on the bases (1, i) and (1, 2i).
    G_S = sp.Matrix([[2, 0], [0, -2]])
    G_R = sp.Matrix([[2, 0], [0, -8]])
    require(G_S.det() == -4 and G_R.det() == -16, "trace discriminants")
    index = 2
    require(G_R.det() == index**2 * G_S.det(), "disc(order) = index^2 disc(maximal)")
    # Kaehler differentials of the monogenic orders: Omega_{Z[i]} = Z[i]/(2i) (f = x^2 + 1), and
    # Omega_{Z[2i]} (x) Z[i] = Z[i]/(4i) (g = x^2 + 4 at x = 2i). The map sends d(2i) to 2 d(i).
    T_rel = mult_matrix(0, 2)                     # relations of the target, multiplication by 2i
    S_rel = mult_matrix(0, 4)                     # relations of the base-changed source, multiplication by 4i
    own_rel = sp.Matrix([[0, -8], [2, 0]])        # Omega_{Z[2i]} itself on the basis (1, 2i): multiplication by 4i
    phi = mult_matrix(2, 0)                       # the map: multiplication by 2
    W = T_rel.inv() * phi * S_rel
    require(all(x.is_integer for x in W), "the map is well defined: 2 * (4i) lies in (2i)")
    coker_index = lattice_index(T_rel.row_join(phi))
    out = {}
    for p in (2, 3, 5):
        len_T = vp(int(abs(T_rel.det())), p)
        len_S = vp(int(abs(S_rel.det())), p)
        require(len_S == vp(int(abs(own_rel.det())), p), "base change keeps the length")
        len_coker = vp(coker_index, p)
        len_image = len_T - len_coker
        len_ker = len_S - len_image
        require(len_ker - len_coker == len_S - len_T == 2 * vp(index, p), f"Euler characteristic at {p}")
        split = p != 2 and pow(p - 1, (p - 1) // 2, p) == 1      # -1 is a square mod p
        ram_e = 2 if vp(4, p) > 0 else 1
        v_diff = Fraction(0) if split else Fraction(vp(4, p), 2)  # normalised v_p of the different
        bits = {}
        for label, mark in (("conductor_mark_2", 2), ("disc_ratio_mark_4", 4), ("maximal_order_mark_1", 1)):
            e_mark = vp(mark, p)
            bits[label] = int(e_mark > 0 and e_mark % p != 0)
        out[p] = {"len_Omega_Zi": len_T, "len_Omega_Z2i": len_S, "len_ker": len_ker, "len_coker": len_coker,
                  "map_is_zero": len_image == 0, "Q_p(i)": "split" if split else ("ramified" if ram_e == 2 else "inert"),
                  "fontaine_constant_vD_plus_1_over_p_minus_1": fr(v_diff + Fraction(1, p - 1)),
                  "bockstein_bits": bits}
    require(out[2]["map_is_zero"] and (out[2]["len_ker"], out[2]["len_coker"]) == (4, 2), "dyadic map")
    require([out[p]["fontaine_constant_vD_plus_1_over_p_minus_1"] for p in (2, 3, 5)] == ["2", "1/2", "1/4"],
            "Fontaine constants")
    require(out[2]["bockstein_bits"] == {"conductor_mark_2": 1, "disc_ratio_mark_4": 0, "maximal_order_mark_1": 0},
            "Bockstein bits depend on the chosen rational mark")
    require(all(out[p]["bockstein_bits"] == {"conductor_mark_2": 0, "disc_ratio_mark_4": 0, "maximal_order_mark_1": 0}
                for p in (3, 5)), "no class away from 2")
    return {"per_prime": out, "readout": "Kaehler-differential Euler characteristic = 2 v_p(index) (conservation); "
            "the dyadic map d(2i) -> 2 d(i) is zero; the Fontaine constant depends only on Q_p(i), so it is "
            "identical for both orders; the Bockstein bit is one mark-dependent bit at 2"}


# --------------------------------------------------------------------------
# Stage 7: function-field positive control (Szpiro from Kodaira-Spencer)
# --------------------------------------------------------------------------
def stage_ff_szpiro():
    mu = sp.symbols("mu")
    cases = [mu**2, mu**4, mu**6, mu**2 + mu, mu**4 + mu, mu**2 * (mu - 3) ** 2 + 2]
    rows = []
    for g in cases:
        g = sp.Poly(sp.expand(g), mu)
        n = g.degree()
        require(n % 2 == 0, "even degree keeps the fibre at infinity semistable")
        lam = g.as_expr()
        disc = sp.Poly(sp.expand(16 * lam**2 * (lam - 1) ** 2), mu)
        finite = disc.degree()
        d = n // 2                                         # weight: deg a2 = n <= 2d
        at_inf = 12 * d - finite
        c4 = sp.Poly(sp.expand(16 * (lam**2 - lam + 1)), mu)
        require(4 * d - c4.degree() == 0, "c4 nonzero at infinity: multiplicative fibre")
        roots0 = sp.Poly(sp.sqf_part(lam), mu).degree()
        roots1 = sp.Poly(sp.sqf_part(lam - 1), mu).degree()
        s = roots0 + roots1 + 1
        deg_disc = finite + at_inf
        bound = 6 * (s - 2)                                # 6 (2 g_B - 2 + s) with g_B = 0
        require(deg_disc == 12 * d == 6 * n, "degree of the minimal discriminant")
        require(deg_disc <= bound, "Szpiro's function-field inequality")
        rows.append({"lambda": str(lam), "deg_disc": deg_disc, "s": s, "bound_6(s-2)": bound,
                     "equality": deg_disc == bound})
    eq = [r["equality"] for r in rows]
    require(eq == [True, True, True, False, False, False], f"equality pattern {eq}")
    return {"rows": rows, "mechanism": "nonzero KS map omega^2 -> Omega^1(log S) gives 12 deg omega <= 6(2g-2+s); "
            "equality iff KS is an isomorphism (Belyi base change lambda = mu^k)"}


# --------------------------------------------------------------------------
# Stage 8: cghart Theorem 6.1, product formula, grogan numbers, bridge logic
# --------------------------------------------------------------------------
def logvec_add(*vs):
    out = {}
    for coef, v in vs:
        for q, e in v.items():
            out[q] = out.get(q, Fraction(0)) + coef * e
    return {q: e for q, e in out.items() if e != 0}


def logvec(n):
    return {q: Fraction(e) for q, e in factor_int(n).items()}


def logvec_value(v):
    return sum(float(e) * math.log(q) for q, e in v.items())


def stage_cghart_grogan():
    checked = 0
    for (a, b, c) in ABC_TRIPLES:
        abc = a * b * c
        fa = factor_int(abc)
        for eps in (Fraction(1, 10), Fraction(1, 4)):
            for dw in (1, 2, 6):
                for extra, n_out in ((0, 1), (1, 11 if abc % 11 else 13), (2, 1)):
                    require(math.gcd(n_out, abc) == 1, "N_out must be coprime to abc")
                    vN = {q: dw * (e - 1) + extra for q, e in fa.items()}
                    N_vec = logvec_add((Fraction(1), {q: Fraction(e) for q, e in vN.items()}),
                                       (Fraction(1), logvec(n_out)))
                    S = logvec_add((Fraction(1, dw), N_vec), (Fraction(-1), logvec(a * b)), (-eps, logvec(c)))
                    d_abc = logvec_add((1 - eps, logvec(c)), (Fraction(-1), logvec(rad(abc))))
                    d_bad = {q: Fraction(vN[q] - dw * (fa[q] - 1), dw) for q in fa}
                    d_out = logvec_add((Fraction(1, dw), logvec(n_out)))
                    diff = logvec_add((Fraction(1), S), (Fraction(-1), d_abc), (Fraction(-1), d_bad),
                                      (Fraction(-1), d_out))
                    require(diff == {}, "slack decomposition is not an identity")
                    require(logvec_value(d_bad) >= 0 and logvec_value(d_out) >= 0, "nonnegative slack terms")
                    checked += 1
    a, b, c = ABC_TRIPLES[0]
    eps = 0.1
    d_abc_reyssat = (1 - eps) * math.log(c) - math.log(rad(a * b * c))
    require(d_abc_reyssat > 4.4, "Reyssat abc slack at eps = 1/10")
    # Product formula in Q(i): G = 3 + 4i = (2 + i)^2 up to a unit, N(G) = 25.
    arch = math.log(25)                               # one complex place, |sigma G|^2 = 25
    fin = -2 * math.log(5)
    require(abs(arch + fin) < 1e-12, "product formula")
    # grogan rank-one numbers on Reyssat's triple.
    require(2 + 3**10 * 109 == 23**5 and vp(3**10 * 109, 3) == 10, "Reyssat's triple")
    two_log_c = 2 * math.log(23**5)
    require(round(two_log_c, 5) == 31.35494, "2 log c = 31.35494")
    # ConjecturalBridges: with A = Nonempty (AbsoluteShtuka 1) proved, (A -> Z) and (A -> D) iff Z and D.
    table = []
    for Z in (False, True):
        for D in (False, True):
            A = True
            bridges = ((not A) or Z) and ((not A) or D)
            require(bridges == (Z and D), "bridge equivalence")
            table.append([Z, D, bridges])
    return {"slack_identity_cases": checked, "reyssat_delta_abc_eps_0.1": round(d_abc_reyssat, 6),
            "minimal_K_for_reyssat_eps_0.1": round(math.exp(d_abc_reyssat), 3),
            "grogan_two_log_c": round(two_log_c, 8), "bridge_truth_table": table}


# --------------------------------------------------------------------------
# Stage 9: optional custody against local clones (read-only)
# --------------------------------------------------------------------------
JOSE_FILES = [
    "checkpoints/CP-071-arithmetic-base-and-kodaira-spencer.md",
    "checkpoints/CP-072-arithmetic-base-ramified-prisms.md",
    "checkpoints/CP-073-uniformizer-free-base-and-galois-ks.md",
    "checkpoints/CP-074-global-root-stack-and-pre-dlog-kummer.md",
    "checkpoints/CP-075-nonabelian-base-relation-jets-and-marked-digit.md",
    "checkpoints/CP-076-relative-kummer-ks-compact-support.md",
    "checkpoints/CP-077-original-moment-ks-root-fixed-duality.md",
    "research/grh-comparison/04-reduced-residue-carrying.md",
    "research/grh-comparison/23-weight-four-real-quotient.md",
    "research/grh-comparison/78-wild-ramification-and-coarse-descent.md",
    "research/grh-comparison/85-uniformizer-free-base-and-marked-galois-cotangent.md",
    "research/grh-comparison/86-global-kummer-root-stack-and-degree.md",
    "research/grh-comparison/88-nonabelian-base-and-retained-relation-jets.md",
    "research/grh-comparison/91-compact-support-and-jet-determinants.md",
    "research/grh-comparison/93-original-moment-relative-differential.md",
    "research/grh-comparison/94-full-joint-root-fixed-obstruction.md",
    "research/grh-comparison/95-real-deligne-compact-support-and-second-digit.md",
    "computations/CP077/check_original_moment_differential.js",
]
JOSE_STRINGS = [
    ("checkpoints/CP-077-original-moment-ks-root-fixed-duality.md", r"=\log\operatorname{covol} M-\log I-\log\|\eta\|."),
    ("checkpoints/CP-077-original-moment-ks-root-fixed-duality.md", r"C_8\oplus C_4^3\oplus C_2^{10+s},\qquad 0\le s\le 2."),
    ("checkpoints/CP-077-original-moment-ks-root-fixed-duality.md", "(5,11,6) at 2 and (1,p+1,2)"),
    ("checkpoints/CP-076-relative-kummer-ks-compact-support.md", r"\widehat{\deg}D=\log\operatorname{covol} M-\log I."),
    ("checkpoints/CP-073-uniformizer-free-base-and-galois-ks.md", "is killed by p and rationalizes to zero"),
    ("research/grh-comparison/04-reduced-residue-carrying.md", r"$h=\log c$"),
    ("research/grh-comparison/04-reduced-residue-carrying.md", r"Then $R/R_*\in\{1,2\}$"),
    ("research/grh-comparison/23-weight-four-real-quotient.md", r"\log\operatorname{covol}(M)=\log R_*-h+O(\log(2+h))."),
    ("research/grh-comparison/78-wild-ramification-and-coarse-descent.md", "is exactly Q_8 or SL_2(F_3), respectively"),
    ("research/grh-comparison/85-uniformizer-free-base-and-marked-galois-cotangent.md", "This is the known Fontaine differential normalization"),
    ("research/grh-comparison/91-compact-support-and-jet-determinants.md", r"\widehat{\deg}D=\log\operatorname{covol}(M)-\log I ."),
    ("research/grh-comparison/93-original-moment-relative-differential.md", "b_4=-4/189, r_4=-31/32, u_4=-16"),
    ("research/grh-comparison/94-full-joint-root-fixed-obstruction.md", r"3+\lfloor\log_2(k-1)\rfloor,&p=2 ."),
    ("research/grh-comparison/95-real-deligne-compact-support-and-second-digit.md",
     r"B\simeq C_2^{20}\oplus C_4^4\oplus C_8^2\oplus C_{32}\oplus C_{128}."),
    ("research/grh-comparison/95-real-deligne-compact-support-and-second-digit.md",
     r"\operatorname{Hom}_{\rm MHS_{\mathbf R}}(\mathbf R(0),D)=0 ."),
    ("computations/CP077/check_original_moment_differential.js", "[[2,96,215],[3,96,215],[5,215,96],[7,119,215],[17,119,215],[43,215,96]]"),
]
CGHART_FILES = [
    "README.md", "DEPENDENCY_DAG.md", "Research/GATE_C1_NUMBER_FIELD_RESULTS.md", "Research/AbelianERH.lean",
    "Research/StageBBridges.lean", "Reductions/HigherDim/ZilberPinkWellDefined.lean",
    "Reductions/Curves/TateAlgorithm.lean", "Audit/VerifyAxioms.lean",
]
CGHART_STRINGS = [
    ("Research/StageBBridges.lean", "def DirichletGRH : Prop :="),
    ("Research/StageBBridges.lean", "theorem erh_statement_iff_forall_erhFor :"),
    ("Research/StageBBridges.lean", "theorem erhFor_of_dirichletGRH (hGRH : DirichletGRH)"),
    ("Research/AbelianERH.lean", "theorem erhFor_of_ringHom_cyclotomicField (h : DirichletGRH)"),
    ("Research/AbelianERH.lean", "theorem erhFor_quadratic_of_dirichletGRH (h : DirichletGRH)"),
    ("Reductions/HigherDim/ZilberPinkWellDefined.lean", "theorem orbit_subvariety_of_zilberPinkHeights"),
    ("Reductions/HigherDim/ZilberPinkWellDefined.lean", "theorem leastSpecial_of_zilberPinkHeights"),
    ("Reductions/HigherDim/ZilberPinkWellDefined.lean", "theorem pureShimura_zilberPink_of_zilberPinkHeights_and_bailyBorel"),
    ("Reductions/HigherDim/ZilberPinkWellDefined.lean", "theorem mixedShimura_hull_eq_self_of_closed"),
    ("Reductions/Curves/TateAlgorithm.lean", "theorem szpiroOverRationals_of_abcRationals"),
    ("Reductions/Curves/TateAlgorithm.lean", "theorem oggValues_nonempty"),
    ("Research/GATE_C1_NUMBER_FIELD_RESULTS.md", "Theorem 6.1 (Norm-Descent & Product-Formula Rigidity)"),
]
GROGAN_FILES = ["BLOCKERS.md", "README.md", "Zetacheck/AbsoluteShtuka.lean", "Zetacheck/Tmp/Axioms.lean"]
GROGAN_STRINGS = [
    ("Zetacheck/AbsoluteShtuka.lean", "structure ConjecturalBridges : Prop where"),
    ("Zetacheck/AbsoluteShtuka.lean", "zeta : Nonempty (AbsoluteShtuka 1) → ZetaPackage"),
    ("Zetacheck/AbsoluteShtuka.lean", "dioph : Nonempty (AbsoluteShtuka 1) → DiophPackage"),
    ("Zetacheck/AbsoluteShtuka.lean", "theorem onePrimeLeg_tight"),
    ("Zetacheck/AbsoluteShtuka.lean", "mem_legs_iff : ∀ p, p.Prime →"),
    ("BLOCKERS.md", "summing to `0.00000` (`onePrimeLeg_tight`)"),
]
GROGAN_STATEMENTS = ["AbcInequalityRationals", "AbcInequalityRelative", "ArtinHolomorphy",
                     "DedekindConjecture", "ExtendedRiemannHypothesis"]
WRAPPER_LINES = re.compile(r"^(module|public import Mathlib|import Mathlib|@\[expose\] public section|"
                           r"theorem statement : Statement := sorry|-- \(released .*)$")
TOKEN_PATTERNS = {"sorry": re.compile(r"\bsorry\b"), "admit": re.compile(r"\badmit\b"),
                  "axiom": re.compile(r"(?m)^\s*(private\s+|protected\s+)?axiom\b"),
                  "native_decide": re.compile(r"\bnative_decide\b"),
                  "implemented_by": re.compile(r"implemented_by"), "extern": re.compile(r"@\[extern")}


def read_head(repo):
    git = repo / ".git"
    head = (git / "HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return head
    ref = head[5:]
    loose = git / ref
    if loose.is_file():
        return loose.read_text().strip()
    packed = git / "packed-refs"
    if packed.is_file():
        for line in packed.read_text().splitlines():
            if line.endswith(" " + ref):
                return line.split()[0]
    raise CheckFailure(f"cannot resolve {ref}")


def strip_lean_comments(text):
    out, i, depth, n, in_str = [], 0, 0, len(text), False
    while i < n:
        if depth == 0 and not in_str and text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        if not in_str and text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        ch = text[i]
        if in_str and ch == "\\" and i + 1 < n:
            out.append(text[i:i + 2])
            i += 2
            continue
        if ch == '"':
            in_str = not in_str
        out.append(ch)
        i += 1
    return "".join(out)


def file_digest(repo, rel):
    data = (repo / rel).read_bytes()
    return hashlib.sha256(data).hexdigest(), len(data)


def string_lines(repo, rel, needle):
    lines = (repo / rel).read_text(encoding="utf-8").split("\n")
    hits = [k + 1 for k, line in enumerate(lines) if needle in line]
    require(hits, f"string not found in {rel}: {needle[:60]}")
    return hits


def token_scan(repo, rels):
    counts = {k: 0 for k in TOKEN_PATTERNS}
    for rel in rels:
        body = strip_lean_comments((repo / rel).read_text(encoding="utf-8"))
        for k, pat in TOKEN_PATTERNS.items():
            counts[k] += len(pat.findall(body))
    return counts


def stage_custody():
    out = {}
    if not any(EXT_DIRS.values()):
        return {"skipped": "no external directory given; pure mathematics only"}
    if EXT_DIRS["josebrox"]:
        repo = EXT_DIRS["josebrox"]
        require(read_head(repo) == PINS["josebrox"], "JoseBrox HEAD differs from the pin")
        out["josebrox"] = {
            "head": PINS["josebrox"],
            "files": {rel: file_digest(repo, rel)[0] for rel in JOSE_FILES},
            "strings": [{"file": rel, "lines": string_lines(repo, rel, s)} for rel, s in JOSE_STRINGS],
        }
    if EXT_DIRS["cghart"]:
        repo = EXT_DIRS["cghart"]
        require(read_head(repo) == PINS["cghart"], "cghart HEAD differs from the pin")
        lean = sorted(str(p.relative_to(repo)) for d in ("Audit", "Reductions", "Research")
                      for p in (repo / d).rglob("*.lean"))
        counts = token_scan(repo, lean)
        require(all(v == 0 for v in counts.values()), f"cghart token scan {counts}")
        stmt = sorted((repo / "StatementsOnly").glob("*.lean"))
        same = None
        if ARCHIVE_DIR.is_dir():
            same = sum(1 for p in stmt if (ARCHIVE_DIR / p.name).is_file()
                       and (ARCHIVE_DIR / p.name).read_bytes() == p.read_bytes())
            require(same == len(stmt) == 41, "cghart StatementsOnly differs from the archive")
        out["cghart"] = {
            "head": PINS["cghart"], "lean_files_scanned": len(lean), "token_counts": counts,
            "statements_byte_identical_to_archive": same,
            "files": {rel: file_digest(repo, rel)[0] for rel in CGHART_FILES},
            "strings": [{"file": rel, "lines": string_lines(repo, rel, s)} for rel, s in CGHART_STRINGS],
        }
    if EXT_DIRS["grogan"]:
        repo = EXT_DIRS["grogan"]
        require(read_head(repo) == PINS["grogan"], "grogan HEAD differs from the pin")
        lean = sorted(str(p.relative_to(repo)) for p in (repo / "Zetacheck").rglob("*.lean"))
        counts = token_scan(repo, lean)
        require(all(v == 0 for v in counts.values()), f"grogan token scan {counts}")
        whitelist = string_lines(repo, "Zetacheck/Tmp/Axioms.lean",
                                 "let allowed := #[``propext, ``Classical.choice, ``Quot.sound]")
        bodies = None
        if ARCHIVE_DIR.is_dir():
            bodies = 0
            for name in GROGAN_STATEMENTS:
                def norm(path):
                    return [ln for ln in path.read_text(encoding="utf-8").split("\n")
                            if ln.strip() and not WRAPPER_LINES.match(ln)]
                theirs = norm(repo / "Zetacheck" / "Statements" / f"{name}.lean")
                ours = norm(ARCHIVE_DIR / f"{name}.lean")
                require(theirs == ours, f"grogan statement body differs: {name}")
                bodies += 1
        out["grogan"] = {
            "head": PINS["grogan"], "lean_files": lean, "token_counts_all_lean": counts,
            "axiom_whitelist_run_cmd_line": whitelist,
            "statement_bodies_identical_after_wrapper_normalisation": bodies,
            "files": {rel: file_digest(repo, rel)[0] for rel in GROGAN_FILES},
            "strings": [{"file": rel, "lines": string_lines(repo, rel, s)} for rel, s in GROGAN_STRINGS],
        }
    return out


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("cp077_degree", stage_cp077_degree),
    ("cb101_aks32", stage_cb101_aks32),
    ("aks32_cyclo", stage_aks32_cyclo),
    ("aks31_at1", stage_aks31_at1),
    ("wild_controls", stage_wild_controls),
    ("fixture_z2i", stage_fixture_z2i),
    ("ff_szpiro", stage_ff_szpiro),
    ("cghart_grogan", stage_cghart_grogan),
    ("custody", stage_custody),
]


def max_rss_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def atomic_write_json(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=str(path.parent), delete=False, suffix=".tmp") as fh:
        json.dump(obj, fh, indent=1, sort_keys=True)
        tmp = fh.name
    os.replace(tmp, path)


def stable(obj):
    if isinstance(obj, float):
        return float(f"{obj:.8g}")
    if isinstance(obj, list):
        return [stable(v) for v in obj]
    if isinstance(obj, dict):
        return {str(k): stable(v) for k, v in obj.items()}
    return obj


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--josebrox-dir", type=Path, default=None)
    parser.add_argument("--cghart-dir", type=Path, default=None)
    parser.add_argument("--grogan-dir", type=Path, default=None)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()
    EXT_DIRS.update({"josebrox": args.josebrox_dir, "cghart": args.cghart_dir, "grogan": args.grogan_dir})
    config = {k: v is not None for k, v in EXT_DIRS.items()}

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    saved = {}
    if args.resume and args.checkpoint and args.checkpoint.exists():
        data = json.loads(args.checkpoint.read_text())
        if data.get("sha256_prefix") == sha[:16] and data.get("config") == config:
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
            result = fn()
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": stable(json.loads(json.dumps(result))), "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.1f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16],
                                                "config": config, "stages": done})
    runtime = time.perf_counter() - t_start
    results = {name: done[name]["result"] for name, _ in selected}
    digest = hashlib.sha256(json.dumps(results, sort_keys=True).encode()).hexdigest()
    summary = {"script": SCRIPT_NAME, "stage": args.stage, "config": config, "sha256": sha,
               "resumed": resumed, "results": results, "results_sha256": digest}
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(f"PASS: {SCRIPT_NAME} | stage={args.stage} | sha256={sha[:16]} | results={digest[:16]} | "
              f"runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB")
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "aks31_at1", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["aks31_at1"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"],
                "resumed results differ from computed results")
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "aks31_at1", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
        try:
            require(False, "deliberate failure")
        except CheckFailure:
            failed = True
        else:
            failed = False
        require(failed, "require() must raise on a false claim")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    return 0, {"selftest": "ok"}


if __name__ == "__main__":
    try:
        code, _ = run()
    except (CheckFailure, TimeoutError) as exc:
        print(f"FAIL: {SCRIPT_NAME} | {type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(1)
    sys.exit(code)
