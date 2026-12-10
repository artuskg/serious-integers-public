#!/usr/bin/env python3
"""Fable Wave 10 verifier: "meeting the integers" core-definition stress test.

Companion to attacks/wave-10/fable_meet_the_integers_core_definition.md.
Standalone, exact where possible, resumable, well under 30 s in total.

    uv run --offline --with sympy python3 attacks/checks/fable_w10_core_def_check.py
    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 \
        attacks/checks/fable_w10_core_def_check.py --stage all
    ... --stage disc --checkpoint CKPT.json      (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume   (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory)

Stages
  sqrt_wall     R1: explicit formula, Omega_pm witnesses, linear lift-cost law
  torus         R2: height-one blindness, Frobenius-lift (delta, q) calculus
  ell11         R3: 11a1 detector, Honda coordinate, supersingular law
  a5            R4: oriented Frobenius on the 41959^2 quintic, Lambda-blindness
  disc          R5: adelic discs and forms on y^2 = x^3 - 2x
  fingerprints  R6: window semigroup, pluriform ranks, BMY rho envelope

Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import bisect
import cmath
import hashlib
import itertools
import json
import math
import os
import resource
import signal
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import mpmath
import sympy as sp

SCRIPT_NAME = "fable_w10_core_def_check.py"


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return list(itertools.compress(range(n + 1), sieve))


def vp_int(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x, p):
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def legendre_sum(n, p, h=1):
    s, q = 0, p ** h
    while q <= n:
        s += n // q
        q *= p ** h
    return s


# --------------------------------------------------------------------------
# Stage sqrt_wall
# --------------------------------------------------------------------------
ZETA_ZEROS = """
14.1347251417346938 21.0220396387715550 25.0108575801456888 30.4248761258595132 32.9350615877391897
37.5861781588256713 40.9187190121474952 43.3270732809149995 48.0051508811671597 49.7738324776723022
52.9703214777144606 56.4462476970633948 59.3470440026023531 60.8317785246098098 65.1125440480816067
67.0798105294941737 69.5464017111739793 72.0671576744819076 75.7046906990839332 77.1448400688748054
79.3373750202493679 82.9103808540860302 84.7354929805170501 87.4252746131252294 88.8091112076344654
92.4918992705584843 94.6513440405198870 95.8706342282453098 98.8311942181936922 101.317851005731391
103.725538040478339 105.446623052326094 107.168611184276408 111.029535543169675 111.874659176992637
114.320220915452713 116.226680320857554 118.790782865976217 121.370125002420646 122.946829293552588
124.256818554345767 127.516683879596495 129.578704199956051 131.087688530932657 133.497737202997586
134.756509753373871 138.116042054533443 139.736208952121389 141.123707404021124 143.111845807620633
146.000982486765519 147.422765342559602 150.053520420784880 150.925257612241467 153.024693811198896
156.112909294237868 157.597591817594060 158.849988171420499 161.188964137596028 163.030709687181987
165.537069187900419 167.184439978174513 169.094515415568821 169.911976479411699 173.411536519591553
174.754191523365726 176.441434297710419 178.377407776099977 179.916484020256996 182.207078484366462
184.874467848387509 185.598783677707471 187.228922583501852 189.416158656016937 192.026656360713787
193.079726603845704 195.265396679529235 196.876481840958317 198.015309676251912 201.264751943703789
202.493594514140534 204.189671803104554 205.394697202163286 207.906258887806210 209.576509716856260
211.690862595365308 213.347919359712666 214.547044783491423 216.169538508263700 219.067596349021379
220.714918839314003 221.430705554693339 224.007000254604335 224.983324669582288 227.421444279679291
229.337413305525348 231.250188700499165 231.987235253180249 233.693404178908301 236.524229665816206
""".split()


def stage_sqrt_wall():
    M = mpmath
    M.mp.dps = 25
    res = {}
    g = [M.mpf(z) for z in ZETA_ZEROS]
    require(len(g) == 100, "need 100 zero literals")
    eps = M.mpf("1e-9")
    for i, z in enumerate(g):
        require(M.siegelz(z - eps) * M.siegelz(z + eps) < 0, f"Hardy Z sign change missing at zero {i + 1}")
    require(all(b - a > M.mpf("0.3") for a, b in zip(g, g[1:])), "zero literals not separated")
    require(int(M.nzeros(g[-1] + M.mpf("0.2"))) == 100, "N(T) != 100: a zero is missing or off the line")

    s_tot = 2 + M.euler - M.log(4 * M.pi)
    require(abs(s_tot - M.mpf("0.04619141793224202")) < M.mpf("1e-16"), "sum over zeros constant")
    partial = sum(2 / (M.mpf(1) / 4 + z * z) for z in g)
    tail = s_tot - partial
    require(M.mpf("0.004") < tail < M.mpf("0.0075"), "tail of the zero sum out of range")
    kappa1 = 1 / (M.mpf(1) / 4 + g[0] ** 2)
    require(abs(kappa1 - M.mpf("0.0049990")) < M.mpf("1e-6"), "first-zero amplitude")

    # regularity of the Mellin transform at s = 0
    def mellin(s):
        return -M.zeta(1 + s, derivative=1) / M.zeta(1 + s) / (s * (s + 1)) - 1 / s ** 2 + (1 + M.euler) / s

    h = M.mpf("1e-4")
    m0 = 1 + M.euler + M.euler ** 2 + 2 * M.stieltjes(1)
    require(abs((mellin(h) + mellin(-h)) / 2 - m0) < M.mpf("1e-6"), "Mellin transform not regular at 0")

    # quadratic characters
    def l4(s):
        return M.power(4, -s) * (M.zeta(s, M.mpf(1) / 4) - M.zeta(s, M.mpf(3) / 4))

    def l3(s):
        return M.power(3, -s) * (M.zeta(s, M.mpf(1) / 3) - M.zeta(s, M.mpf(2) / 3))

    half = M.mpf(1) / 2
    vals = (M.zeta(half), l4(half), l3(half))
    require(abs(vals[0] + M.mpf("1.4603545088095868")) < M.mpf("1e-14"), "zeta(1/2)")
    require(abs(vals[1] - M.mpf("0.6676914571896092")) < M.mpf("1e-14"), "L(1/2, chi_-4)")
    require(abs(vals[2] - M.mpf("0.4808675576968286")) < M.mpf("1e-14"), "L(1/2, chi_-3)")
    lpl = M.euler + 2 * M.log(2) + 3 * M.log(M.pi) - 4 * M.log(M.gamma(M.mpf(1) / 4))
    hh = M.mpf("1e-7")
    lpl_num = (M.log(l4(1 + hh)) - M.log(l4(1 - hh))) / (2 * hh)
    require(abs(lpl - lpl_num) < M.mpf("1e-10"), "L'/L(1, chi_-4) closed form")

    def xi4(t):
        s = half + 1j * t
        return M.re(M.power(4 / M.pi, s / 2) * M.gamma((s + 1) / 2) * l4(s))

    gchi = M.mpf("6.0209489046975967")
    require(xi4(gchi - M.mpf("1e-6")) * xi4(gchi + M.mpf("1e-6")) < 0, "first zero of L(s, chi_-4)")
    kappa_chi = 1 / (M.mpf(1) / 4 + gchi ** 2)

    # prime powers up to X
    X = 2_000_000
    pp = []
    for p in primes_upto(X):
        lp = math.log(p)
        q = p
        while q <= X:
            pp.append((q, lp))
            q *= p
    pp.sort()
    ns = [q for q, _ in pp]
    c0 = float(M.euler) + 1.0
    lplf = float(lpl)
    cum_a, cum_p = [], []
    a = pz = ac = pc = 0.0
    dec = {d: [-1.0, 0, 1.0, 0] for d in range(2, 7)}  # max, at, min, at
    cen = {d: [-1.0, 1.0] for d in range(2, 7)}  # extremes after removing log(2 pi)/x
    chi_max, chi_min = [-1.0, 0], [1.0, 0]
    log2pi = math.log(2 * math.pi)
    s_totf = float(s_tot)
    worst_rh = 0.0
    for i, (n, lam) in enumerate(pp):
        a += lam / n
        pz += lam
        cum_a.append(a)
        cum_p.append(pz)
        if n & 1:
            chi = 1.0 if n % 4 == 1 else -1.0
            ac += chi * lam / n
            pc += chi * lam
        if n < 100:
            continue
        sq = math.sqrt(n)
        v = sq * (a - pz / n - math.log(n) + c0)
        d = dec[min(6, int(math.log10(n)))]
        if v > d[0]:
            d[0], d[1] = v, n
        if v < d[2]:
            d[2], d[3] = v, n
        worst_rh = max(worst_rh, abs(v) - s_totf - log2pi / sq)
        ce = cen[min(6, int(math.log10(n)))]
        ce[0] = max(ce[0], v - log2pi / sq)
        ce[1] = min(ce[1], v - log2pi / sq)
        nxt = ns[i + 1] if i + 1 < len(ns) else X
        if n <= pz < nxt:  # interior local maximum where psi(x) = x
            v2 = math.sqrt(pz) * (a - 1.0 - math.log(pz) + c0)
            if v2 > d[0]:
                d[0], d[1] = v2, pz
        vc = sq * (ac - pc / n + lplf)
        if vc > chi_max[0]:
            chi_max = [vc, n]
        if vc < chi_min[0]:
            chi_min = [vc, n]
    k1 = float(kappa1)
    for dk, d in dec.items():
        require(d[0] >= k1, f"Omega_plus witness missing in decade 10^{dk}")
        require(dk < 4 or d[2] <= -k1, f"Omega_minus witness missing in decade 10^{dk}")
        require(cen[dk][0] >= k1 and cen[dk][1] <= -k1, f"centred Omega_pm witness missing in decade 10^{dk}")
    require(dec[2][2] > 0 and dec[3][2] > 0, "R(x) > 0 on [100, 10^4): the log(2 pi)/x term dominates there")
    require(worst_rh < 1e-9, "sqrt(x) R(x) exceeds the absolutely convergent zero sum")
    kc = float(kappa_chi)
    require(chi_max[0] >= kc and chi_min[0] <= -kc, "chi_-4 witnesses below the first-zero amplitude")

    # explicit formula with 100 zeros against the direct sum
    gf = [float(z) for z in g]
    wf = [2.0 / (0.25 + z * z) for z in gf]
    tailf = float(tail)
    worst = 0.0
    for j in range(60):
        x = 10.0 ** (2.0 + 4.28 * j / 59.0)
        i = bisect.bisect_right(ns, x) - 1
        r = cum_a[i] - cum_p[i] / x - math.log(x) + c0
        lx, sx = math.log(x), math.sqrt(x)
        ef = sum(w * math.cos(z * lx) for z, w in zip(gf, wf)) / sx + log2pi / x
        ef -= 0.5 * sum(x ** (-2 * k - 1) / (k * (2 * k + 1)) for k in (1, 2, 3))
        worst = max(worst, abs(sx * (r - ef)))
    require(worst <= tailf + 1e-10, "explicit formula disagrees beyond the tail bound")

    kmax = dec[6][0]
    kmin = dec[6][2]
    res.update(
        zeros_certified=100,
        S_tot=float(s_tot),
        tail_after_100=tailf,
        kappa_first_zero=k1,
        explicit_formula_worst_scaled_dev=worst,
        decade_extremes={f"1e{dk}": [round(d[0], 6), d[1], round(d[2], 6), d[3]] for dk, d in dec.items()},
        centred_extremes={f"1e{dk}": [round(c[0], 6), round(c[1], 6)] for dk, c in cen.items()},
        witness_max_last_decade=kmax,
        witness_min_last_decade=kmin,
        linear_law_K_sqrtC_lower=kmax / 2,
        K_sufficient_under_RH_x0_1e6=(s_totf + log2pi / 1000.0) / 2,
        mellin_value_at_0=float(m0),
        zeta_half=float(vals[0]),
        L_half_chi4=float(vals[1]),
        L_half_chi3=float(vals[2]),
        LprimeL_1_chi4=lplf,
        chi4_first_zero=float(gchi),
        chi4_kappa=kc,
        chi4_witness=[chi_max, chi_min],
    )
    return res


# --------------------------------------------------------------------------
# Stage torus
# --------------------------------------------------------------------------
def stage_torus():
    res = {}

    def gam(p, h):
        return Fraction(1, p - 1) - Fraction(1, p ** h - 1)

    require(all(gam(p, 1) == 0 for p in (2, 3, 5, 7, 11, 13)), "height-one gain must vanish")
    require(
        [gam(p, 2) for p in (3, 7, 11, 19)] == [Fraction(3, 8), Fraction(7, 48), Fraction(11, 120), Fraction(19, 360)],
        "height-two gain table",
    )
    for p in (2, 3, 5, 7, 11, 19):
        require(gam(p, 2) == Fraction(p, p * p - 1), "gamma(p,2) closed form")
        for big_k in (1, 2, 3):
            n = p ** (2 * big_k)
            d = legendre_sum(n, p, 1) - legendre_sum(n, p, 2)
            require(d == sum(p ** (2 * big_k - k) for k in range(1, 2 * big_k + 1, 2)), "odd-leg count")
            require(Fraction(d, n) == gam(p, 2) * (1 - Fraction(1, n)), "leg density")

    # D = (1+T) d/dT satisfies D^p = D mod p; d/dT satisfies (d/dT)^p = 0 mod p
    def d_torus(f, p):
        df = [(i * f[i]) % p for i in range(1, len(f))] + [0]
        out = [0] * (len(f) + 1)
        for i, c in enumerate(df):
            if c:
                out[i] = (out[i] + c) % p
                out[i + 1] = (out[i + 1] + c) % p
        return out

    def strip(f):
        f = list(f)
        while f and f[-1] == 0:
            f.pop()
        return f

    for p in (2, 3, 5, 7, 11, 13):
        for j in range(0, 2 * p + 4):
            f = [0] * j + [1]
            g1 = f
            for _ in range(p):
                g1 = d_torus(g1, p)
            require(strip(g1) == strip(d_torus(f, p)), f"D^p != D mod {p}")
            require(math.perm(j, p) % p == 0, "(d/dT)^p != 0 mod p")
        # Stirling numbers S(p,k) = 0 mod p for 1 < k < p
        row = [1]
        for n in range(1, p + 1):
            row = [0] + [(row[k - 1] if k - 1 < len(row) else 0) + k * (row[k] if k < len(row) else 0) for k in range(1, n + 1)]
        require(all(row[k] % p == 0 for k in range(2, p)) and row[1] == 1 and row[p] == 1, "Stirling congruence")
    # eigenvectors: D^j (1+T)^r = r^j (1+T)^r, so every jet at 0 is the integer r^j
    for r in range(1, 6):
        f = [math.comb(r, i) for i in range(r + 1)]
        g1 = f
        for j in range(1, 5):
            df = [i * g1[i] for i in range(1, len(g1))] + [0]
            g1 = [(df[i] if i < len(df) else 0) + (df[i - 1] if i >= 1 else 0) for i in range(len(g1))]
            require(g1[0] == r ** j, "torus jets are powers of the weight")

    # delta_p calculus on Z (psi_p = id)
    def delta(n, p):
        return (n - n ** p) // p

    for p in (2, 3, 5, 7):
        for a in range(-6, 7):
            for b in range(-6, 7):
                cp = (a ** p + b ** p - (a + b) ** p) // p
                require(delta(a + b, p) == delta(a, p) + delta(b, p) + cp, "delta sum rule")
                require(delta(a * b, p) == a ** p * delta(b, p) + b ** p * delta(a, p) + p * delta(a, p) * delta(b, p), "delta product rule")
                wr = a ** p * delta(b, p) - b ** p * delta(a, p)
                require(wr * p == a ** p * b - a * b ** p, "arithmetic Wronskian")
                if a % p and b % p and a and b:
                    require(wr % (a * b) == 0, "arithmetic Wronskian divisible by ab")
        for k in range(1, 5):
            for u in (1, 2, 3, 4, 5, 6, 7):
                if u % p:
                    require(vp_int(abs(delta(p ** k * u, p)), p) == k - 1, "delta lowers valuation by one")

    # q-integers, legs and resultants
    q = sp.symbols("q")
    cyc = {d: sp.Poly(sp.cyclotomic_poly(d, q), q) for d in range(1, 61)}

    def qint(n, sub=1):
        return sp.Poly(sum(q ** (sub * i) for i in range(n)), q)

    for n in range(2, 31):
        prod = sp.Poly(1, q)
        for d in range(2, n + 1):
            if n % d == 0:
                prod = prod * cyc[d]
        require(prod == qint(n), "[n]_q factorisation")
        require(sp.gcd(qint(n), qint(n).diff(q)).degree() == 0, "[n]_q squarefree")
    for m in range(2, 7):
        for n in range(2, 7):
            require(qint(m * n) == qint(m) * qint(n, sub=m), "cocycle [mn]_q = [m]_q psi_m([n]_q)")
    mang = {}
    for d in range(2, 61):
        v = int(cyc[d].eval(1))
        fac = sp.factorint(d)
        mang[d] = v
        require(v == (list(fac)[0] if len(fac) == 1 else 1), "Phi_d(1) = exp(Lambda(d))")
    for x in range(2, 61):
        fact, lc = 1, 1
        for d in range(2, x + 1):
            fact *= mang[d] ** (x // d)
            lc *= mang[d]
        require(fact == math.factorial(x) and lc == math.lcm(*range(1, x + 1)), "factorial and lcm through cyclotomic legs")
    nres = 0
    for m in range(1, 16):
        for n in range(m + 1, 17):
            r = abs(int(sp.resultant(cyc[m].as_expr(), cyc[n].as_expr(), q)))
            expect = 1
            if n % m == 0:
                fac = sp.factorint(n // m)
                if len(fac) == 1:
                    expect = list(fac)[0] ** int(sp.totient(m))
            require(r == expect, f"resultant of Phi_{m}, Phi_{n}")
            nres += 1
    for a in range(1, 7):
        for b in range(1, 7):
            fa, fb = qint(a), sp.Poly(q ** a, q) * qint(b)
            require(fa + fb == qint(a + b), "q-addition")
            wr = fa.eval(1) * fb.diff(q).eval(1) - fb.eval(1) * fa.diff(q).eval(1)
            require(2 * wr == a * b * (a + b), "q-Wronskian at q = 1 is abc/2")
    # Gauss congruences = ghost components of Teichmueller elements of W(Z)
    for base in (2, 3, -5, 10):
        for n in range(1, 61):
            s = sum(int(sp.mobius(n // d)) * base ** d for d in range(1, n + 1) if n % d == 0)
            require(s % n == 0, "Gauss congruence")

    # inert-prime envelope for K = Q(i): odd-leg identity
    n = 10000
    lhs, rhs = {}, {}
    for p in primes_upto(n):
        if p % 4 == 3:
            lhs[p] = legendre_sum(n, p, 1) - legendre_sum(n, p, 2)
            e, k, pk = 0, 1, p
            while pk <= n:
                if k % 2:
                    e += n // pk
                k += 1
                pk *= p
            rhs[p] = e
    require(lhs == rhs, "inert envelope identity")
    env = sum(e * math.log(p) for p, e in lhs.items())
    ratio = env / (0.5 * n * math.log(n))
    require(0.8 < ratio < 1.1, "inert envelope is about half of log n!")

    # jets of E4 at the CM point tau = i (Ramanujan derivation, E2* = E6 = 0, E4 = 1)
    def ram(pol):
        out = {}
        for (a, b, c), v in pol.items():
            if a:
                out[(a + 1, b, c)] = out.get((a + 1, b, c), 0) + Fraction(a, 12) * v
                out[(a - 1, b + 1, c)] = out.get((a - 1, b + 1, c), 0) - Fraction(a, 12) * v
            if b:
                out[(a + 1, b, c)] = out.get((a + 1, b, c), 0) + Fraction(b, 3) * v
                out[(a, b - 1, c + 1)] = out.get((a, b - 1, c + 1), 0) - Fraction(b, 3) * v
            if c:
                out[(a + 1, b, c)] = out.get((a + 1, b, c), 0) + Fraction(c, 2) * v
                out[(a, b + 2, c - 1)] = out.get((a, b + 2, c - 1), 0) - Fraction(c, 2) * v
        return {k: v for k, v in out.items() if v}

    pol = {(0, 1, 0): Fraction(1)}
    jets = []
    for _ in range(81):
        jets.append(sum(v for (a, b, c), v in pol.items() if a == 0 and c == 0))
        pol = ram(pol)
    require(jets[:7] == [1, 0, Fraction(5, 36), 0, Fraction(5, 288), 0, Fraction(5, 576)], "E4 jets at i")
    require(all(jets[n] == 0 for n in range(1, 81, 2)), "odd jets vanish at i")
    for p in (13, 17):
        require(all(vp_frac(jets[n], p) == 0 for n in range(0, 81, 2)), "split primes: unit jets")
    require(all(vp_frac(jets[n], 7) >= 1 for n in range(26, 81, 2)), "inert prime 7: divisible jets")
    v7 = [vp_frac(jets[n], 7) for n in range(0, 81, 2)]

    res.update(
        gamma_p2={str(p): str(gam(p, 2)) for p in (2, 3, 5, 7, 11, 19)},
        cyclotomic_resultants_checked=nres,
        inert_envelope_over_half_n_log_n=ratio,
        e4_cm_jets_v7=v7,
    )
    return res


# --------------------------------------------------------------------------
# Stage ell11
# --------------------------------------------------------------------------
def ell11_formal(n_max):
    a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
    w = [0] * (n_max + 1)
    w2 = [0] * (n_max + 1)
    w3 = [0] * (n_max + 1)
    for n in range(3, n_max + 1):
        w2[n] = sum(w[i] * w[n - i] for i in range(3, n - 2))
        w3[n] = sum(w[i] * w2[n - i] for i in range(3, n - 5))
        w[n] = (1 if n == 3 else 0) + a1 * w[n - 1] + a2 * w[n - 2] + a3 * w2[n] + a4 * w2[n - 1] + a6 * w3[n]
    fw = [0] * (n_max + 1)
    fw[0] = 1
    fw[1] += -a1
    fw[2] += -a2
    for n in range(n_max + 1):
        fw[n] += -2 * a3 * w[n] - 3 * a6 * w2[n]
        if n >= 1:
            fw[n] += -2 * a4 * w[n - 1]
    c = [0] * (n_max + 1)
    c[0] = 1
    for n in range(1, n_max + 1):
        c[n] = -sum(fw[k] * c[n - k] for k in range(1, n + 1))
    return fw, [0] + c[:n_max]  # cc[n] = coefficient of T^(n-1) dT


def eta_sq_series(step, m_max):
    terms, k = [], 0
    while step * k * (3 * k - 1) // 2 <= m_max:
        sgn = -1 if k % 2 else 1
        terms.append((step * k * (3 * k - 1) // 2, sgn))
        if k > 0 and step * k * (3 * k + 1) // 2 <= m_max:
            terms.append((step * k * (3 * k + 1) // 2, sgn))
        k += 1
    out = [0] * (m_max + 1)
    for e1, s1 in terms:
        for e2, s2 in terms:
            if e1 + e2 <= m_max:
                out[e1 + e2] += s1 * s2
    return out


def stage_ell11():
    res = {}
    n_max, m_max = 362, 1300
    fw, cc = ell11_formal(n_max)
    require(cc[1:16] == [1, 0, -1, 2, -19, -6, 5, -108, 691, 200, 89, 6490, -26139, -6482, -8891], "formal differential")
    e1s, e11s = eta_sq_series(1, m_max), eta_sq_series(11, m_max)
    a = [0] * (m_max + 2)
    nz11 = [(j, v) for j, v in enumerate(e11s) if v]
    for i, v1 in enumerate(e1s):
        if v1:
            for j, v2 in nz11:
                if i + j + 1 <= m_max:
                    a[i + j + 1] += v1 * v2
    require([a[p] for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)] == [-2, -1, 1, -2, 1, 4, -2, 0, -1, 0, 7], "a_p of 11a1")
    primes = primes_upto(m_max)

    # detector: c_p = a_p mod p, Hasse recovery, Atkin--Swinnerton-Dyer
    hasse = 0
    for p in primes:
        if p > n_max:
            break
        require((cc[p] - a[p]) % p == 0, f"c_p != a_p mod {p}")
        if p >= 17:
            r = cc[p] % p
            cands = [t for t in (r, r - p) if t * t <= 4 * p]
            require(cands == [a[p]], f"Hasse recovery fails at {p}")
            hasse += 1
    asd = 0
    for p in primes:
        if p == 11 or p > n_max:
            continue
        for n in range(1, n_max // p + 1):
            lower = cc[n // p] if n % p == 0 else 0
            require((cc[n * p] - a[p] * cc[n] + p * lower) % p ** (vp_int(n, p) + 1) == 0, "ASD congruence")
            asd += 1
    hecke = 0
    for p in primes:
        for n in range(1, m_max // p + 1):
            lower = a[n // p] if n % p == 0 else 0
            rhs = a[p] * a[n] - (0 if p == 11 else p * lower)
            require(a[n * p] == rhs, "Hecke relation (Cartier F_p + V_p = a_p)")
            hecke += 1

    # Honda coordinate: T(q) with omega = sum a_n q^(n-1) dq is integral
    nh = 140
    t = [0] * (nh + 1)
    pw = [[0] * nh for _ in range(nh)]
    dt = [0] * nh
    for n in range(1, nh + 1):
        k = n - 1
        pw[0][k] = 1 if k == 0 else 0
        for j in range(1, k + 1):
            pw[j][k] = sum(t[i] * pw[j - 1][k - i] for i in range(1, k - j + 2))
        dt[k] = sum(fw[j] * pw[j][k] for j in range(0, k + 1))
        e = sum(a[i + 1] * dt[k - i] for i in range(0, k + 1))
        quo, rem = divmod(e, n)
        require(rem == 0, f"Honda coordinate not integral at q^{n}")
        t[n] = quo
    require(t[1:11] == [1, -1, 0, -1, 7, -22, 44, -81, 190, -375], "Honda coordinate head")

    # p-curvature: D^p = a_p D mod p for D = Fw(T) d/dT
    def p_curv(p, keep=30):
        length = keep + p + 2
        fwp = [x % p for x in fw[:length]]
        g1 = [0, 1] + [0] * (length - 2)
        for _ in range(p):
            dg = [(i * g1[i]) % p for i in range(1, length)] + [0]
            ng = [0] * length
            for i, ci in enumerate(fwp):
                if ci:
                    for j, dj in enumerate(dg):
                        if dj and i + j < length:
                            ng[i + j] = (ng[i + j] + ci * dj) % p
            g1 = ng
        return all(g1[i] == (a[p] * fwp[i]) % p for i in range(keep))

    for p in (2, 3, 5, 7, 13, 17, 19, 23, 29):
        require(p_curv(p), f"D^p != a_p D mod {p}")

    ss = [p for p in primes if p <= 1200 and p != 11 and a[p] % p == 0]
    require(ss == [2, 19, 29, 199, 569, 809], "supersingular primes of 11a1 up to 1200")
    gain11 = sum(p / (p * p - 1) * math.log(p) for p in ss)
    gain_cm = sum(p / (p * p - 1) * math.log(p) for p in primes if p <= 1200 and p % 4 == 3)
    gain_cm100 = sum(p / (p * p - 1) * math.log(p) for p in primes if p <= 100 and p % 4 == 3)
    require(0.77 < gain11 < 0.79, "bounded supersingular gain")
    require(abs((gain_cm - gain_cm100) - 0.5 * math.log(12)) < 0.2, "CM gain grows like half a logarithm")

    # growth of the Weierstrass-coordinate detector
    z, w = sp.symbols("z w")
    f_zw = w - (z ** 3 - z ** 2 * w + w ** 2 - 10 * z * w ** 2 - 20 * w ** 3)
    resl = sp.Poly(sp.resultant(f_zw, sp.diff(f_zw, w), w), z)
    claim = sp.Poly(10380 * z ** 6 + 860 * z ** 5 + 3519 * z ** 4 - 316 * z ** 3 + 138 * z ** 2 + 20 * z + 79, z)
    quo, rem = sp.div(resl, claim)
    require(rem.is_zero and len(quo.terms()) == 1, "branch-point resultant")
    mpmath.mp.dps = 25
    rho = min(abs(r) for r in mpmath.polyroots([10380, 860, 3519, -316, 138, 20, 79]))
    lam = float(-mpmath.log(rho))
    require(abs(float(rho) - 0.371741) < 1e-6 and abs(lam - 0.98956) < 1e-5, "radius of convergence")
    p0 = 359
    cost_w, cost_h = math.log(abs(cc[p0])), math.log(2 * math.sqrt(p0))
    require(abs(cost_w / p0 - lam) < 0.05 and cost_h < 4, "detector cost")

    # supersingular law: hypotheses of the lemma at p = 19, direct check at p = 2
    require(all(cc[19 * k] % 19 == 0 for k in range(1, 19)), "c_{19k} = 0 mod 19")
    require((cc[361] + 19) % 361 == 0, "c_{361} = -19 mod 361")
    ne = 30
    ex = [Fraction(0)] * (ne + 1)
    pwf = [[Fraction(0)] * ne for _ in range(ne)]
    for n in range(1, ne + 1):
        k = n - 1
        pwf[0][k] = Fraction(1 if k == 0 else 0)
        for j in range(1, k + 1):
            pwf[j][k] = sum((ex[i] * pwf[j - 1][k - i] for i in range(1, k - j + 2)), Fraction(0))
        ex[n] = sum((fw[j] * pwf[j][k] for j in range(0, k + 1)), Fraction(0)) / n
    jet = lambda n, p: vp_frac(ex[n] * math.factorial(n), p)
    require(jet(4, 2) == 2, "v_2 of the 4th z-jet at the supersingular prime 2")
    require([jet(3, 3), jet(9, 3), jet(27, 3), jet(5, 5), jet(25, 5), jet(7, 7), jet(13, 13)] == [0] * 7, "ordinary jets are units")

    res.update(
        formal_terms=n_max,
        hasse_recoveries=hasse,
        asd_checks=asd,
        hecke_checks=hecke,
        honda_integral_to=nh,
        supersingular_le_1200=ss,
        supersingular_gain=gain11,
        cm_gain_le_1200=gain_cm,
        cm_gain_le_100=gain_cm100,
        half_log_12=0.5 * math.log(12),
        lambda_weierstrass=lam,
        log_abs_c359=cost_w,
        log_hasse_359=cost_h,
    )
    return res


# --------------------------------------------------------------------------
# Stage a5
# --------------------------------------------------------------------------
QUINTIC = [3, 13, -15, -18, -1, 1]
DQUINTIC = [13, -30, -54, -4, 5]
RED = [-3, -13, 15, 18, 1]
ROOT_DISC = 41959
X1 = [0, 1, 0, 0, 0]


def q_mul(a, b, m):
    r = [0] * 9
    for i in range(5):
        ai = a[i]
        if ai:
            for j in range(5):
                r[i + j] += ai * b[j]
    for k in (8, 7, 6, 5):
        c = r[k]
        if c:
            for i in range(5):
                r[k - 5 + i] += c * RED[i]
    return [x % m for x in r[:5]]


def q_pow_x(e, m):
    result, base = [1, 0, 0, 0, 0], list(X1)
    while e:
        if e & 1:
            result = q_mul(result, base, m)
        base = q_mul(base, base, m)
        e >>= 1
    return result


def q_horner(coeffs, y, m):
    r = [coeffs[-1] % m, 0, 0, 0, 0]
    for c in reversed(coeffs[:-1]):
        r = q_mul(r, y, m)
        r[0] = (r[0] + c) % m
    return r


def q_vandermonde(orbit, m):
    v = [1, 0, 0, 0, 0]
    for i in range(5):
        for j in range(i + 1, 5):
            v = q_mul(v, [(orbit[i][k] - orbit[j][k]) % m for k in range(5)], m)
    return v


def q_inverse(a, p):
    rows = [[0] * 6 for _ in range(5)]
    for c in range(5):
        e = [0] * 5
        e[c] = 1
        col = q_mul(a, e, p)
        for r in range(5):
            rows[r][c] = col[r]
    rows[0][5] = 1
    for c in range(5):
        piv = next(r for r in range(c, 5) if rows[r][c] % p)
        rows[c], rows[piv] = rows[piv], rows[c]
        inv = pow(rows[c][c], -1, p)
        rows[c] = [(x * inv) % p for x in rows[c]]
        for r in range(5):
            if r != c and rows[r][c]:
                f = rows[r][c]
                rows[r] = [(x - f * y) % p for x, y in zip(rows[r], rows[c])]
    return [rows[r][5] for r in range(5)]


def frob_lift(p):
    """Unique root of f in (Z/p^2)[x]/f congruent to x^p: the Frobenius lift on O_K tensor Z_p."""
    m = p * p
    y0 = q_pow_x(p, p)
    fy = q_horner(QUINTIC, y0, m)
    require(all(c % p == 0 for c in fy), "x^p is not a root mod p")
    inv = q_inverse(q_horner(DQUINTIC, y0, p), p)
    y1 = [(u - v) % m for u, v in zip(y0, q_mul(fy, inv, m))]
    require(q_horner(QUINTIC, y1, m) == [0] * 5, "Hensel step failed")
    return y1


def frob_class(p):
    xp = q_pow_x(p, p)
    if xp == X1:
        return 0, None
    x2 = q_horner(xp, xp, p)
    if x2 == X1:
        return 1, None
    x3 = q_horner(x2, xp, p)
    if x3 == X1:
        return 2, None
    x4 = q_horner(x3, xp, p)
    require(q_horner(x4, xp, p) == X1, "Frobenius order is not 5")
    if p == 2:
        y1 = frob_lift(2)
        orbit = [list(X1), y1]
        for _ in range(3):
            orbit.append(q_horner(orbit[-1], y1, 4))
        v = q_vandermonde(orbit, 4)
        require(v[1:] == [0] * 4 and v[0] in (ROOT_DISC % 4, -ROOT_DISC % 4), "dyadic orientation")
        return (3 if v[0] == ROOT_DISC % 4 else 4), y1
    v = q_vandermonde([X1, xp, x2, x3, x4], p)
    require(v[1:] == [0] * 4, "Vandermonde is not rational")
    require(v[0] in (ROOT_DISC % p, -ROOT_DISC % p), "Vandermonde is not +-sqrt(disc)")
    return (3 if v[0] == ROOT_DISC % p else 4), None


def stage_a5():
    res = {}
    x = sp.symbols("x")
    f = x ** 5 - x ** 4 - 18 * x ** 3 - 15 * x ** 2 + 13 * x + 3
    require(sp.discriminant(f, x) == ROOT_DISC ** 2 and sp.isprime(ROOT_DISC), "discriminant")
    mpmath.mp.dps = 30
    roots = sorted(mpmath.re(r) for r in mpmath.polyroots([1, -1, -18, -15, 13, 3]))
    require(len(roots) == 5 and all(abs(mpmath.polyval([1, -1, -18, -15, 13, 3], r)) < 1e-18 for r in roots), "five real roots")
    require(sp.Poly(f, x).count_roots() == 5, "target quintic is totally real: r_2 = 0")
    ctrl = sp.Poly(x ** 5 + 20 * x + 16, x)
    require(ctrl.count_roots() == 1, "odd control quintic has signature (1, 2): r_2 = 2")

    def orient(order):
        v = mpmath.mpf(1)
        for i in range(5):
            for j in range(i + 1, 5):
                v *= roots[order[i]] - roots[order[j]]
        return v

    require(abs(orient([0, 1, 2, 3, 4]) - ROOT_DISC) < 1e-12, "ascending real cycle has delta = +41959")
    signs = []
    for k in (1, 2, 3, 4):
        d = orient([(k * i) % 5 for i in range(5)])
        signs.append(int(round(float(d / ROOT_DISC))))
        require(abs(abs(d) - ROOT_DISC) < 1e-12, "orientation of powers")
    require(signs == [1, -1, -1, 1], "delta(sigma^k) = (k|5) delta(sigma)")

    # Frobenius census
    counts5k, counts = [0] * 5, [0] * 5
    b5 = b20 = 0.0
    dyadic_lift = None
    samples = {}
    for p in primes_upto(20000):
        cls, extra = frob_class(p)
        if p == 2:
            dyadic_lift = extra
        counts[cls] += 1
        eps = {3: 1, 4: -1}.get(cls, 0)
        b20 += eps * math.log(p)
        if p <= 5000:
            counts5k[cls] += 1
            b5 += eps * math.log(p)
        if p in (1000, 3000, 10000):
            pass
        if p in (5, 7, 11, 17):
            samples[p] = cls
    require(counts5k == [11, 164, 216, 133, 145], "class census to 5000 (B159)")
    require(abs(b5 + 86.811094894921) < 1e-9, "oriented prime sum B_5(5000) (B159)")
    require(sum(counts) == 2262 and counts[0] == 35 and counts[1] == 584 and counts[2] == 724, "census to 20000")
    require(counts[3] + counts[4] == 919, "five-cycles to 20000")
    require(dyadic_lift == [2, 2, 1, 0, 0], "dyadic Frobenius lift x -> x^2 + 2x + 2 mod 4")
    require([samples[p] for p in (5, 7, 11, 17)] == [4, 3, 4, 1], "classes at 5, 7, 11, 17")

    # canonical p-adic Frobenius lifts exist at every unramified prime (the gluing datum)
    lifts = {}
    for p in (2, 3, 5, 7, 11, 13):
        y1 = frob_lift(p)
        require(all((u - v) % p == 0 for u, v in zip(y1, q_pow_x(p, p))), "lift reduces to Frobenius")
        lifts[str(p)] = y1
    # the oriented invariant is the exact integer +-41959 already modulo p^2
    for p in (5, 7, 11):
        y1 = lifts[str(p)]
        orbit = [list(X1), y1]
        for _ in range(3):
            orbit.append(q_horner(orbit[-1], y1, p * p))
        v = q_vandermonde(orbit, p * p)
        sign = 1 if samples[p] == 3 else -1
        require(v == [(sign * ROOT_DISC) % (p * p), 0, 0, 0, 0], "p-adic orientation is the integer +-41959")

    # A5: permutation characters cannot see 5A versus 5B
    def pmul(g, h):
        return tuple(g[i] for i in h)

    def closure(gens):
        ident = tuple(range(5))
        seen, frontier = {ident}, [ident]
        while frontier:
            nxt = []
            for g in frontier:
                for s in gens:
                    h = pmul(g, s)
                    if h not in seen:
                        seen.add(h)
                        nxt.append(h)
            frontier = nxt
        return seen

    def perm_sign(seq):
        inv = sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j])
        return -1 if inv % 2 else 1

    def label(g):
        seen, lens = set(), []
        for i in range(5):
            if i not in seen:
                ln, j = 0, i
                while j not in seen:
                    seen.add(j)
                    j = g[j]
                    ln += 1
                lens.append(ln)
        top = max(lens)
        if top <= 3:
            return top - 1
        seq = [0]
        for _ in range(4):
            seq.append(g[seq[-1]])
        return 3 if perm_sign(seq) == 1 else 4

    c3, c5, i1, i2 = (1, 2, 0, 3, 4), (1, 2, 3, 4, 0), (1, 0, 3, 2, 4), (2, 3, 0, 1, 4)
    grp = closure([c3, c5])
    require(len(grp) == 60, "A5 has order 60")
    sizes = [0] * 5
    reps = {}
    for g in grp:
        sizes[label(g)] += 1
        reps.setdefault(label(g), g)
    require(sizes == [1, 15, 20, 12, 12], "class sizes")
    inv_of = {g: tuple(sorted(range(5), key=lambda i: g[i])) for g in grp}
    subgroups = [[], [i1], [c3], [i1, i2], [c5], [c3, (1, 0, 2, 4, 3)], [c5, (0, 4, 3, 2, 1)], [c3, i1], [c3, c5]]
    rows, orders = [], []
    for gens in subgroups:
        hgrp = closure(gens)
        orders.append(len(hgrp))
        rows.append([sum(1 for xg in grp if pmul(pmul(inv_of[xg], reps[c]), xg) in hgrp) // len(hgrp) for c in range(5)])
    require(orders == [1, 2, 3, 4, 5, 6, 10, 12, 60], "subgroup classes of A5")
    require(all(r[3] == r[4] for r in rows), "permutation characters agree on 5A and 5B")
    require(sp.Matrix(rows).rank() == 4, "permutation characters span rank 4 of 5")
    zol = []
    for k in (1, 2, 3, 4):
        zol.append(perm_sign([(k * i) % 5 for i in range(5)]))
    require(zol == [1, -1, -1, 1], "Zolotarev sign")

    res.update(
        census_5000=counts5k,
        census_20000=counts,
        oriented_sum_5000=b5,
        oriented_sum_20000=b20,
        oriented_sum_20000_over_sqrt=b20 / math.sqrt(20000),
        totally_split_le_20000=counts[0],
        frobenius_lifts_mod_p2=lifts,
        permutation_character_rank=4,
        r2_target=0,
        r2_odd_control=2,
    )
    return res


# --------------------------------------------------------------------------
# Stage disc
# --------------------------------------------------------------------------
def ps_mul(a, b, n):
    out = [0] * (n + 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if i + j > n:
                    break
                out[i + j] += ai * bj
    return out


def ps_pow(a, e, n):
    out = [1] + [0] * n
    for _ in range(e):
        out = ps_mul(out, a, n)
    return out


def ps_inv(a, n):
    out = [0] * (n + 1)
    out[0] = 1
    for k in range(1, n + 1):
        out[k] = -sum(a[i] * out[k - i] for i in range(1, k + 1))
    return out


def stage_disc():
    res = {}
    M = mpmath
    M.mp.dps = 30

    # (1) coefficient identity behind the archimedean upper bound
    u1, u2, u3, u4, al, mm, e1, s = sp.symbols("u1 u2 u3 u4 alpha M e1 s")
    u = 1 + u1 * s + u2 * s ** 2 + u3 * s ** 3 + u4 * s ** 4
    xs = sp.series(u ** 2 + e1 * mm * s ** 4 / u ** 2, s, 0, 5).removeO()
    ys = sp.series(u ** 3 - e1 * mm * s ** 4 / u, s, 0, 5).removeO()
    xc = [sp.expand(xs).coeff(s, j) for j in range(5)]
    yc = [sp.expand(ys).coeff(s, j) for j in range(5)]
    ident = 5 * e1 * mm - (3 * xc[4] - 2 * (yc[4] + al * xc[3]) + 3 * u2 ** 2 + xc[3] * (3 * u1 + 2 * al))
    require(sp.expand(ident) == 0, "disc identity")
    require(sp.expand(3 * u2 - ((yc[2] + al * xc[1]) + 3 * u1 ** 2 - 2 * (yc[1] + al) * u1)) == 0, "u2 identity")
    require(sp.expand(xc[1] - 2 * u1) == 0 and sp.expand(yc[1] - 3 * u1) == 0, "first-order coefficients")
    bound_2m = 3 + 2 + Fraction(1, 3) * Fraction(11, 4) ** 2 + Fraction(7, 2)
    require(bound_2m == Fraction(529, 48), "relaxation value")
    # the six constraints can all be tight: the relaxation value is attained
    e1v = Fraction(2, 5)
    v1, alv = Fraction(-1, 2), Fraction(5, 2)
    v2, v3 = Fraction(11, 12), Fraction(23, 24)
    mv = Fraction(529, 96)
    v4 = (1 - e1v * mv - 2 * v1 * v3 - v2 ** 2) / 2
    subs = {u1: v1, u2: v2, u3: v3, u4: v4, al: alv, mm: mv, e1: e1v}
    six = [xc[1], xc[3], xc[4], yc[1] + al, yc[2] + al * xc[1], yc[4] + al * xc[3]]
    require([sp.Rational(v.subs(subs)) for v in six] == [-1, 1, 1, 1, 1, -1], "extremal instance of the relaxation")
    # mu_4-equivariant discs: u = u(s^4) gives 5 e1 M = 3 X4 - 2 Y4
    require(sp.expand((5 * e1 * mm - 3 * xc[4] + 2 * yc[4]).subs({u1: 0, u2: 0, u3: 0})) == 0, "equivariant identity")
    # [-1]-symmetric discs (u even): X1 = X3 = 0, Y2 = 3 u2 and 5 e1 M = 3 X4 - 2 Y4 + 3 u2^2,
    # so 5 e1 |M| <= 3 + 2 + 1/3 and |c4| |mu|^4 <= 256
    even = {u1: 0, u3: 0}
    require(sp.expand((5 * e1 * mm - 3 * xc[4] + 2 * yc[4] - 3 * u2 ** 2).subs(even)) == 0, "symmetric identity")
    require(
        xc[1].subs(even) == 0 and sp.expand(xc[3].subs(even)) == 0 and sp.expand(yc[2].subs(even) - 3 * u2) == 0,
        "symmetric coefficients",
    )
    require(48 * (3 + 2 + Fraction(1, 3)) == 256, "symmetric relaxation value")
    # real mu_4-equivariant discs: u = 1 + a1 w + a2 w^2 + ..., w = s^4.  With m = e1 M and e2 = e1^2 / 3,
    # 3 X8 - 2 Y8 = 3 m^2 - 3 a1^2 - 8 m a1, X8 <= (1 - X4^2) / 2, Y8 >= -1 and X4 = 2 a1 + m <= 1
    # give 25 m^2 - 10 m - 11 <= 0, i.e. M <= (1 + 2 sqrt 3) / 2 on E0
    a1s, a2s, e2s, ms, ww = sp.symbols("a1 a2 e2 m w")
    ue = 1 + a1s * ww + a2s * ww ** 2
    xe = sp.expand(sp.series(ue ** 2 + e1 * mm * ww / ue ** 2 + e2s * mm ** 2 * ww ** 2 / ue ** 6, ww, 0, 3).removeO())
    ye = sp.expand(sp.series(ue ** 3 - e1 * mm * ww / ue - 3 * e2s * mm ** 2 * ww ** 2 / ue ** 5, ww, 0, 3).removeO())
    x8, y8 = xe.coeff(ww, 2), ye.coeff(ww, 2)
    require(sp.expand(xe.coeff(ww, 1) - 2 * a1s - e1 * mm) == 0 and sp.expand(ye.coeff(ww, 1) - 3 * a1s + e1 * mm) == 0, "order-4 coefficients")
    require(sp.expand(3 * x8 - 2 * y8 - (9 * e2s * mm ** 2 - 3 * a1s ** 2 - 8 * e1 * mm * a1s)) == 0, "order-8 identity")
    quad = sp.Rational(9, 2) * ms ** 2 + 3 * a1s ** 2 - 2 * a1s * ms - sp.Rational(7, 2)
    slack = 3 * ms ** 2 - 3 * a1s ** 2 - 8 * ms * a1s - sp.Rational(3, 2) * (1 - (2 * a1s + ms) ** 2) - 2
    require(sp.expand(slack - quad) == 0, "real equivariant inequality")
    require(sp.expand(4 * quad.subs(a1s, (1 - ms) / 2) - (25 * ms ** 2 - 10 * ms - 11)) == 0, "real equivariant quadratic")
    m_star = (1 + 2 * sp.sqrt(3)) / 5
    require(sp.expand(25 * m_star ** 2 - 10 * m_star - 11) == 0 and m_star > sp.Rational(3, 5), "real equivariant root")

    # (2) lemniscatic Weierstrass series, g2 = 8, g3 = 0
    kmax = 72
    cw = [Fraction(0)] * (kmax + 1)
    cw[2] = Fraction(8, 20)
    for k in range(4, kmax + 1):
        cw[k] = Fraction(3, (2 * k + 1) * (k - 3)) * sum((cw[m] * cw[k - m] for m in range(2, k - 1)), Fraction(0))
    ej = [cw[2 * j] for j in range(0, kmax // 2 + 1)]  # x = z^-2 (1 + sum e_j z^(4j))
    require(ej[1] == Fraction(2, 5) and ej[2] == Fraction(4, 75) and ej[3] == Fraction(16, 4875), "wp coefficients")
    nj = kmax // 2
    xser = [Fraction(1)] + ej[1:]
    yser = [Fraction(1)] + [-(2 * j - 1) * ej[j] for j in range(1, nj + 1)]
    x2 = ps_mul(xser, xser, nj)
    x3 = ps_mul(x2, xser, nj)
    y2 = ps_mul(yser, yser, nj)
    # y^2 = x^3 - 2x  <=>  z^-6 y2 = z^-6 x3 - 2 z^-2 x
    require(all(y2[j] == x3[j] - (2 * xser[j - 1] if j >= 1 else 0) for j in range(nj + 1)), "curve equation in z")
    msq = Fraction(15, 4)  # M^2 with M = mu^4

    def bounded(coef, j):  # |coef| M^j <= 1
        return coef * coef * msq ** j <= 1

    require(all(bounded(xser[j], j) and bounded(yser[j], j) for j in range(1, nj + 1)), "z-disc: orders 2 and 3")
    require(all(bounded(x2[j], j) for j in range(2, nj + 1)), "z-disc: order 4")
    require(x2[2] * x2[2] * msq ** 2 == 1, "z-disc: binding coefficient")
    area = M.gamma(M.mpf(1) / 4) ** 4 / (8 * M.sqrt(2) * M.pi)  # covolume of the period lattice of dx/2y
    om1 = M.sqrt(area)
    varpi = M.gamma(M.mpf(1) / 4) ** 2 / (2 * M.sqrt(2 * M.pi))
    require(abs(60 * (varpi ** 4 / 15) / om1 ** 4 - 8) < M.mpf("1e-20"), "g2 of the square lattice")
    ratio = M.sqrt(msq) / om1 ** 4
    tail_z = 6.03 ** 2 * (4 * nj + 4) ** 3 * float(ratio) ** (nj + 1) / (1 - float(ratio))
    require(tail_z < 1e-20, "z-disc tail")
    require(ej[2] == ej[1] ** 2 / 3, "e2 = e1^2 / 3 on E0")

    # (2b) a certified real disc that is not mu_4-equivariant: z = mu s / u(s), mu^4 = 1199/500,
    # f2 = s^-2 X + c, f3 = s^-3 Y + alpha s^-2 X + c, f4 = s^-4 X^2 + alpha1 s^-3 Y + alpha2 s^-2 X + c.
    # Series coefficients of s^k are stored as integers scaled by dd^k (and by lam_c for X, Y).
    dd = 10 ** 4
    un = [-382, -671, 1822, 249, -418, 520, 651, -228, 345, -547]
    al_n, a1_n, a2_n = -2338, -4693, -2570
    m_cert = Fraction(1199, 500)
    kc = 140
    jc = kc // 4
    require(jc <= nj, "not enough Weierstrass coefficients")
    ut = [1] + [un[i - 1] * dd ** (i - 1) for i in range(1, 11)]
    vinv = [1] + [0] * kc
    for k in range(1, kc + 1):
        vinv[k] = -sum(ut[i] * vinv[k - i] for i in range(1, min(k, 10) + 1))
    u2s = ps_mul(ut, ut, kc)
    u3s = ps_mul(u2s, ut, kc)
    v2s = ps_mul(vinv, vinv, kc)
    v4s = ps_mul(v2s, v2s, kc)
    ecoef = [ej[j] * m_cert ** j for j in range(jc + 1)]
    lam_c = 1
    for j in range(1, jc + 1):
        lam_c = math.lcm(lam_c, ecoef[j].denominator)
    xs_c = [lam_c * c for c in u2s]
    ys_c = [lam_c * c for c in u3s]
    pj = v2s
    for j in range(1, jc + 1):
        top = kc - 4 * j
        pj = ps_mul(pj, v4s, top) if j > 1 else pj[: top + 1]  # u^(2 - 4j)
        qj = ps_mul(pj, ut, top)  # u^(3 - 4j)
        wj = int(ecoef[j] * lam_c) * dd ** (4 * j)
        for i in range(top + 1):
            xs_c[i + 4 * j] += wj * pj[i]
            ys_c[i + 4 * j] -= (2 * j - 1) * wj * qj[i]
    xx_c = ps_mul(xs_c, xs_c, kc)
    worst_c = Fraction(0)
    for k in range(1, kc + 1):
        b1 = dd ** k * lam_c
        b2 = b1 * lam_c
        cand = []
        if k != 2:
            cand.append(Fraction(abs(xs_c[k]), b1))
        if k != 3:
            cand.append(Fraction(abs(ys_c[k] + al_n * xs_c[k - 1]), b1))
        if k != 4:
            lower = a2_n * dd * lam_c * xs_c[k - 2] if k >= 2 else 0
            cand.append(Fraction(abs(xx_c[k] + a1_n * lam_c * ys_c[k - 1] + lower), b2))
        worst_c = max([worst_c] + cand)
    require(worst_c < 1, "certified disc: a coefficient exceeds one")
    # tail: X and Y are holomorphic on |s| <= 21/20; Cauchy estimate with the mean of the bound over 2000 arcs
    rc = Fraction(21, 20)
    uabs = [Fraction(abs(c), dd) for c in un]
    require(sum(uabs[k - 1] * rc ** k for k in range(1, 11)) < 1, "u has no zero in the closed disc of radius 21/20")
    rf = float(rc)
    lip = sum(k * float(uabs[k - 1]) * rf ** (k - 1) for k in range(1, 11))
    narc = 2000
    eps_c = lip * math.pi * rf / narc + 1e-9
    mu_cf = float(m_cert) ** 0.25 * (1 + 1e-12)
    om1f = float(om1) * (1 - 1e-12)
    require(float(4 * M.zeta(2) * M.catalan) < 6.03, "lattice sum 4 zeta(2) beta(2)")
    ufl = [1.0] + [c / dd for c in un]
    m_x = m_y = m_xx = 0.0
    for i in range(narc):
        sv = cmath.rect(rf, 2 * math.pi * (i + 0.5) / narc)
        uv = abs(sum(c * sv ** k for k, c in enumerate(ufl)))
        lo, hi = uv - eps_c, uv + eps_c
        require(lo > 0, "certified disc: u is too small on the circle")
        xr = (mu_cf * rf / lo / om1f) ** 4
        require(xr < 0.9, "certified disc: a lattice pole is too close to the circle")
        s1 = 4 * xr / (1 - xr) ** 2 - xr / (1 - xr)
        s2 = 8 * xr * (1 + xr) / (1 - xr) ** 3 - 6 * xr / (1 - xr) ** 2 + xr / (1 - xr)
        bx, by = hi ** 2 * (1 + 6.03 * s1), hi ** 3 * (1 + 6.03 * s2)
        m_x += bx / narc
        m_y += by / narc
        m_xx += bx * bx / narc
    al_f, a1_f, a2_f = abs(al_n) / dd, abs(a1_n) / dd, abs(a2_n) / dd
    tail_c = max(
        m_x * rf ** -(kc + 1),
        m_y * rf ** -(kc + 1) + al_f * m_x * rf ** -kc,
        m_xx * rf ** -(kc + 1) + a1_f * m_y * rf ** -kc + a2_f * m_x * rf ** -(kc - 1),
    )
    require(tail_c < 0.5, "certified disc: tail bound")

    # (3) modular disc for Gamma_0(2)+ : integrality at all finite places at once
    n = 40
    pser = [1] + [0] * n
    for k in range(1, n + 1):
        nxt = list(pser)
        for i in range(n + 1 - k):
            nxt[i + k] += pser[i]
        pser = nxt
    pinv = ps_inv(pser, n)
    p12, p24 = ps_pow(pser, 12, n), ps_pow(pser, 24, n)
    pm12, pm18 = ps_pow(pinv, 12, n), ps_pow(pinv, 18, n)
    shift = lambda a: [0] + a[:n]
    amod = [x + 64 * y for x, y in zip(pm12, shift(p12))]
    wser = [64 * c for c in shift(p24)]
    sq = [0] * (n + 1)
    sq[0] = 1
    for k in range(1, n + 1):
        num = wser[k] - sum(sq[i] * sq[k - i] for i in range(1, k))
        require(num % 2 == 0, "square root is not integral")
        sq[k] = num // 2
    one_minus = [1 - wser[0]] + [-c for c in wser[1:]]
    bmod = ps_mul(ps_mul(pm18, one_minus, n), sq, n)
    a2 = ps_mul(amod, amod, n)
    a3 = ps_mul(a2, amod, n)
    require(ps_mul(bmod, bmod, n) == [a3[k] - 256 * (amod[k - 1] if k else 0) for k in range(n + 1)], "B^2 = A^3 - 256 q A")
    require(amod[:6] == [1, 52, 834, 4760, 24703, 94980], "A head")
    require(a2[:6] == [1, 104, 4372, 96256, 1240002, 10698752], "A^2 head")
    require(bmod[:6] == [1, -50, -2599, -29154, -238728, -1404044], "B head")

    def a_eta(qv):
        prod = M.mpf(1)
        for k in range(1, 400):
            prod *= 1 + qv ** k
        return prod

    q1 = M.exp(-M.sqrt(2) * M.pi)
    require(abs(1 / (M.sqrt(q1) * a_eta(q1) ** 12) - 8) < M.mpf("1e-20"), "a(i/sqrt2) = 8")
    q2 = -M.exp(-M.pi)
    require(abs(1 / (q2 * a_eta(q2) ** 24) + 64) < M.mpf("1e-20"), "a((1+i)/2)^2 = -64")
    rho = Fraction(7, 20) ** 4
    worst_mod = max(
        max(abs(amod[k]) * rho ** k for k in range(1, n + 1)),
        max(abs(bmod[k]) * rho ** k for k in range(1, n + 1)),
        max(abs(a2[k]) * rho ** k for k in range(2, n + 1)),
    )
    require(worst_mod == 4372 * rho ** 2 and worst_mod < 1, "modular disc of scale 7/20")
    r1 = M.mpf(1) / 20
    pm_, qm_ = M.mpf(1), M.mpf(1)
    for k in range(1, 200):
        pm_ *= 1 + r1 ** k
        qm_ /= 1 - r1 ** k
    maj_a = qm_ ** 12 + 64 * r1 * pm_ ** 12
    # B is holomorphic on the unit disc and |B|^2 = |A| |A^2 - 256 q|, so sup |B| on |q| = 1/20 is at most maj_b
    maj_b = M.sqrt(maj_a * (maj_a ** 2 + 256 * r1))
    tail_mod = max(maj_a ** 2, maj_b) * (M.mpf(float(rho)) / r1) ** (n + 1)
    require(tail_mod < M.mpf("1e-15"), "modular disc tail")

    # (4) heights
    log2 = M.log(2)
    h_fal = -M.log(area) / 2 - 3 * log2 / 4
    qi = M.exp(-2 * M.pi)
    delta_i = qi
    for k in range(1, 200):
        delta_i *= (1 - qi ** k) ** 24
    h_fal2 = -(12 * M.log(2 * M.pi) + M.log(delta_i)) / 12
    require(abs(h_fal - h_fal2) < M.mpf("1e-20"), "two formulas for the Faltings height")
    require(abs(h_fal + M.mpf("1.3105329259115095")) < M.mpf("1e-15"), "Faltings height of j = 1728")
    mu_lo = M.mpf(15) / 4
    mu_lo = mu_lo ** (M.mpf(1) / 8)
    mu_eq = (M.mpf(5) / 2) ** (M.mpf(1) / 4)
    mu_up = (M.mpf(529) / 96) ** (M.mpf(1) / 4)
    schwarz = M.mpf(2) ** (M.mpf(7) / 4)
    mu_cert = (M.mpf(1199) / 500) ** (M.mpf(1) / 4)
    mu_req = ((1 + 2 * M.sqrt(3)) / 2) ** (M.mpf(1) / 4)
    mu_sym = (M.mpf(8) / 3) ** (M.mpf(1) / 4)
    require(abs(mu_req ** 4 - M.mpf(5) / 2 * (1 + 2 * M.sqrt(3)) / 5) < M.mpf("1e-25"), "M = m / e1 with e1 = 2/5")
    require(mu_lo < mu_req < mu_cert < mu_eq < mu_sym < mu_up < om1 < schwarz, "ordering of radii")
    h_lo = -M.log(mu_up) - 3 * log2 / 4
    h_hi_z = -M.log(mu_lo) - 3 * log2 / 4
    h_hi = -M.log(mu_cert) - 3 * log2 / 4
    require(h_fal < h_lo < h_hi < h_hi_z, "disc height is strictly above the Faltings height")
    require(abs(h_lo + M.mpf("0.946520")) < M.mpf("1e-6") and abs(h_hi_z + M.mpf("0.685080")) < M.mpf("1e-6"), "bracket")
    require(abs(h_hi + M.mpf("0.738519")) < M.mpf("1e-6"), "certified upper bound for the disc height")
    def c_invariants(a1, a2, a3, a4, a6):
        b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
        b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
        c4, c6 = b2 * b2 - 24 * b4, -(b2 ** 3) + 36 * b2 * b4 - 216 * b6
        return c4, c6, -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6

    require(c_invariants(0, 0, 0, -2, 0) == (96, 0, 512), "invariants of E0")
    require(c_invariants(0, -1, 1, -10, -20) == (496, 20008, -161051), "invariants of 11a1")
    require(Fraction(529, 96) == Fraction(529, 12 * 8) and 96 == 12 * 8, "g2 = c4 / 12")
    # |mu|^4 |c4| <= 529 at infinity, |mu|^4 |c4| <= 1 and |mu|^12 |Delta| <= 1 at finite places
    require(abs(h_lo - (M.log(1728) / 12 - M.log(529) / 4)) < M.mpf("1e-25"), "E0 bound = h(j)/12 - log(529)/4")
    require(1728 * 512 == 96 ** 3 and 496 ** 3 == 122023936 and math.gcd(496, 11) == 1, "j-invariants")
    g2_11, g3_11 = M.mpf(124) / 3, M.mpf(2501) / 27
    e_real = [r for r in M.polyroots([4, 0, -g2_11, -g3_11]) if abs(M.im(r)) < M.mpf("1e-20")]
    require(len(e_real) == 1, "11a1 has one real two-torsion point")
    er = M.re(e_real[0])
    aa, bb = 3 * er, M.sqrt(3 * er * er - g2_11 / 4)
    w1 = 2 * M.pi / M.agm(2 * M.sqrt(bb), M.sqrt(2 * bb + aa))
    im_w2 = M.pi / M.agm(2 * M.sqrt(bb), M.sqrt(2 * bb - aa))
    require(abs(w1 - M.mpf("1.26920930427955")) < M.mpf("1e-13"), "real period of 11a1")
    h_fal_11 = -M.log(w1 * im_w2) / 2
    h_lo_11 = -M.log(M.mpf(529) / 496) / 4
    require(abs(h_lo_11 - (M.log(122023936) / 12 - M.log(529) / 4)) < M.mpf("1e-25"), "11a1 bound = h(j)/12 - log(529)/4")
    require(abs(h_fal_11 + M.mpf("0.308")) < M.mpf("1e-3") and h_lo_11 - h_fal_11 > M.mpf("0.29"), "11a1: disc height above Faltings height")
    forms = []
    for m in range(1, 9):
        bound = -m * M.log(area) / 2 - math.ceil(3 * m / 4) * log2
        require(bound <= m * h_fal + M.mpf("1e-25"), "forms bound is at most m h_Fal")
        require((abs(bound - m * h_fal) < M.mpf("1e-25")) == (m % 4 == 0), "equality exactly when 4 | m")
        forms.append(float(bound))

    # (5) graded jets of exp on E0: T'' = 16 T^3
    nt = 50
    tz = [Fraction(0)] * (nt + 1)
    tz[1] = Fraction(1)
    for k in range(2, nt + 1):
        cube = Fraction(0)
        for i in range(1, k - 2):
            if tz[i]:
                for j in range(1, k - 2 - i):
                    if tz[j] and tz[k - 2 - i - j]:
                        cube += tz[i] * tz[j] * tz[k - 2 - i - j]
        tz[k] = 16 * cube / (k * (k - 1))
    require(tz[5] == Fraction(4, 5) and tz[9] == Fraction(8, 15) and tz[13] == Fraction(352, 975), "exp series")
    den = {p: [0] * (nt + 1) for p in (2, 3, 5, 7, 13)}
    power = [Fraction(0)] * (nt + 1)
    power[0] = Fraction(1)
    for r in range(1, nt + 1):
        nxt = [Fraction(0)] * (nt + 1)
        for i in range(r - 1, nt + 1):
            if power[i]:
                for j in range(1, nt + 1 - i, 4):
                    nxt[i + j] += power[i] * tz[j]
        power = nxt
        for k in range(r, nt + 1):
            if power[k]:
                for p in den:
                    den[p][k] = max(den[p][k], -vp_frac(power[k], p))
    require(den[3][1:31] == [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 2, 1, 1, 2, 1, 1, 2, 1, 1, 3, 3, 3, 3], "inert jets at 3")
    for p in (3, 7):
        require(all(den[p][k] <= legendre_sum(k, p, 2) for k in range(1, nt + 1)), "inert envelope")
        require(den[p][p * p] == 1, "inert envelope is attained at p^2")
    require(den[3][11] == 0 and legendre_sum(11, 3, 2) == 1, "inert envelope is not an identity")
    for p in (5, 13):
        require(all(den[p][k] == legendre_sum(k, p, 1) for k in range(1, nt + 1)), "split primes pay the full factorial")
    require(all(v == 0 for v in den[2]), "no dyadic denominators")

    res.update(
        mu_lower_z_disc=float(mu_lo),
        mu_certified_disc=float(mu_cert),
        mu_real_equivariant_ceiling=float(mu_req),
        mu_equivariant_ceiling=float(mu_eq),
        mu_symmetric_ceiling=float(mu_sym),
        certified_disc_exact_order=kc,
        certified_disc_worst_coefficient=float(worst_c),
        certified_disc_tail_bound=tail_c,
        h_disc_upper_z_disc=float(h_hi_z),
        mu_upper=float(mu_up),
        mu_schwarz=float(schwarz),
        min_period=float(om1),
        period_area=float(area),
        h_faltings=float(h_fal),
        h_disc_lower=float(h_lo),
        h_disc_upper=float(h_hi),
        separation_lower=float(h_lo - h_fal),
        separation_upper=float(h_hi - h_fal),
        modular_disc_binding=float(worst_mod),
        modular_disc_scale=float(schwarz * M.mpf(7) / 20),
        forms_bounds_m1_to_8=forms,
        h_faltings_11a1=float(h_fal_11),
        h_disc_lower_11a1=float(h_lo_11),
        separation_lower_11a1=float(h_lo_11 - h_fal_11),
        quarter_log_529=float(M.log(529) / 4),
    )
    return res


# --------------------------------------------------------------------------
# Stage fingerprints
# --------------------------------------------------------------------------
def stage_fingerprints():
    res = {}
    for g in range(1, 9):
        def generated(gens, top):
            reach = {0}
            for v in range(1, top + 1):
                if any(v - k in reach for k in gens if v - k >= 0):
                    reach.add(v)
            return reach

        top = 12 * g + 5
        full = set(range(2 * g, top + 1)) | {0}
        require(generated(range(2 * g, 4 * g + 1), top) == full, "window generates every order from 2g")
        require(generated(range(2 * g, 4 * g), top) == full, "window minus its top still generates")
        require(4 * g - 1 not in generated(range(2 * g, 4 * g - 1), top), "window minus two misses 4g - 1")
    require([(2 * m - 1) * (2 - 1) for m in (2, 3, 4)] == [3, 5, 7], "genus-two pluriform ranks")

    def rho(g, s):
        return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - Fraction((g - 1) ** 2) / (3 * s)

    def env(g, s, e):
        return (2 * g - 2) * (1 - Fraction(1) / e) + 3 * s / (e * e)

    checked = 0
    for g in range(2, 9):
        require(rho(g, Fraction(g - 1)) == Fraction(5 * (g - 1), 3), "rho(g, g-1)")
        for num in range(1, 60):
            s = Fraction(num, 7)
            r = rho(g, s)
            estar = max(Fraction(1), 3 * s / (g - 1))
            require(env(g, s, estar) == r, "rho is the envelope value at e*")
            for en in range(8, 80):
                e = Fraction(en, 8)
                require(env(g, s, e) >= r, "rho is the minimum of the envelope")
                if 3 * s >= g - 1 and e <= 3 * s / (g - 1):
                    require((2 * g - 2) * (1 - 1 / e) + rho(g, s / e) / e == r, "base-change invariance")
            best = min(env(g, s, Fraction(e)) for e in range(1, 400))
            require(best >= r and ((best == r) == (estar.denominator == 1)), "integer envelope")
            checked += 1
        s0 = Fraction(g - 1, 3)
        hstep = Fraction(1, 10 ** 6)
        left = (rho(g, s0) - rho(g, s0 - hstep)) / hstep
        right = (rho(g, s0 + hstep) - rho(g, s0)) / hstep
        require(left == 3 and abs(right - 3) < Fraction(1, 10 ** 4), "rho is C^1 at the junction")
        require(Fraction(4 * g + 2) == Fraction(2 * g + 1, g - 1) * (2 * g - 2), "delta/kappa coefficient ratio")
        require(2 * (3 * g - 3) - g == 5 * g - 6, "rank identity")
        # slope equality (8g+4) lambda = g delta gives delta = (2g+1)/(g-1) kappa with kappa = 12 lambda - delta
        lam = Fraction(g)
        dl = Fraction(8 * g + 4)
        require(dl == Fraction(2 * g + 1, g - 1) * (12 * lam - dl), "Cornalba--Harris extremal ratio")
    require([n * (n - 1) // 2 for n in (2, 3, 4, 5)] == [1, 3, 6, 10], "jet Wronskian different exponents")
    res.update(rho_grid_points=checked)
    return res


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("sqrt_wall", stage_sqrt_wall),
    ("torus", stage_torus),
    ("ell11", stage_ell11),
    ("a5", stage_a5),
    ("disc", stage_disc),
    ("fingerprints", stage_fingerprints),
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
            result = fn()
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": result, "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done})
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
        _, s1 = run(["--stage", "torus", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["torus"], "second run must reuse exactly the saved stage")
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
