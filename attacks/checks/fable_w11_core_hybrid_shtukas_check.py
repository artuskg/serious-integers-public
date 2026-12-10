#!/usr/bin/env python3
"""Fable Wave 11 verifier: hybrid legs, rank loss, the candidate definition and test T1.

Companion to attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md.
Standalone, exact where possible, resumable, well under 20 s in total.

    uv run --offline --with sympy python3 -B attacks/checks/fable_w11_core_hybrid_shtukas_check.py
    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_w11_core_hybrid_shtukas_check.py --stage all
    ... --stage t1 --checkpoint CKPT.json            (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume  (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory)

Stages
  t1        Problem 4: exact complex and real disc certificates on y^2 = x^3 - 2x,
            the ceiling mu^4 <= 165/32, the order-four relaxation, the height bracket
  legs      Problem 1: 11a1 supersingular gain, Newton polygons of multi-leg objects,
            borrowed gain of a CM leg, Frobenius lifts and central classes
  rankloss  Problem 2: Frobenius-Stickelberger determinant, exact valuations, the
            zero test "divisibility > height", relation lattices, torsion, genus two
  hybrid    Problem 3: fingerprints of the candidate definition, the CM leg identity
            (regularized gain = Faltings height + constant) and the predictions

Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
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
from operator import mul
from pathlib import Path

import mpmath
import sympy as sp

SCRIPT_NAME = "fable_w11_core_hybrid_shtukas_check.py"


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


def odd_part(n):
    n = abs(n)
    while n % 2 == 0:
        n //= 2
    return n


# --------------------------------------------------------------------------
# Stage t1: discs on E0 : y^2 = x^3 - 2x
# --------------------------------------------------------------------------
def wp_coeffs(nj):
    """e_j with z^2 wp(z) = 1 + sum_j e_j z^(4j) for g2 = 8, g3 = 0."""
    cw = [Fraction(0)] * (2 * nj + 1)
    cw[2] = Fraction(8, 20)
    for k in range(4, 2 * nj + 1):
        cw[k] = Fraction(3, (2 * k + 1) * (k - 3)) * sum((cw[m] * cw[k - m] for m in range(2, k - 1)), Fraction(0))
    require(all(cw[k] == 0 for k in range(3, 2 * nj + 1, 2)), "odd Weierstrass coefficients vanish")
    return [cw[2 * j] for j in range(nj + 1)]


def gmul(a, b, n):
    """Truncated product of two series with Gaussian-integer coefficients, a = (re, im)."""
    ar, ai = a
    br, bi = b
    la, lb = len(ar), len(br)
    asum = [x + y for x, y in zip(ar, ai)]
    bsum = [x + y for x, y in zip(br, bi)]
    brr, bir, bsr = br[::-1], bi[::-1], bsum[::-1]
    cr, ci = [0] * (n + 1), [0] * (n + 1)
    for k in range(n + 1):
        lo, hi = max(0, k - lb + 1), min(k, la - 1)
        if lo > hi:
            continue
        s0, s1 = lb - 1 - k + lo, lb - k + hi
        rr = sum(map(mul, ar[lo : hi + 1], brr[s0:s1]))
        ii = sum(map(mul, ai[lo : hi + 1], bir[s0:s1]))
        cc = sum(map(mul, asum[lo : hi + 1], bsr[s0:s1]))
        cr[k] = rr - ii
        ci[k] = cc - rr - ii
    return cr, ci


B_MAJ, RHO_MAJ = Fraction(39, 10), Fraction(1, 22)


def disc_certificate(un, alphas, m_cert, dd, kc, rc, ej, narc=2000):
    """Exact check of an IsDisc 1 datum z = mu s / u(s) on E0, mu^4 = m_cert.

    u = 1 + sum_k (un[k-1][0] + i un[k-1][1]) / dd * s^k and
    f2 = X, f3 = Y + alpha s X, f4 = X^2 + alpha1 s Y + alpha2 s^2 X, where
    X = u^2 + sum_j e_j M^j s^(4j) u^(2-4j), Y = u^3 - sum_j (2j-1) e_j M^j s^(4j) u^(3-4j).
    The coefficient of s^k is stored as an integer scaled by dd^k (and by lam or lam^2).
    Orders 1..kc are checked exactly; the orders 2, 3, 4 of f2, f3, f4 are free constants.
    """
    n_u, jc = len(un), kc // 4
    ur = [1] + [un[i][0] * dd ** i for i in range(n_u)]
    ui = [0] + [un[i][1] * dd ** i for i in range(n_u)]
    vr, vi = [1] + [0] * kc, [0] * (kc + 1)
    for k in range(1, kc + 1):
        m = min(k, n_u)
        a_r, a_i = ur[1 : m + 1], ui[1 : m + 1]
        b_r, b_i = vr[k - m : k][::-1], vi[k - m : k][::-1]
        vr[k] = -(sum(map(mul, a_r, b_r)) - sum(map(mul, a_i, b_i)))
        vi[k] = -(sum(map(mul, a_r, b_i)) + sum(map(mul, a_i, b_r)))
    u, v = (ur, ui), (vr, vi)
    one = gmul(u, v, kc)
    require(one[0] == [1] + [0] * kc and one[1] == [0] * (kc + 1), "series inverse of u")
    u2 = gmul(u, u, kc)
    u3 = gmul(u2, u, kc)
    v2 = gmul(v, v, kc)
    v4 = gmul(v2, v2, kc)
    ecoef = [ej[j] * m_cert ** j for j in range(jc + 1)]
    lam = 1
    for j in range(1, jc + 1):
        lam = math.lcm(lam, ecoef[j].denominator)
    xr, xi = [lam * c for c in u2[0]], [lam * c for c in u2[1]]
    yr, yi = [lam * c for c in u3[0]], [lam * c for c in u3[1]]
    pj = v2
    for j in range(1, jc + 1):
        top = kc - 4 * j
        pj = gmul(pj, v4, top) if j > 1 else (pj[0][: top + 1], pj[1][: top + 1])  # u^(2 - 4j)
        qj = gmul(pj, u, top)  # u^(3 - 4j)
        wj = int(ecoef[j] * lam) * dd ** (4 * j)
        w2 = (2 * j - 1) * wj
        for i in range(top + 1):
            xr[i + 4 * j] += wj * pj[0][i]
            xi[i + 4 * j] += wj * pj[1][i]
            yr[i + 4 * j] -= w2 * qj[0][i]
            yi[i + 4 * j] -= w2 * qj[1][i]
    wr, wi = gmul((xr, xi), (xr, xi), kc)
    (pa, qa), (p1, q1), (p2, q2) = alphas
    worst, tight = Fraction(0), 0
    for k in range(1, kc + 1):
        b1 = dd ** k * lam
        b2 = b1 * lam
        vals = []
        if k != 2:
            vals.append(Fraction(xr[k] ** 2 + xi[k] ** 2, b1 * b1))
        if k != 3:
            fr = yr[k] + pa * xr[k - 1] - qa * xi[k - 1]
            fi = yi[k] + pa * xi[k - 1] + qa * xr[k - 1]
            vals.append(Fraction(fr * fr + fi * fi, b1 * b1))
        if k != 4:
            fr = wr[k] + lam * (p1 * yr[k - 1] - q1 * yi[k - 1])
            fi = wi[k] + lam * (p1 * yi[k - 1] + q1 * yr[k - 1])
            if k >= 2:
                fr += dd * lam * (p2 * xr[k - 2] - q2 * xi[k - 2])
                fi += dd * lam * (p2 * xi[k - 2] + q2 * xr[k - 2])
            vals.append(Fraction(fr * fr + fi * fi, b2 * b2))
        for val in vals:
            worst = max(worst, val)
            tight += val > Fraction(98, 100)
    require(worst < 1, "disc certificate: an exact coefficient has modulus above one")
    # Tail: Cauchy estimate with the mean of a majorant over narc arcs of |s| = rc.
    # |X| <= hi^2 + lo^2 B S1(q), |Y| <= hi^3 + lo^3 B S2(q), q = M rc^4 / (22 lo^4) < 1, where
    # lo <= |u| <= hi on the arc and e_j <= B (4j - 1) / 22^j (stage t1 proves this bound).
    rf = float(rc)
    uf = [1.0 + 0j] + [complex(a, b) / dd for a, b in un]
    lip = sum(k * abs(uf[k]) * rf ** (k - 1) for k in range(1, n_u + 1))
    eps = lip * math.pi * rf / narc + 1e-9
    mf = float(m_cert) * (1 + 1e-12)
    bm, rho = float(B_MAJ), float(RHO_MAJ)
    mx = my = mxx = qmax = 0.0
    samples = []
    for i in range(narc):
        sv = cmath.rect(rf, 2 * math.pi * (i + 0.5) / narc)
        acc = 0j
        for c in reversed(uf):
            acc = acc * sv + c
        samples.append(acc)
        lo, hi = abs(acc) - eps, abs(acc) + eps
        require(lo > 0, "disc certificate: u is too small on the circle")
        q = mf * rf ** 4 / lo ** 4 * rho * (1 + 1e-12)
        require(q < 0.95, "disc certificate: a lattice pole is too close to the circle")
        qmax = max(qmax, q)
        s1 = 4 * q / (1 - q) ** 2 - q / (1 - q)
        s2 = 8 * q * (1 + q) / (1 - q) ** 3 - 6 * q / (1 - q) ** 2 + q / (1 - q)
        bx, by = hi ** 2 + lo ** 2 * bm * s1, hi ** 3 + lo ** 3 * bm * s2
        mx += bx / narc
        my += by / narc
        mxx += bx * bx / narc
    # u has no zero in |s| <= rc: between neighbouring samples u moves by less than |u|, so the
    # principal arguments add up to the winding number. Then z = mu s / u is holomorphic on the
    # closed disc, |z|^4 <= 22 qmax < 22 there by the maximum principle, and X, Y are holomorphic.
    require(2 * eps < min(abs(c) for c in samples), "disc certificate: sampling is too coarse for the winding number")
    winding = sum(cmath.phase(samples[i] / samples[i - 1]) for i in range(narc)) / (2 * math.pi)
    require(abs(winding) < 1e-6, "disc certificate: u has a zero inside the circle")
    a0, a1, a2 = (abs(complex(p, q)) / dd for p, q in alphas)
    tail = (1 + 1e-9) * rf ** -(kc + 1) * max(mx, my + a0 * rf * mx, mxx + a1 * rf * my + a2 * rf * rf * mx)
    require(tail < 1, "disc certificate: tail bound")
    return {"worst_sq": float(worst), "tight": int(tight), "tail": tail, "qmax": qmax, "order": kc, "zeros_of_u_inside": int(round(winding))}


CPLX_RE = [19630, -102045, -89129, -39309, 38016, 28998, -154847, 5441, 1012, -19227,
           44306, 15986, 19637, 20282, -8455, -8780, 1105, -7214, -294, 3084]
CPLX_IM = [-103239, -111836, 12681, 3376, -1325, 38648, 47212, 47250, 12980, 17823,
           9053, -1470, -24707, -19313, -9761, 74, -10825, 201, 3659, 8880]
CPLX_AL = [(-1033643, 87777), (888615, 652871), (-782934, 762904)]
CPLX_M = Fraction(6751, 2500)
REAL_RE = [39624, -106769, -43394, -27577, 18220, 35644, -148908, -21252, 19029, 6854,
           11557, 30253, 30821, 20127, 1784, -20476, -11494, 5096]
REAL_AL = [(-1118571, 0), (841206, 0), (-682040, 0)]
REAL_M = Fraction(13087, 5000)
CERT_DD = 10 ** 6


def stage_t1():
    res = {}
    mpmath.mp.dps = 30
    M = mpmath
    nj = 44
    ej = wp_coeffs(nj)
    require(ej[1] == Fraction(2, 5) and ej[2] == Fraction(4, 75) and ej[3] == Fraction(16, 4875), "e1, e2, e3")
    require(all(ej[j] == Fraction(3, (4 * j + 1) * (2 * j - 3)) * sum(ej[a] * ej[j - a] for a in range(1, j)) for j in range(2, nj + 1)), "lemniscatic recurrence")
    # Majorant lemma: 0 < e_j <= (39/10) (4j - 1) / 22^j for every j >= 1.
    # Base cases j <= 6 are exact; for j >= 7 the recurrence and the sum identity give
    # e_j <= B rho^j (4j - 1) * B / beta_j with beta_j = (4j-1)(4j+1)(2j-3) / ((j-1)(8j^2-4j+3)) >= B.
    require(all(0 < ej[j] <= B_MAJ * (4 * j - 1) * RHO_MAJ ** j for j in range(1, nj + 1)), "majorant, direct")
    require(all(3 * sum((4 * a - 1) * (4 * (j - a) - 1) for a in range(1, j)) == (j - 1) * (8 * j * j - 4 * j + 3) for j in range(1, 120)), "sum identity")
    require(all(10 * (16 * j * j - 1) * (2 * j - 3) - 39 * (j - 1) * (8 * j * j - 4 * j + 3) == 8 * j ** 3 - 12 * j * j - 293 * j + 147 for j in range(1, 120)), "beta_j - 39/10")
    tt = sp.symbols("t")
    shifted = sp.Poly(sp.expand(8 * (tt + 7) ** 3 - 12 * (tt + 7) ** 2 - 293 * (tt + 7) + 147), tt)
    require(all(c > 0 for c in shifted.all_coeffs()), "beta_j >= 39/10 for every j >= 7")
    require(8 * 6 ** 3 - 12 * 36 - 293 * 6 + 147 < 0, "the induction threshold j = 7 is sharp")

    # Exact certificates.
    cplx = disc_certificate(list(zip(CPLX_RE, CPLX_IM)), CPLX_AL, CPLX_M, CERT_DD, 170, Fraction(26, 25), ej)
    real = disc_certificate([(a, 0) for a in REAL_RE], REAL_AL, REAL_M, CERT_DD, 92, Fraction(53, 50), ej)
    require(any(CPLX_IM) and CPLX_RE[0] != 0, "the complex disc is not real and has a term of odd order")
    eq_ceiling, sym_ceiling = Fraction(240, 96), Fraction(256, 96)
    real_eq_sq = Fraction(13, 4)  # ((1 + 2 sqrt 3) / 2)^2 = (13 + 4 sqrt 3) / 4 < 5
    require(eq_ceiling == Fraction(5, 2) and sym_ceiling == Fraction(8, 3), "equivariant ceilings 240/96 and 256/96")
    require(CPLX_M > sym_ceiling > REAL_M > eq_ceiling > Fraction(1199, 500), "T1: both certified discs exceed 5/2")
    require((2 * eq_ceiling - 1) ** 2 > 12 and real_eq_sq == Fraction(13, 4), "(1 + 2 sqrt 3)/2 < 5/2")

    # Ceiling mu^4 <= 165/32 from orders <= 4 (general curve: |mu|^4 |c4| <= 495).
    u1, u2, u3, u4, al, al1, al2, mm = sp.symbols("u1 u2 u3 u4 alpha alpha1 alpha2 M")
    xc = [1, 2 * u1, 2 * u2 + u1 ** 2, 2 * u3 + 2 * u1 * u2, 2 * u4 + 2 * u1 * u3 + u2 ** 2 + sp.Rational(2, 5) * mm]
    yc = [1, 3 * u1, 3 * u2 + 3 * u1 ** 2, 3 * u3 + 6 * u1 * u2 + u1 ** 3,
          3 * u4 + 6 * u1 * u3 + 3 * u2 ** 2 + 3 * u1 ** 2 * u2 - sp.Rational(2, 5) * mm]
    ss = sp.symbols("s")
    useries = 1 + u1 * ss + u2 * ss ** 2 + u3 * ss ** 3 + u4 * ss ** 4
    for cs, expr in ((xc, useries ** 2 + sp.Rational(2, 5) * mm * ss ** 4), (yc, useries ** 3 - sp.Rational(2, 5) * mm * ss ** 4)):
        pe = sp.Poly(sp.expand(expr), ss)
        require(all(sp.expand(pe.coeff_monomial(ss ** k) - cs[k]) == 0 for k in range(5)), "series heads of X and Y")
    wc = [sp.expand(sum(xc[i] * xc[k - i] for i in range(k + 1))) for k in range(5)]
    a_, xi3, xi4 = xc[1], xc[3], xc[4]
    ep1, ep2, ep4 = yc[1] + al, yc[2] + al * xc[1], yc[4] + al * xc[3]
    de1, de2, de3 = wc[1] + al1, wc[2] + al1 * yc[1] + al2, wc[3] + al1 * yc[2] + al2 * xc[1]
    b_ = ep2 - a_ * ep1
    w_ = 4 * b_ + 3 * a_ ** 2
    tau = 2 * ep1 - sp.Rational(3, 2) * a_
    dd_ = de3 - de1 * b_ - a_ * de2
    require(sp.expand(u2 - w_ / 12) == 0, "u2 = w / 12")
    require(sp.expand(3 * xi4 - 2 * ep4 + 3 * u2 ** 2 + xi3 * tau - 2 * mm) == 0, "identity I1")
    require(sp.expand(a_ ** 3 + 2 * a_ * b_ + dd_ - 2 * xi3) == 0, "identity I2 (order-four witness)")
    require(sp.expand(tau * a_ - 2 * ep2 + w_ / 2) == 0, "tau a = 2 eps2 - w/2")
    final = 3 * xi4 - 2 * ep4 + (w_ * (4 * ep2 + a_ ** 2) - 4 * ep2 * a_ ** 2) / 48 + sp.Rational(5, 6) * xi3 * tau + tau * dd_ / 12
    require(sp.expand(final - 2 * mm) == 0, "identity I3")
    bound2m = 3 + 2 + Fraction(11 * 5 + 4, 48) + Fraction(5, 6) * Fraction(7, 2) + Fraction(7, 2) * 4 / 12
    require(bound2m == Fraction(165, 16) and bound2m / 2 == Fraction(165, 32), "2M <= 165/16")
    old2m = 5 + 3 * Fraction(11, 12) ** 2 + Fraction(7, 2)
    require(old2m / 2 == Fraction(529, 96) and Fraction(165, 32) < Fraction(529, 96), "165/32 improves 529/96")
    require(12 * 8 * Fraction(165, 32) == 495 and 12 * 8 * Fraction(529, 96) == 529, "general form |mu|^4 |c4| <= 495")

    # The order-four relaxation has an exact feasible point with M = (73 + 14 sqrt 3) / 24.
    r3 = sp.sqrt(3)
    va, ve1, ve2, vx3 = 1 - r3, 1, -1, 1
    sol_u1 = va / 2
    sol_al = ve1 - 3 * sol_u1
    vb = ve2 - va * ve1
    sol_u2 = (4 * vb + 3 * va ** 2) / 12
    sol_u3 = sp.Rational(vx3, 2) - sol_u1 * sol_u2
    sub0 = {u1: sol_u1, u2: sol_u2, u3: sol_u3, al: sol_al}
    lin = sp.solve([sp.expand(xi4.subs(sub0)) - 1, sp.expand(ep4.subs(sub0)) + 1], [u4, mm], dict=True)[0]
    sub0.update(lin)
    sub0[al1] = sp.expand(1 - wc[1].subs(sub0))
    sub0[al2] = sp.expand(1 - (wc[2] + al1 * yc[1]).subs(sub0))
    vals = [sp.simplify(e.subs(sub0)) for e in (a_, ep1, ep2, xi3, xi4, ep4, de1, de2, de3)]
    require(sp.simplify(vals[0] - (1 - r3)) == 0 and vals[1:] == [1, -1, 1, 1, -1, 1, 1, 1], "order-four point: constraint values")
    m_r4 = sp.simplify(sub0[mm])
    require(sp.simplify(m_r4 - (73 + 14 * r3) / 24) == 0, "order-four point: M = (73 + 14 sqrt 3)/24")
    require(sp.simplify(va ** 2 + 2 * vb) == 0 and sp.simplify(sp.Abs(vb) + sp.Abs(va) - 1) == 0, "order-four point: a^2 + 2b = 0 and |a| + |b| = 1")
    require(Fraction(405, 100) < Fraction(165, 32) and 4.05 < float(m_r4) < 4.06, "orders <= 4 cannot prove a ceiling below 4.052")

    # Heights.
    log2 = M.log(2)
    h_of = lambda mval: -M.log(mval) / 4 - 3 * log2 / 4
    h_lo, h_hi, h_hi_real = h_of(M.mpf(165) / 32), h_of(M.mpf(6751) / 2500), h_of(M.mpf(13087) / 5000)
    h_lo_old, h_hi_old = h_of(M.mpf(529) / 96), h_of(M.mpf(1199) / 500)
    area = M.gamma(M.mpf(1) / 4) ** 4 / (8 * M.sqrt(2) * M.pi)
    h_fal = -M.log(area) / 2 - 3 * log2 / 4
    require(abs(h_lo_old + M.mpf("0.946520")) < M.mpf("1e-6") and abs(h_hi_old + M.mpf("0.738519")) < M.mpf("1e-6"), "Wave 10 bracket")
    require(abs(h_fal + M.mpf("1.3105329259115095")) < M.mpf("1e-15"), "Faltings height of E0")
    require(h_fal < h_lo_old < h_lo < h_hi < h_hi_real < h_hi_old, "the bracket shrinks on both sides")
    require(abs(h_lo + M.mpf("0.929913")) < M.mpf("1e-6") and abs(h_hi + M.mpf("0.768210")) < M.mpf("1e-6"), "new bracket")
    mu_eq = (M.mpf(5) / 2) ** (M.mpf(1) / 4)
    mu_cert = (M.mpf(6751) / 2500) ** (M.mpf(1) / 4)
    require(abs(mu_eq - M.mpf("1.2574334296829355")) < M.mpf("1e-15") and mu_cert > mu_eq + M.mpf("0.024"), "mu_C > (5/2)^(1/4)")
    om1 = M.sqrt(area)
    require(float(CPLX_M) < 22 < float(om1 ** 4) < 23.7, "majorant radius 22 < omega^4")
    res.update(
        complex_disc=cplx,
        real_disc=real,
        complex_disc_mu4=[CPLX_M.numerator, CPLX_M.denominator],
        real_disc_mu4=[REAL_M.numerator, REAL_M.denominator],
        mu_complex_certified=float(mu_cert),
        mu_real_certified=float((M.mpf(13087) / 5000) ** (M.mpf(1) / 4)),
        mu_equivariant_ceiling=float(mu_eq),
        mu4_ceiling=[165, 32],
        c4_ceiling_general=495,
        order4_relaxation_point=float(m_r4),
        h_disc_lower=float(h_lo),
        h_disc_upper=float(h_hi),
        h_disc_upper_real_disc=float(h_hi_real),
        h_disc_bracket_width=float(h_hi - h_lo),
        h_disc_bracket_width_wave10=float(h_hi_old - h_lo_old),
        h_faltings=float(h_fal),
    )
    return res


# --------------------------------------------------------------------------
# Stage legs: where can a leg of height >= 2 come from?
# --------------------------------------------------------------------------
def kron_mul(a, b, n):
    """Truncated product of integer coefficient lists by Kronecker substitution (64-bit slots)."""
    bias = 1 << 63
    ones = lambda m: ((1 << (64 * m)) - 1) // ((1 << 64) - 1)

    def pack(c):
        raw = b"".join((x + bias).to_bytes(8, "little") for x in c)
        return int.from_bytes(raw, "little") - bias * ones(len(c))

    m = len(a) + len(b) - 1
    full = pack(a) * pack(b) + bias * ones(m)
    raw = full.to_bytes(8 * m, "little")
    return [int.from_bytes(raw[8 * k : 8 * k + 8], "little") - bias for k in range(min(m, n + 1))]


def newton_slopes(coeffs, p):
    """p-adic valuations of the roots of sum_i coeffs[i] T^i, with multiplicity."""
    pts = [(i, vp_int(c, p)) for i, c in enumerate(coeffs) if c != 0]
    hull = []
    for pt in pts:
        while len(hull) >= 2 and (hull[-1][1] - hull[-2][1]) * (pt[0] - hull[-2][0]) >= (pt[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(pt)
    out = []
    for (x0, y0), (x1, y1) in zip(hull, hull[1:]):
        out += [Fraction(y0 - y1, x1 - x0)] * (x1 - x0)
    return sorted(out)


def quintic_mulmod(a, b, red, p):
    c = [0] * 9
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                c[i + j] += ai * bj
    for k in range(8, 4, -1):
        ck = c[k] % p
        if ck:
            for i in range(5):
                c[k - 5 + i] += ck * red[i]
    return [x % p for x in c[:5]]


def quintic_xpow(e, red, p):
    result, base = [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]
    while e:
        if e & 1:
            result = quintic_mulmod(result, base, red, p)
        e >>= 1
        if e:
            base = quintic_mulmod(base, base, red, p)
    return result


def divpol_table(nmax, a, b, p):
    """f_n modulo p for y^2 = x^3 + a x + b: psi_n = f_n (n odd), 2 y f_n (n even)."""

    def pm(u, v):
        out = [0] * (len(u) + len(v) - 1)
        for i, ui in enumerate(u):
            if ui:
                for j, vj in enumerate(v):
                    out[i + j] += ui * vj
        return trim([c % p for c in out])

    def trim(u):
        while len(u) > 1 and u[-1] == 0:
            u.pop()
        return u

    def sub(u, v):
        n = max(len(u), len(v))
        return trim([((u[i] if i < len(u) else 0) - (v[i] if i < len(v) else 0)) % p for i in range(n)])

    cubic = [b % p, a % p, 0, 1]
    big = pm([16], pm(cubic, cubic))  # (2y)^4
    f = {0: [0], 1: [1], 2: [1], 3: trim([c % p for c in (-a * a, 12 * b, 6 * a, 0, 3)]),
         4: trim([c % p for c in (2 * (-8 * b * b - a ** 3), -8 * a * b, -10 * a * a, 40 * b, 10 * a, 0, 2)])}
    for n in range(5, nmax + 1):
        m = n // 2
        if n % 2:
            t1, t2 = pm(f[m + 2], pm(f[m], pm(f[m], f[m]))), pm(f[m - 1], pm(f[m + 1], pm(f[m + 1], f[m + 1])))
            f[n] = sub(pm(big, t1), t2) if m % 2 == 0 else sub(t1, pm(big, t2))
        else:
            f[n] = pm(f[m], sub(pm(f[m + 2], pm(f[m - 1], f[m - 1])), pm(f[m - 2], pm(f[m + 1], f[m + 1]))))
    return f, pm, sub, cubic


def gain2(p):
    """Log-radius gain of a one-dimensional formal group of height two over the torus."""
    return p * math.log(p) / (p * p - 1)


def stage_legs():
    res = {}
    nmax = 20000
    primes = primes_upto(nmax)
    # 11a1 = eta(z)^2 eta(11z)^2
    euler = [0] * (nmax + 1)
    k = 0
    while k * (3 * k - 1) // 2 <= nmax:
        for kk in (k, -k):
            e = kk * (3 * kk - 1) // 2
            if e <= nmax:
                euler[e] = -1 if kk % 2 else 1
        k += 1
    e11 = [0] * (nmax + 1)
    for e in range(0, nmax // 11 + 1):
        e11[11 * e] = euler[e]
    prod = kron_mul(kron_mul(euler, euler, nmax), kron_mul(e11, e11, nmax), nmax)
    an = [0] + prod[:nmax]  # a_n = coefficient of q^(n-1) in E(q)^2 E(q^11)^2
    require(an[1:12] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1], "q-expansion of 11a1")
    require(all(an[m * n] == an[m] * an[n] for m in (2, 3, 5, 7, 13) for n in (9, 17, 19, 29, 31) if math.gcd(m, n) == 1), "multiplicativity")
    for p in primes_upto(97):
        if p == 11:
            continue
        if p == 2:
            aff = sum(1 for x in range(2) for y in range(2) if (y * y + y - (x ** 3 - x * x - 10 * x - 20)) % 2 == 0)
        else:
            aff = 0
            for x in range(p):
                d = (1 + 4 * (x ** 3 - x * x - 10 * x - 20)) % p
                aff += 1 if d == 0 else (2 if pow(d, (p - 1) // 2, p) == 1 else 0)
        require(an[p] == p - aff, "a_p of 11a1 by point counting")
    require(all(an[p] ** 2 < 4 * p for p in primes), "Hasse bound")
    ss = [p for p in primes if p != 11 and an[p] % p == 0]
    ss_expected = [2, 19, 29, 199, 569, 809, 1289, 1439, 2539, 3319, 3559, 3919, 5519, 9419, 9539, 9929,
                   11279, 11549, 13229, 14489, 17239, 18149, 18959, 19319]
    require(ss == ss_expected, "supersingular primes of 11a1 below 20000")
    g1200 = sum(gain2(p) for p in ss if p <= 1200)
    g20000 = sum(gain2(p) for p in ss)
    require(abs(g1200 - 0.7798) < 5e-5, "supersingular gain to 1200 (Wave 10)")
    require(abs(g20000 - 0.809898) < 1e-6 and len(ss) == 24 < nmax ** 0.75, "supersingular gain to 20000")
    lt_c = len(ss) * math.log(nmax) / math.sqrt(nmax)  # Lang-Trotter shape c sqrt(X) / log X
    tail_guess = lt_c / math.sqrt(nmax)  # integral of (log t / t) d(c sqrt t / log t) beyond X
    require(1.5 < lt_c < 1.9 and 0.010 < tail_guess < 0.014, "Lang-Trotter extrapolation")

    # E0 : y^2 = x^3 - 2x has a_p = 0 exactly at p = 3 mod 4 (and at 2)
    def ap_e0(p):
        return -sum((0 if v == 0 else (1 if pow(v, (p - 1) // 2, p) == 1 else -1)) for v in ((x ** 3 - 2 * x) % p for x in range(p)))

    small = [p for p in primes if 2 < p < 1200]
    a0 = {p: ap_e0(p) for p in small}
    require(all((a0[p] == 0) == (p % 4 == 3) for p in small), "E0 is supersingular exactly at p = 3 mod 4")
    require(all(a0[p] % 2 == 0 and a0[p] ** 2 < 4 * p for p in small), "E0 traces")

    # Newton polygons: self-products, symmetric squares and Hecke translates stay ordinary;
    # a second leg with CM by Z[i] gives slopes 1/2 at density one half, whatever a_p is.
    half = Fraction(1, 2)
    hodge = [0, 1, 1, 2]
    census = {"ord_x_ord": 0, "ord_x_ss": 0, "ss_x_ord": 0, "ss_x_ss": 0}
    for p in small:
        if p == 11:
            continue
        a, b = an[p], a0[p]
        s1 = newton_slopes([p, -a, 1], p)
        ordinary = a % p != 0
        require(s1 == ([0, 1] if ordinary else [half, half]), "Newton polygon of E")
        sym2 = newton_slopes([-p ** 3, p * p + p * (a * a - 2 * p), -(a * a - p), 1], p)
        self2 = newton_slopes([p ** 4, -a * a * p * p, p * (2 * a * a - 2 * p), -a * a, 1], p)
        if ordinary:
            require(sym2 == [0, 1, 2] and self2 == hodge, "Sym^2 and E x E are ordinary when E is")
        tens = newton_slopes([p ** 4, -a * b * p * p, p * (a * a + b * b - 2 * p), -a * b, 1], p)
        require(sum(tens) == 4 and all(sum(tens[:i]) >= sum(hodge[:i]) for i in range(1, 5)), "Newton above Hodge")
        key = ("ord" if ordinary else "ss") + "_x_" + ("ord" if b % p else "ss")
        census[key] += 1
        want = {"ord_x_ord": hodge, "ord_x_ss": [half, half, 3 * half, 3 * half], "ss_x_ord": [half, half, 3 * half, 3 * half], "ss_x_ss": [1, 1, 1, 1]}[key]
        require(tens == want, "Newton polygon of H^1(E) (x) H^1(E0)")
    require(census == {"ord_x_ord": 92, "ord_x_ss": 97, "ss_x_ord": 3, "ss_x_ss": 2}, f"census of Brauer-leg heights below 1200: {census}")
    # unit-twist invisibility: at p = 3 mod 4 the polygon is the same for every unit trace a
    for p in (q for q in small if q % 4 == 3 and q < 200):
        for a in range(-int(2 * math.sqrt(p)), int(2 * math.sqrt(p)) + 1):
            if a % p:
                require(newton_slopes([p ** 4, 0, p * (a * a - 2 * p), 0, 1], p) == [half, half, 3 * half, 3 * half], "unit twist")
    # borrowed gain: sum over p = 3 mod 4 with 11a1 ordinary of the height-two gain
    table = {}
    run = own = common = 0.0
    marks = [1250, 2500, 5000, 10000, 20000]
    for idx, p in enumerate(primes):
        if p % 4 == 3:
            own += gain2(p)
            if p != 11 and an[p] % p:
                run += gain2(p)
            elif p != 11:
                common += gain2(p)
        nxt = primes[idx + 1] if idx + 1 < len(primes) else nmax + 1
        for mk in marks:
            if p <= mk < nxt:
                table[mk] = (run, own, common)
    offs = [table[mk][0] - 0.5 * math.log(mk) for mk in (1250, 2500, 5000, 10000, 20000)]
    require(max(offs) - min(offs) < 0.03, "two-leg gain is (1/2) log X + O(1)")
    require(table[20000][0] > 4.0 and abs(table[20000][1] - table[20000][0] - gain2(11) - table[20000][2]) < 1e-12, "borrowed gain bookkeeping")
    require(table[20000][0] > 4 * g20000, "the borrowed gain already exceeds four times the bounded own gain")

    # A leg of height two is a prime at which the global endomorphism [p] is purely inseparable:
    # psi_p is a nonzero constant modulo p and x o [p] = x^(p^2), so [-p]^* lifts the p^2-Frobenius.
    # At an ordinary prime psi_p is a p-th power of degree p (p - 1) / 2 and no power of Frobenius lifts.
    short11 = (-27 * 496, -54 * 20008)
    leg_tests = []
    for name, (ca, cb), trace, plist in (("11a1", short11, lambda q: an[q], (5, 7, 13, 17, 19)), ("E0", (-2, 0), lambda q: a0[q], (3, 5, 7, 13))):
        for p in plist:
            f, pm, sub, cubic = divpol_table(p + 1, ca, cb, p)
            fp = f[p]
            if trace(p) % p == 0:
                require(len(fp) == 1 and fp[0] != 0, "supersingular: psi_p is a nonzero constant modulo p")
                c2 = fp[0] * fp[0] % p
                lhs = sub([0, c2], pm([4], pm(cubic, pm(f[p - 1], f[p + 1]))))
                require(lhs == [0] * (p * p) + [c2], "supersingular: x o [p] = x^(p^2) modulo p")
                leg_tests.append([name, p, 2])
            else:
                require(len(fp) - 1 == p * (p - 1) // 2 and all(c == 0 for i, c in enumerate(fp) if i % p), "ordinary: psi_p is a p-th power of degree p(p-1)/2")
                leg_tests.append([name, p, 1])
    require([t[2] for t in leg_tests] == [1, 1, 1, 1, 2, 2, 1, 2, 1], "heights of the tested legs")

    # Frobenius lifts: a ring endomorphism of O_K lifting Frobenius exists iff the class is central.
    xs = sp.symbols("x")
    f5 = xs ** 5 - xs ** 4 - 18 * xs ** 3 - 15 * xs ** 2 + 13 * xs + 3
    g5 = xs ** 5 + xs ** 4 - 4 * xs ** 3 - 3 * xs ** 2 + 3 * xs + 1
    require(sp.discriminant(f5, xs) == 41959 ** 2 and sp.isprime(41959), "A5 quintic: discriminant 41959^2")
    require(sp.discriminant(g5, xs) == 11 ** 4, "cyclic quintic: discriminant 11^4")
    red_f, red_g = [-3, -13, 15, 18, 1], [-1, -3, 3, 4, -1]
    xid = [0, 1, 0, 0, 0]
    split = [p for p in primes if quintic_xpow(p, red_f, p) == xid]
    require(len(primes) == 2262 and len(split) == 35, "A5: Frobenius lifts exist at 35 of 2262 primes")
    require(sum(1 for r in range(17) if (r ** 5 - r ** 4 - 18 * r ** 3 - 15 * r * r + 13 * r + 3) % 17 == 0) == 1, "one root modulo 17: K has no automorphism")
    cyc_ok = 0
    for p in primes_upto(2000):
        if p == 11:
            continue
        kexp = next(k for k in range(5) if (pow(2, k, 11) - p) % 11 == 0 or (pow(2, k, 11) + p) % 11 == 0)
        img = [x % p for x in xid]
        for _ in range(kexp):
            img = quintic_mulmod(img, img, red_g, p)
            img[0] = (img[0] - 2) % p
        require(quintic_xpow(p, red_g, p) == img, "cyclic quintic: Frobenius is the automorphism theta -> theta^2 - 2 iterated")
        cyc_ok += 1
    require(cyc_ok == 302, "cyclic quintic: a Frobenius lift at every unramified prime below 2000")
    res.update(
        supersingular_primes_11a1=ss,
        gain_1200=g1200,
        gain_20000=g20000,
        lang_trotter_constant=lt_c,
        gain_limit_guess=g20000 + tail_guess,
        brauer_leg_census_below_1200=census,
        two_leg_gain={str(mk): table[mk][0] for mk in table},
        two_leg_gain_minus_half_log={str(mk): table[mk][0] - 0.5 * math.log(mk) for mk in table},
        e0_own_gain_20000=table[20000][1],
        common_supersingular_gain_20000=table[20000][2],
        a5_frobenius_lifts=[len(split), len(primes)],
        a5_first_split_primes=split[:6],
        cyclic_frobenius_lifts=[cyc_ok, cyc_ok],
        leg_heights_by_division_polynomial=leg_tests,
    )
    return res


# --------------------------------------------------------------------------
# Stage rankloss: when does a determinant vanish for a new reason?
# --------------------------------------------------------------------------
def ec_ops(coeffs, p=None):
    """Group law of y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6 over Q or F_p; None is the origin."""
    a1, a2, a3, a4, a6 = coeffs
    if p is None:
        inv, norm = (lambda z: 1 / Fraction(z)), (lambda z: Fraction(z))
    else:
        inv, norm = (lambda z: pow(z % p, -1, p)), (lambda z: z % p)

    def neg(pt):
        return None if pt is None else (pt[0], norm(-pt[1] - a1 * pt[0] - a3))

    def add(pt, qt):
        if pt is None:
            return qt
        if qt is None:
            return pt
        (x1, y1), (x2, y2) = pt, qt
        if x1 == x2:
            if norm(y1 + y2 + a1 * x2 + a3) == 0:
                return None
            lam = norm((3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * inv(2 * y1 + a1 * x1 + a3))
        else:
            lam = norm((y2 - y1) * inv(x2 - x1))
        x3 = norm(lam * lam + a1 * lam - a2 - x1 - x2)
        return (x3, norm(-(lam + a1) * x3 - (y1 - lam * x1) - a3))

    def mult(n, pt):
        if n < 0:
            return mult(-n, neg(pt))
        acc = None
        while n:
            if n & 1:
                acc = add(acc, pt)
            pt = add(pt, pt)
            n >>= 1
        return acc

    return add, neg, mult


def reduce_point(pt, p):
    if pt is None or pt[0].denominator % p == 0:
        return None
    return tuple(c.numerator * pow(c.denominator, -1, p) % p for c in pt)


def det_frac(rows):
    m = [[Fraction(v) for v in r] for r in rows]
    n, d = len(m), Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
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


def fs_row(pt, n):
    """Monic monomial basis of L(n O): pole orders 0, 2, 3, ..., n."""
    x, y = pt
    return [1] + [x ** (k // 2) if k % 2 == 0 else x ** ((k - 3) // 2) * y for k in range(2, n + 1)]


def den_of(pt):
    d = math.isqrt(pt[0].denominator)
    require(d * d == pt[0].denominator, "x-denominator is a square")
    return d


E0, E11 = (0, 0, 0, -2, 0), (0, -1, 1, -10, -20)


def stage_rankloss():
    res = {}
    mpmath.mp.dps = 30
    M = mpmath
    add, neg, mult = ec_ops(E0)
    F = Fraction
    P, T = (F(-1), F(1)), (F(0), F(0))
    on0 = lambda pt: pt[1] ** 2 == pt[0] ** 3 - 2 * pt[0]
    mults = {n: mult(n, P) for n in range(1, 13)}
    require(all(on0(q) for q in mults.values()) and add(T, T) is None, "multiples of P on E0, T has order two")
    require(mults[2] == (F(9, 4), F(-21, 8)) and mults[3][0] == F(-1, 169) and mults[4][0] == F(12769, 7056), "2P, 3P, 4P")
    a1p, a2p, a3p, a4p = P, add(P, T), mults[2], neg(add(mults[3], T))
    require(a2p == (F(2), F(2)) and a4p == (F(338), F(-6214)), "the four evaluation points of Wave 10 Test C")

    # (a) Frobenius-Stickelberger at the complex place: |det| = |sigma(sum) prod sigma(z_i - z_j)| / prod |sigma(z_i)|^N
    ej = wp_coeffs(30)
    om1 = M.sqrt(M.gamma(M.mpf(1) / 4) ** 4 / (8 * M.sqrt(2) * M.pi))
    eta1, qn = M.pi / om1, M.exp(-2 * M.pi)

    def sigma(z):
        val = om1 / M.pi * M.exp(eta1 * z * z / (2 * om1)) * M.sin(M.pi * z / om1)
        for n in range(1, 12):
            val *= (1 - 2 * qn ** n * M.cos(2 * M.pi * z / om1) + qn ** (2 * n)) / (1 - qn ** n) ** 2
        return val

    z0 = M.mpc("0.11", "0.07")
    require(abs(sigma(z0) - (z0 - z0 ** 5 / 30 - z0 ** 9 / 2520)) < M.mpf("1e-16"), "sigma = z - z^5/30 - z^9/2520 - ...")
    wpx = lambda z: (1 + sum(M.mpf(ej[j].numerator) / ej[j].denominator * z ** (4 * j) for j in range(1, 31))) / z ** 2
    wpy = lambda z: (1 - sum((2 * j - 1) * M.mpf(ej[j].numerator) / ej[j].denominator * z ** (4 * j) for j in range(1, 31))) / z ** 3
    zs = [M.mpc("0.61", "0.23"), M.mpc("-0.35", "0.52"), M.mpc("0.18", "-0.74"), M.mpc("-0.66", "-0.31"), M.mpc("0.83", "0.05")]
    require(all(abs(wpy(z) ** 2 - wpx(z) ** 3 + 2 * wpx(z)) < M.mpf("1e-18") * abs(wpy(z)) ** 2 for z in zs), "uniformization of E0")
    fs_err = 0
    for n in (2, 3, 4, 5):
        pts = zs[:n]
        rows = []
        for z in pts:
            x, y = wpx(z), wpy(z)
            rows.append([1] + [x ** (k // 2) if k % 2 == 0 else x ** ((k - 3) // 2) * y for k in range(2, n + 1)])
        lhs = abs(M.det(M.matrix(rows)))
        rhs = abs(sigma(sum(pts)))
        for i in range(n):
            rhs /= abs(sigma(pts[i])) ** n
            for j in range(i + 1, n):
                rhs *= abs(sigma(pts[i] - pts[j]))
        fs_err = max(fs_err, abs(lhs / rhs - 1))
    require(fs_err < M.mpf("1e-18"), "Frobenius-Stickelberger with the monic basis has constant one")

    # (b) exact valuations at every odd prime: D = prod d_i^N det = +- 2^e d_S prod d_(P_i - P_j)
    pool = [mults[1], mults[2], mults[3], mults[4], mults[5], add(P, T), add(mults[2], T), add(mults[3], T)]
    checked = 0
    for n in (3, 4):
        for tup in itertools.combinations(pool, n):
            s = None
            for q in tup:
                s = add(s, q)
            require(s is not None, "sum is not the origin")
            det = det_frac([fs_row(q, n) for q in tup])
            dcl = det
            for q in tup:
                dcl *= den_of(q) ** n
            require(dcl.denominator == 1 and dcl != 0, "cleared determinant is a nonzero integer")
            want = den_of(s)
            for q1, q2 in itertools.combinations(tup, 2):
                want *= den_of(add(q1, neg(q2)))
            require(odd_part(dcl.numerator) == odd_part(want), "odd part of the cleared determinant")
            checked += 1
    require(checked == 56 + 70, "all triples and quadruples")

    # (c) the height budget: log d_(nP) = n^2 h(P) - lambda_infty - lambda_2, a bounded defect
    q = P
    for _ in range(7):
        q = add(q, q)
    hx = lambda pt: M.log(max(abs(pt[0].numerator), pt[0].denominator))
    hhat = hx(add(q, q)) / (2 * 4 ** 8)
    require(abs(hhat - hx(q) / (2 * 4 ** 7)) < M.mpf("2e-4") and abs(hhat - M.mpf("0.30435")) < M.mpf("1e-4"), "canonical height by doubling")
    dn = {n: den_of(mults[n]) for n in mults}
    defect = {n: float(M.log(dn[n]) - n * n * hhat) for n in dn}
    require(all(dn[m] % dn[n] == 0 for n in dn for m in dn if m % n == 0), "divisibility sequence")
    require(max(defect.values()) < 9.9 and min(defect.values()) > -9.9, f"defect of the budget is bounded: {defect}")
    c_e0 = float(M.log(1728) / 8 + M.log(512) / 12 + M.mpf("0.973"))
    require(abs(c_e0 - 2.4247) < 1e-3 and all(float(M.log(dn[n])) <= n * n * float(hhat) + c_e0 for n in dn), "log d_S <= h(S) + c_E on the multiples")
    # truncation: the radical already carries the height (elliptic divisibility law)
    trunc, apparition = {}, {}
    for n in range(1, 13):
        fac = sp.factorint(odd_part(dn[n]))
        full = sum(e * math.log(p) for p, e in fac.items())
        rad = sum(math.log(p) for p in fac)
        for p, e in fac.items():
            r = apparition.setdefault(int(p), n)
            require(n % r == 0 and e == vp_int(dn[r], p) + vp_int(n // r, p), "valuation law of the divisibility sequence")
        trunc[n] = (full, rad)
        require(full - rad <= math.log(n) + 1e-9, "truncation defect is at most log n")
    wieferich = {p: (r, vp_int(dn[r], p)) for p, r in apparition.items() if vp_int(dn[r], p) > 1}
    require(wieferich == {5: (5, 2)}, f"elliptic Wieferich events among the first twelve multiples: {wieferich}")
    e_full = {n: trunc[n][0] / (n * n * float(hhat)) for n in trunc}
    e_rad = {n: trunc[n][1] / (n * n * float(hhat)) for n in trunc}
    require(0.90 < e_rad[12] <= e_full[12] < 1.01, f"exponents at n = 12: {e_rad[12]} {e_full[12]}")

    # (d) a rank drop that is not an endomorphism identity: (2,2), (9/4,-21/8), (338,-6214) are collinear
    require(add(add(a2p, a3p), a4p) is None, "A2 + A3 + A4 = O in E0(Q)")
    cleared = [[1, 2, 2], [8, 18, -21], [1, 338, -6214]]
    perm_bound = sum(abs(cleared[0][s[0]] * cleared[1][s[1]] * cleared[2][s[2]]) for s in itertools.permutations(range(3)))
    local_primes = [3, 5, 7, 11, 13, 17, 19]
    modulus = math.prod(local_primes)
    for p in local_primes:
        addp, _, _ = ec_ops(E0, p)
        require(addp(addp(reduce_point(a2p, p), reduce_point(a3p, p)), reduce_point(a4p, p)) is None, "local sum is the origin")
    require(perm_bound == 223860 and modulus == 4849845 and modulus > perm_bound, "divisibility exceeds size: the determinant vanishes")
    require(det_frac(cleared) == 0 and det_frac([r[:2] for r in cleared[:2]]) != 0, "rank two exactly")
    flipped = [[1, 2, 2], [8, 18, -21], [1, 338, 6214]]
    s_flip = add(add(a2p, a3p), neg(a4p))
    want = den_of(s_flip) * den_of(add(a2p, neg(a3p))) * den_of(add(a2p, a4p)) * den_of(add(a3p, a4p))
    require(det_frac(flipped) != 0 and odd_part(int(det_frac(flipped))) == odd_part(want), "the flipped triple has full rank and exact valuations")
    margin = math.log(modulus / perm_bound)

    # (e) relation lattice of A1..A4 from local data alone
    pts4 = [a1p, a2p, a3p, a4p]
    box = [v for v in itertools.product(range(-2, 3), repeat=4) if any(v)]
    truth = {v for v in box if v[0] + v[1] + 2 * v[2] - 3 * v[3] == 0 and (v[1] - v[3]) % 2 == 0}
    for v in box:
        s = None
        for c, q in zip(v, pts4):
            s = add(s, mult(c, q))
        require((s is None) == (v in truth), "relations over Q")
    alive, history, theta = set(box), [], 0.0
    odd_primes = [p for p in primes_upto(79) if p > 2]
    for p in odd_primes:
        addp, _, multp = ec_ops(E0, p)
        red = [reduce_point(q, p) for q in pts4]
        tab = [{c: multp(c, r) for c in range(-2, 3)} for r in red]
        alive = {v for v in alive if addp(addp(tab[0][v[0]], tab[1][v[1]]), addp(tab[2][v[2]], tab[3][v[3]])) is None}
        theta += math.log(p)
        history.append(len(alive))
    require(alive == truth and len(truth) == 24 and history[:3] == [156, 24, 24], f"local relations equal global relations: {len(alive)} {len(truth)} {history}")
    need = 14 ** 2 * float(hhat) + c_e0
    require(theta > need, f"divisibility {theta} exceeds the height budget {need}")
    first_exact = next(i for i, c in enumerate(history) if c == len(truth)) + 1

    # (f) torsion on 11a1: P = (5,5) has order five and P, 2P, 3P, 4P lie on a conic
    add11, _, mult11 = ec_ops(E11)
    p5 = (F(5), F(5))
    orbit = [mult11(k, p5) for k in range(1, 5)]
    require(mult11(5, p5) is None and sorted(pt[0] for pt in orbit) == [5, 5, 16, 16], "torsion subgroup of 11a1")
    require(det_frac([fs_row(pt, 4) for pt in orbit]) == 0 and det_frac([fs_row(pt, 3) for pt in orbit[:3]]) != 0, "rank three of four")
    t11 = [p for p in primes_upto(150) if p != 11]
    for p in t11:
        _, _, multp = ec_ops(E11, p)
        require(multp(5, reduce_point(p5, p)) is None, "5P = O modulo p")
    hj, hd = math.log(122023936), math.log(161051)
    need11 = 25 * (0.5 * math.log(5) + hj / 12 + hd / 12 + 1.07) + hj / 8 + hd / 12 + 0.973
    theta11 = sum(math.log(p) for p in t11)
    require(theta11 > need11, f"torsion certificate: {theta11} > {need11}")

    # (g) genus two, 277.a.277.1 : y^2 + (x^3 + x^2 + x + 1) y = -x^2 - x
    jac, g2_slopes = {}, {}
    for p in (3, 5, 7, 11, 13):
        nonres = next(d for d in range(2, p) if pow(d, (p - 1) // 2, p) == p - 1)
        mul2 = lambda u, v: ((u[0] * v[0] + nonres * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

        def pow2(u, e):
            acc = (1, 0)
            while e:
                if e & 1:
                    acc = mul2(acc, u)
                u = mul2(u, u)
                e >>= 1
            return acc

        def count(elements, chi):
            total = 2  # two points at infinity
            for x in elements:
                x2 = mul2(x, x)
                x3 = mul2(x2, x)
                h = ((x3[0] + x2[0] + x[0] + 1) % p, (x3[1] + x2[1] + x[1]) % p)
                h2 = mul2(h, h)
                disc = ((h2[0] - 4 * (x2[0] + x[0])) % p, (h2[1] - 4 * (x2[1] + x[1])) % p)
                total += 1 + chi(disc)
            return total

        chi1 = lambda z: 0 if z[0] == 0 else (1 if pow(z[0], (p - 1) // 2, p) == 1 else -1)
        chi2 = lambda z: 0 if z == (0, 0) else (1 if pow2(z, (p * p - 1) // 2) == (1, 0) else -1)
        n1 = count([(a, 0) for a in range(p)], chi1)
        n2 = count([(a, b) for a in range(p) for b in range(p)], chi2)
        jac[p] = (n1 * n1 + n2) // 2 - p
        c1 = n1 - p - 1
        c2 = (n2 - p * p - 1 + c1 * c1) // 2
        require(1 + c1 + c2 + p * c1 + p * p == jac[p], "L-polynomial at T = 1")
        g2_slopes[p] = [str(v) for v in newton_slopes([p * p, p * c1, c2, c1, 1], p)]
    require(math.gcd(*jac.values()) == 15 and jac[3] == 15, f"gcd of #J(F_p) is 15: {jac}")
    require(all(v == ["0", "0", "1", "1"] for v in g2_slopes.values()), f"the Jacobian is ordinary at 3, 5, 7, 11, 13: {g2_slopes}")

    # (h) carrying: an index m buys at most h(P) m^2 + c_E of divisibility in rank one
    carry, m_t, theta_t = [], 1, 0.0
    for p in (3, 5, 7, 11):
        addp, _, multp = ec_ops(E0, p)
        rp = reduce_point(P, p)
        order = next(k for k in range(1, 2 * p + 3) if multp(k, rp) is None)
        m_t = math.lcm(m_t, order)
        theta_t += math.log(p)
        d_m = den_of(mult(m_t, P))
        require(all(d_m % q == 0 for q in (3, 5, 7, 11) if q <= p), "the carried point is divisible by every prime of T")
        require(theta_t <= math.log(d_m) <= m_t * m_t * float(hhat) - 0.17, "divisibility <= log d <= m^2 h(P) - 0.17")
        carry.append([p, order, m_t, round(theta_t, 4), round(2 * math.log(m_t), 4), round(m_t * m_t * float(hhat), 4)])
    require([c[1:3] for c in carry] == [[4, 4], [5, 20], [4, 20], [12, 60]], f"orders and indices: {carry}")
    res.update(
        fs_identity_relative_error=float(fs_err),
        valuation_identity_cases=checked,
        canonical_height_P=float(hhat),
        budget_defect_range=[min(defect.values()), max(defect.values())],
        silverman_constant_e0=c_e0,
        exponent_full=[round(e_full[n], 6) for n in range(1, 13)],
        exponent_radical=[round(e_rad[n], 6) for n in range(1, 13)],
        truncation_defect=[round(trunc[n][0] - trunc[n][1], 6) for n in range(1, 13)],
        collinear_margin=margin,
        collinear_bound=perm_bound,
        collinear_modulus=modulus,
        relation_box_true=len(truth),
        relation_history=history,
        relation_first_exact_prime_count=first_exact,
        relation_theta=theta,
        relation_height_budget=need,
        torsion_11a1_theta=theta11,
        torsion_11a1_budget=need11,
        genus2_jacobian_orders={str(p): v for p, v in jac.items()},
        genus2_newton_slopes={str(p): v for p, v in g2_slopes.items()},
        carrying_table=carry,
        wieferich_events={str(p): list(v) for p, v in wieferich.items()},
    )
    return res


# --------------------------------------------------------------------------
# Stage hybrid: fingerprints of the candidate definition and the predictions
# --------------------------------------------------------------------------
def rho_bmy(g, s):
    return 3 * s if 3 * s <= g - 1 else 2 * g - 2 - Fraction((g - 1) ** 2) / (3 * s)


def stage_hybrid():
    res = {}
    mpmath.mp.dps = 30
    M = mpmath
    # (1) the coefficientwise unit ball is a ring at finite places and only a module at infinite places
    central = [math.comb(n, n // 2) for n in range(1, 41)]
    require(central[0] == 1 and all(c > 1 for c in central[1:]), "(1 + X)^n leaves the unit ball at infinity for n >= 2")
    rate = central[39] ** (1 / 40)
    require(1.89 < rate < 2 and 4 ** 20 / 41 < central[39] < 4 ** 20, "growth rate two of the coefficients of (1 + X)^n")
    content = lambda c: math.gcd(*c)
    polmul = lambda a, b: [sum(a[i] * b[k - i] for i in range(len(a)) if 0 <= k - i < len(b)) for k in range(len(a) + len(b) - 1)]
    seed = 12345
    for _ in range(40):
        pols = []
        for _ in range(2):
            c = []
            for _ in range(5):
                seed = (seed * 1103515245 + 12345) % (1 << 31)
                c.append(seed % 61 - 30)
            pols.append(c if any(c) else [1, 0, 0, 0, 0])
        require(content(polmul(*pols)) == content(pols[0]) * content(pols[1]), "Gauss lemma: the unit ball is multiplicative at every prime")
    # (2) the window [2g, 4g]: minimal generators [2g, 4g - 1] and the first product 4g
    for g in range(1, 9):
        gens = list(range(2 * g, 4 * g))
        reach = {0}
        for _ in range(4):
            reach |= {a + b for a in reach for b in gens if a + b <= 12 * g}
        require(all(k in reach for k in range(2 * g, 12 * g + 1)) and not any(k in reach for k in range(1, 2 * g)), "window generates every order from 2g")
        sums = {a + b for a in gens for b in gens}
        require(min(sums) == 4 * g and all(k not in sums for k in gens), "every generator is needed; 4g is the first product")
    # (3) BMY: rho is the envelope over the ramification index e of (2g - 2)(1 - 1/e) + 3 s / e^2
    for g in range(2, 8):
        for s in (Fraction(k, 6) for k in range(1, 40)):
            r = rho_bmy(g, s)
            phi = lambda e: (2 * g - 2) * (1 - Fraction(1) / e) + 3 * s / (e * e)
            require(all(phi(Fraction(e, 4)) >= r for e in range(4, 200)), "rho is a lower envelope")
            estar = 3 * s / (g - 1)
            require(phi(max(estar, Fraction(1))) == r, "rho is attained at e = max(1, 3s/(g-1))")
            require(r <= min(2 * g - 2, 3 * s), "rho <= min(2g - 2, 3s)")
    lam1, delta, omega2 = sp.symbols("lambda1 delta omega2")
    sol = sp.solve([12 * lam1 - omega2 - delta], [lam1], dict=True)[0]
    require(sp.simplify((13 * lam1 - delta - lam1).subs(sol) - omega2) == 0, "kappa = lambda2 - lambda1 = omega^2 (Mumford and Noether)")
    # (4) constants of the relative abc statement
    n_abc = math.factorial(4) ** 160 * 9
    require(math.factorial(4) == 24 and len(str(n_abc)) == 222, "N(r = 1, n = 1) = 24^160 * 9 has 222 digits")
    require(16000 == 100 * 160 and 160 == 2 ** 5 * 5, "exponents 160 and 16000")
    # (5) discs against forms on E0, and the numerical thresholds of the predictions
    log2 = M.log(2)
    h_of = lambda mval: -M.log(mval) / 4 - 3 * log2 / 4
    area = M.gamma(M.mpf(1) / 4) ** 4 / (8 * M.sqrt(2) * M.pi)
    h_fal = -M.log(area) / 2 - 3 * log2 / 4
    h_lo, h_hi = h_of(M.mpf(165) / 32), h_of(M.mpf(6751) / 2500)
    gap_lo, gap_hi = h_lo - h_fal, h_hi - h_fal
    require(M.mpf("0.3806") < gap_lo < M.mpf("0.3807") and M.mpf("0.5423") < gap_hi < M.mpf("0.5424"), "disc height minus Faltings height")
    require(h_hi < -M.mpf(19) / 25 and -M.mpf(93) / 100 < h_lo, "Lean targets HeightLe 1 A (-19/25) and not HeightLe 1 A (-93/100)")
    m_771 = M.exp(4 * (M.mpf(771) / 1000 - 3 * log2 / 4))
    require(M.mpf("2.7300") < m_771 < M.mpf("2.7310") and m_771 > M.mpf("2.7190"), "prediction: not HeightLe 1 A (-771/1000)")
    require(h_of(M.mpf("2.7190")) > -M.mpf("0.76994") and h_of(M.mpf(6751) / 2500) < -M.mpf("0.76820"), "predicted window for the disc height")
    require(Fraction(495, 529) < Fraction(94, 100), "the order-four witness removes six per cent of the ceiling")
    # (6) a CM leg: the regularized supersingular gain of E0 is its Faltings height plus an elementary constant
    pr = primes_upto(200000)
    lprime = -M.nsum(lambda k: (-1) ** int(k) * M.log(2 * k + 1) / (2 * k + 1), [0, M.inf], method="alternating")
    lratio = M.euler + 2 * log2 + 3 * M.log(M.pi) - 4 * M.log(M.gamma(M.mpf(1) / 4))
    require(abs(lprime / (M.pi / 4) - lratio) < M.mpf("1e-20"), "L'/L(1, chi_4) in closed form")
    require(abs(lratio / 2 - h_fal - M.euler / 2 - M.log(M.pi)) < M.mpf("1e-25"), "(1/2) L'/L(1, chi_4) = h_Fal(E0) + gamma/2 + log pi")
    e1 = -float(M.euler) - sum(math.log(q) / (q * (q - 1)) for q in pr)
    p2 = sum(math.log(q) / (q * (q + 1)) for q in pr if q % 4 == 3) + sum(math.log(q) / (q * (q - 1)) for q in pr if q % 4 == 1)
    p3 = sum(math.log(q) / (q * (q * q - 1)) for q in pr if q % 4 == 3)
    c0 = 0.5 * (e1 - 0.5 * math.log(2) + float(lratio) + p2) + p3
    kappa0 = c0 - float(h_fal)
    offsets = {}
    acc = 0.0
    marks = [20000, 50000, 100000, 200000]
    for idx, q in enumerate(pr):
        if q % 4 == 3:
            acc += gain2(q)
        nxt = pr[idx + 1] if idx + 1 < len(pr) else 200001
        for mk in marks:
            if q <= mk < nxt:
                offsets[mk] = acc - 0.5 * math.log(mk)
    require(all(abs(offsets[mk] - c0) < 0.002 for mk in marks) and abs(offsets[200000] - c0) < 5e-4, f"regularized CM gain against the closed form: {offsets} {c0}")
    require(abs(c0 + 0.51238) < 1e-4 and abs(kappa0 - 0.79816) < 1e-4, f"constants of the CM leg: {c0} {kappa0}")
    res.update(
        cm_leg_constant=c0,
        cm_leg_constant_minus_faltings=kappa0,
        cm_leg_offsets={str(mk): offsets[mk] for mk in marks},
        central_binomial_rate=rate,
        abc_exponent_digits=len(str(n_abc)),
        disc_minus_faltings=[float(gap_lo), float(gap_hi)],
        prediction_mu4_window=[float(Fraction(6751, 2500)), 2.7190],
        prediction_real_mu4_ceiling=2.66,
        prediction_height_window=[float(h_of(M.mpf("2.7190"))), float(h_hi)],
        prediction_lean_refutation_threshold_mu4=float(m_771),
        prediction_gain_ceiling_11a1=0.83,
        prediction_two_leg_offset_window=[-0.96, -0.90],
    )
    return res


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("t1", stage_t1),
    ("legs", stage_legs),
    ("rankloss", stage_rankloss),
    ("hybrid", stage_hybrid),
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
        done[name] = {"result": json.loads(json.dumps(result)), "time": dt}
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
        _, s1 = run(["--stage", "hybrid", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["hybrid"], "second run must reuse exactly the saved stage")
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
