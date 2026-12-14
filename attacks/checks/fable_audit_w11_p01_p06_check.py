#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 11 5.6 Pro swarm, batch A (W11-P01 to W11-P06).

Companion to attacks/wave-11/fable_audit_w11_p01_p06_swarm.md.
Standalone, exact where possible, resumable, well under 20 s in total.

    uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w11_p01_p06_check.py
    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w11_p01_p06_check.py --stage all
    ... --stage p02 --checkpoint CKPT.json           (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume  (reuse saved stages)
    ... --selftest     (checkpoint/resume round trip in a TemporaryDirectory)
    ... --archive SOURCE_TAR                         (also check the archive digest)

Stages
  custody   SHA-256 of the six audited responses and their prompts when present, and of
            the source archive when --archive is given; literal anchors of the audited claims
  p01       genus one: independent re-certification of the E0 chart mu^4 = 13473/5000 (exact
            through order 120, duplication tail), c4' (529) and c6' (21671, sharpened to
            16487), the equianharmonic order-six supremum mu^6 = 7/2, the 11a1 control
  p02       genus two: 277.a marked at the Weierstrass point and y^2 = x^5 - 1 (charts,
            HeightLe values, masses, FormsLe thresholds, reductions)
  p03       constant towers: bit lengths, the arrows behind 160 = 2 * 80, the archimedean
            pole-window counterexample
  p04       grh-compact carrying sweep: residue table, extremal row, dyadic overheads
  p05       Spec Z candidate matrix: the controls behind the five rows and Test C
  p06       dimension two: E0 x E0 and its Kummer surface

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

SCRIPT_NAME = "fable_audit_w11_p01_p06_check.py"
CONFIG = {"archive": None}


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)



# --------------------------------------------------------------------------
# Shared helpers
# --------------------------------------------------------------------------
def smul(a, b, n):
    """Truncated product of two power series given as coefficient lists."""
    out = [0] * (n + 1)
    for i, x in enumerate(a[: n + 1]):
        if x:
            for j, y in enumerate(b[: n + 1 - i]):
                if y:
                    out[i + j] += x * y
    return out


def sadd(n, *terms):
    """Sum of coef * t^shift * series, truncated at order n."""
    out = [0] * (n + 1)
    for coef, shift, ser in terms:
        for i, x in enumerate(ser):
            if i + shift <= n:
                out[i + shift] += coef * x
    return out


def sinv(a, n):
    """Inverse of a power series with unit constant term (exact division by a[0])."""
    require(a[0] in (1, -1), "series inverse needs a unit constant term")
    out = [0] * (n + 1)
    out[0] = a[0]
    for k in range(1, n + 1):
        out[k] = -a[0] * sum(a[i] * out[k - i] for i in range(1, min(k, len(a) - 1) + 1))
    return out


def ssqrt(a, n):
    """Square root with constant term 1 of a Fraction series with a[0] = 1."""
    out = [Fraction(0)] * (n + 1)
    out[0] = Fraction(1)
    for k in range(1, n + 1):
        ak = a[k] if k < len(a) else 0
        out[k] = (ak - sum(out[i] * out[k - i] for i in range(1, k))) / 2
    return out


def pmod_mul(a, b, mod_poly, p):
    """Product of two polynomials (low degree first) modulo a monic polynomial and a prime."""
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    deg = len(mod_poly) - 1
    for i in range(len(out) - 1, deg - 1, -1):
        lead = out[i]
        if lead:
            for j in range(deg + 1):
                out[i - deg + j] = (out[i - deg + j] - lead * mod_poly[j]) % p
    out = out[:deg] + [0] * max(0, deg - len(out))
    return out[:deg]


def pmod_pow(base, e, mod_poly, p):
    result = [1] + [0] * (len(mod_poly) - 2)
    while e:
        if e & 1:
            result = pmod_mul(result, base, mod_poly, p)
        base = pmod_mul(base, base, mod_poly, p)
        e >>= 1
    return result


def pdivmod(num, den, p):
    """Quotient and remainder of polynomials (low degree first) modulo p, den monic."""
    num = [v % p for v in num]
    dd = len(den) - 1
    quo = [0] * max(1, len(num) - dd)
    for i in range(len(num) - 1, dd - 1, -1):
        lead = num[i]
        quo[i - dd] = lead
        if lead:
            for j in range(dd + 1):
                num[i - dd + j] = (num[i - dd + j] - lead * den[j]) % p
    return quo, num[:dd]


def catalan(r):
    return math.comb(2 * r, r) // (r + 1)


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


# --------------------------------------------------------------------------
# Stage custody
# --------------------------------------------------------------------------
ARCHIVE_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
OUT_DIR = "attacks/wave-11/private-response-archive"
PROMPT_DIR = "attacks/wave-11/private-prompt-archive"
AUDITED = {
    "p01": ("prompt_w11_p01_response.md", 22631, "8240b16682df13999f484e16c1cf4e52541fa09fdcb8e10e44cd8d82c04663b6",
            "prompt_w11_p01_56pro_genus1_isdisc_landscape_t1.md", "50dba101d5a9eca59efadf2e78a2dbc3d03fd7114909db307c871a8cf4a9d28c"),
    "p02": ("prompt_w11_p02_response.md", 24831, "7cf4130e6263ae095098adae53675c44aca751c4ad0bb742b7f844fa7149a50a",
            "prompt_w11_p02_56pro_genus2_isdisc_formsle_277a.md", "aa258e8c7aabd2483228aa12c860181810916da507cd66c8a90d2894954cc696"),
    "p03": ("prompt_w11_p03_response.md", 27612, "431da4e4cf6738be4ec9c150ebde21595271ba0e0e8b632048f0941620ca223e",
            "prompt_w11_p03_56pro_archive_constants_r3_160_forensics.md", "9aa82d5e1556e3a6ca7b8721c22b21f0c36e94ad0b935d25ed9f9fe890d26b6f"),
    "p04": ("prompt_w11_p04_response.md", 37292, "c5cfa8bd503b1793946421aa5882e2ead948fe2bb84b15e8618274981d87ece9",
            "prompt_w11_p04_56pro_grh_compact_carrying_sweep.md", "1d9c39616cee30faafb562cd54877082ab734de6e7f63832de283597cd56e59c"),
    "p05": ("prompt_w11_p05_response.md", 32123, "f836e64a60adcbe21e786dc362c59165bf304e4cecb7a8a391cc8fd1bf6f0f01",
            "prompt_w11_p05_56pro_scholze_spez_5candidates_matrix.md", "d13d27ca68f25ebc89eced0fb261453f2c3f9f2bced174be8003cdb13fb5de23"),
    "p06": ("prompt_w11_p06_response.md", 28260, "63842d95a9437d00f3dee1f10dd1c58cd16f43ffc9b8e7d5a9081a89a51f4b31",
            "prompt_w11_p06_56pro_dim2_isdisc_kummer_and_e0xE0.md", "425d076fba69c03ab2c06f8bdf78a444db05512d2cff0cf938a6c1fce94fa152"),
}
# Literal anchors: each audited number below occurs verbatim in the response it is attributed to.
ANCHORS = {
    "p01": ["13473", "21671", "\\frac72", "\\frac3{16}", "616000", "0.999905042007994"],
    "p02": ["0.735630431", "1572859", "2099977", "21818785613099409", "\\frac{9421}{2401}", "[10, 10, 20, 20]", "\\frac{73}{100}"],
    "p03": ["3115561", "-\\frac65", "is_square(H159)=False", "C_bit_length=2050", "C_bit_length=75519", "2187/2"],
    "p04": ["47\u00b3\u2076", "1,089", "2,209", "# **121**", "# **37**", "1,47,47"],
    "p05": ["-161051", "(1,11,11,1331)", "1760557681", "20\n>\n16"],
    "p06": ["131071", "4523", "-147", "390625", "32^{-m}", "(17,-65,3)"],
}


def stage_custody():
    root = Path(__file__).resolve().parents[2]
    res = {"responses": {}, "prompts": {}, "anchors": {}}
    for key, (resp, size, resp_sha, prompt, prompt_sha) in AUDITED.items():
        path = root / OUT_DIR / resp
        if path.is_file():
            data = path.read_bytes()
            require(len(data) == size and hashlib.sha256(data).hexdigest() == resp_sha, f"response {key}: bytes differ from the audited ones")
            text = data.decode("utf-8")
            missing = [a for a in ANCHORS[key] if a not in text]
            require(not missing, f"response {key}: anchors not found: {missing}")
            res["responses"][key] = "match"
            res["anchors"][key] = len(ANCHORS[key])
        else:
            res["responses"][key] = "absent"
        path = root / PROMPT_DIR / prompt
        if path.is_file():
            require(hashlib.sha256(path.read_bytes()).hexdigest() == prompt_sha, f"prompt {key}: bytes differ from the audited ones")
            res["prompts"][key] = "match"
        else:
            res["prompts"][key] = "absent"
    arch = CONFIG.get("archive")
    if arch is not None:
        require(Path(arch).is_file(), "the archive given with --archive does not exist")
        digest = hashlib.sha256()
        with open(arch, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                digest.update(chunk)
        require(digest.hexdigest() == ARCHIVE_SHA256, "the archive digest differs")
        res["archive"] = "match"
    else:
        res["archive"] = "not supplied"
    return res


# --------------------------------------------------------------------------
# Stage p01: genus-one IsDisc landscape (E0, 11a1, equianharmonic)
# --------------------------------------------------------------------------
def wp_coeffs(nj):
    """e_j with z^2 wp(z) = 1 + sum_j e_j z^(4j) for g2 = 8, g3 = 0 (E0 : y^2 = x^3 - 2x)."""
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

P01_D = 10 ** 8
P01_LAM = Fraction(13473, 5000)
P01_U = [(-689223, -14470868), (-11515946, 12217392), (8244578, 3758844), (-4453870, -1213413),
         (-4516771, 3656930), (4881446, -1296302), (14546517, 2253306), (2166735, -3790743),
         (147130, -1010200), (463500, -2466255)]
P01_AL = [(94452468, 5201148), (-93619892, 73205300), (-75070842, -91240726)]
OUR_M = Fraction(6751, 2500)  # pinned baseline, degree-20 chart over 10^-6 Z[i]


def e0_prefix(un, alphas, m_cert, dd, kc, ej):
    """Exact numerators of A = s^2 U, B = s^3 V and of the three witnesses through order kc.

    z = mu s / u(s), mu^4 = m_cert, u = 1 + sum_k (un[k-1][0] + i un[k-1][1]) / dd * s^k.
    A = u^2 + sum_j e_j M^j s^(4j) u^(2-4j), B = u^3 - sum_j (2j-1) e_j M^j s^(4j) u^(3-4j).
    The coefficient of s^k is an integer over dd^k * lam (A, B) or dd^k * lam^2 (A^2).
    Returns the squared moduli of the coefficients of A, B + alpha s A, A^2 + beta s B + gamma s^2 A.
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
    sq = {2: [], 3: [], 4: []}
    for k in range(kc + 1):
        b1 = dd ** k * lam
        b2 = b1 * lam
        sq[2].append(Fraction(xr[k] ** 2 + xi[k] ** 2, b1 * b1))
        fr, fi = yr[k], yi[k]
        if k >= 1:
            fr += pa * xr[k - 1] - qa * xi[k - 1]
            fi += pa * xi[k - 1] + qa * xr[k - 1]
        sq[3].append(Fraction(fr * fr + fi * fi, b1 * b1))
        fr, fi = wr[k], wi[k]
        if k >= 1:
            fr += lam * (p1 * yr[k - 1] - q1 * yi[k - 1])
            fi += lam * (p1 * yi[k - 1] + q1 * yr[k - 1])
        if k >= 2:
            fr += dd * lam * (p2 * xr[k - 2] - q2 * xi[k - 2])
            fi += dd * lam * (p2 * xi[k - 2] + q2 * xr[k - 2])
        sq[4].append(Fraction(fr * fr + fi * fi, b2 * b2))
    head = 8
    a_head = [(Fraction(xr[k], dd ** k * lam), Fraction(xi[k], dd ** k * lam)) for k in range(head)]
    b_head = [(Fraction(yr[k], dd ** k * lam), Fraction(yi[k], dd ** k * lam)) for k in range(head)]
    return sq, a_head, b_head


def e0_tail(un, alphas, m_cert, dd, kc, rc, ej, narc=4000, nterm=30):
    """Cauchy bound for every coefficient of order > kc, by duplication on the circle |s| = rc.

    With xi = M s^4 / (16 u^4) = (z/2)^4, Q(xi) = 1 + sum e_j xi^j and T(xi) = 1 - sum (2j-1) e_j xi^j
    one has T^2 = Q (Q^2 - 2 xi) and
        A = u^2 (Q^2 + 2 xi)^2 / T^2,   B = u^3 (Q^2 + 2 xi)(Q^4 - 12 Q^2 xi + 4 xi^2) / T^3.
    Q and T converge for |xi| < 22 by the majorant e_j <= (39/10)(4j-1)/22^j, so the only poles of
    A, B are zeros of T(xi(s)); their number in the disc is the winding number of T(xi(s)).
    IEEE doubles with explicit outward margins (not interval arithmetic); the margins exceed the
    rounding errors by several orders of magnitude.
    """
    rf = float(rc)
    n_u = len(un)
    uf = [1.0 + 0j] + [complex(a, b) / dd for a, b in un]
    lip = (1 + 1e-9) * sum(k * abs(uf[k]) * rf ** (k - 1) for k in range(1, n_u + 1))
    ds = rf * math.pi / narc + 1e-9  # half an arc, including the float error of the centre
    mf = float(m_cert) * (1 + 1e-12)
    ejf = [float(e) for e in ej[: nterm + 1]]
    # Terms beyond nterm of Q, T and of the majorants of Q', T' on |xi| <= 5/2 (majorant lemma).
    require(nterm == 30 and 1.2 * 31 * 61 * 123 * float(B_MAJ) * (2.5 / 22) ** 30 < 1e-18, "E0 tail: omitted terms are negligible")
    mean_a = mean_b = mean_aa = 0.0
    lo_min, xi_max, t_min = 9e9, 0.0, 9e9
    t_samples, t_eps = [], []
    for i in range(narc):
        sv = cmath.rect(rf, 2 * math.pi * (i + 0.5) / narc)
        uu = 0j
        for c in reversed(uf):
            uu = uu * sv + c
        eps_u = lip * ds + 1e-12
        lo, hi = abs(uu) - eps_u, abs(uu) + eps_u
        require(lo > 0.25, "E0 tail: u is too small on the circle")
        xi = mf * sv ** 4 / (16 * uu ** 4)
        dxi = (1 + 1e-9) * (mf / 4) * (rf ** 3 * hi + rf ** 4 * lip) / lo ** 5  # sup |xi'| on the arc
        eps_xi = dxi * ds + 1e-12
        xih = abs(xi) + eps_xi
        require(xih < 2.5, "E0 tail: |xi| leaves the range of the duplication bound")
        q = t = pw = 1.0 + 0j
        dq = dt = 0.0
        ph = 1.0
        for j in range(1, nterm + 1):
            pw *= xi
            q += ejf[j] * pw
            t -= (2 * j - 1) * ejf[j] * pw
            dq += j * ejf[j] * ph
            dt += j * (2 * j - 1) * ejf[j] * ph
            ph *= xih
        eps_q = (1 + 1e-9) * (dq + 1e-9) * eps_xi + 1e-12
        eps_t = (1 + 1e-9) * (dt + 1e-9) * eps_xi + 1e-12
        qh, tl = abs(q) + eps_q, abs(t) - eps_t
        require(tl > 0.05, "E0 tail: T is too small on the circle")
        n1 = q * q + 2 * xi
        n2 = q ** 4 - 12 * q * q * xi + 4 * xi * xi
        v1 = 2 * qh * eps_q + 2 * eps_xi
        v2 = 4 * qh ** 3 * eps_q + 12 * (2 * qh * eps_q * xih + qh * qh * eps_xi) + 8 * xih * eps_xi
        sup_a = (1 + 1e-9) * hi ** 2 * (abs(n1) + v1) ** 2 / tl ** 2
        sup_b = (1 + 1e-9) * hi ** 3 * (abs(n1) + v1) * (abs(n2) + v2) / tl ** 3
        mean_a += sup_a / narc
        mean_b += sup_b / narc
        mean_aa += sup_a * sup_a / narc
        lo_min, xi_max, t_min = min(lo_min, lo), max(xi_max, xih), min(t_min, tl)
        t_samples.append(t)
        t_eps.append(eps_t)
    # Winding number of T(xi(s)): between neighbouring centres T moves by less than |T|.
    require(all(t_eps[i] + t_eps[i - 1] < abs(t_samples[i - 1]) - 1e-9 for i in range(narc)), "E0 tail: sampling too coarse")
    winding = sum(cmath.phase(t_samples[i] / t_samples[i - 1]) for i in range(narc)) / (2 * math.pi)
    require(abs(winding) < 1e-6, "E0 tail: a period pole lies inside the circle")
    a0, a1, a2 = ((1 + 1e-12) * abs(complex(p, q)) / dd for p, q in alphas)
    m2, m3, m4 = mean_a, mean_b + a0 * rf * mean_a, mean_aa + a1 * rf * mean_b + a2 * rf * rf * mean_a
    tail = (1 + 1e-9) * rf ** -(kc + 1) * max(m2, m3, m4)
    require(tail < 1, "E0 tail: Cauchy bound")
    return {"tail": tail, "mean_P2": m2, "mean_P3": m3, "mean_P4": m4, "min_abs_u": lo_min,
            "max_abs_xi": xi_max, "min_abs_T": t_min, "period_poles_inside": int(round(winding)), "arcs": narc}


def weierstrass_invariants():
    """c4', c6' of the Weierstrass relation between monic witnesses of orders 2 and 3."""
    names = "p q r u2 v w a b c d e f"
    ring, *gens = sp.ring(names, sp.QQ)
    p, q, r, u2, v, w, a, b, c, d, e, f = gens
    one, zero = ring(1), ring(0)
    xs = {-2: one, -1: p, 0: q, 1: r, 2: u2, 3: v, 4: w}
    ys = {-3: one, -2: a, -1: b, 0: c, 1: d, 2: e, 3: f}

    def lmul(s1, s2, top):
        out = {}
        for i, c1 in s1.items():
            for j, c2 in s2.items():
                if i + j <= top:
                    out[i + j] = out.get(i + j, zero) + c1 * c2
        return out

    def ladd(*terms):
        out = {}
        for coef, ser in terms:
            for k, val in ser.items():
                out[k] = out.get(k, zero) + coef * val
        return out

    x2 = lmul(xs, xs, 2)
    x3 = lmul(x2, xs, 0)
    y2 = lmul(ys, ys, 0)
    xy = lmul(xs, ys, 0)
    # Y^2 + a1 XY + a3 Y = X^3 + a2 X^2 + a4 X + a6, solved from the orders -5, -4, -3, -2, 0.
    cur = ladd((one, y2), (-one, x3))
    require(cur.get(-6, zero) == 0 and xy[-5] == 1 and x2[-4] == 1, "leading terms")
    a1 = -cur[-5]
    cur = ladd((one, cur), (a1, xy))
    a2 = cur[-4]
    cur = ladd((one, cur), (-a2, x2))
    a3 = -cur[-3]
    cur = ladd((one, cur), (a3, ys))
    a4 = cur[-2]
    cur = ladd((one, cur), (-a4, xs))
    a6 = cur[0]
    require(all(cur.get(k, zero) == 0 for k in (-6, -5, -4, -3, -2)), "elimination")
    con5 = cur[-1]  # vanishes identically on a genuine curve (weight five)
    b2, b4, b6 = a1 ** 2 + 4 * a2, 2 * a4 + a1 * a3, a3 ** 2 + 4 * a6
    c4 = b2 ** 2 - 24 * b4
    c6 = -(b2 ** 3) + 36 * b2 * b4 - 216 * b6
    return ring, gens, c4, c6, con5


def l1_norm(poly):
    return sum(abs(Fraction(int(co.numerator), int(co.denominator))) for co in poly.coeffs())


def stage_p01():
    res = {}
    # ---- E0: independent re-certification of the P01 chart, mu^4 = 13473/5000 ----
    kc = 120
    ej = wp_coeffs(kc // 4 + 6)
    require(ej[1] == Fraction(2, 5) and ej[2] == Fraction(4, 75) and ej[3] == Fraction(16, 4875), "e1, e2, e3")
    nj = len(ej) - 1
    # Majorant lemma 0 < e_j <= (39/10)(4j-1)/22^j: direct for j <= nj, induction for j >= 7.
    require(all(0 < ej[j] <= B_MAJ * (4 * j - 1) * RHO_MAJ ** j for j in range(1, nj + 1)), "majorant, direct")
    require(all(3 * sum((4 * a - 1) * (4 * (j - a) - 1) for a in range(1, j)) == (j - 1) * (8 * j * j - 4 * j + 3) for j in range(1, 120)), "sum identity")
    require(all(10 * (16 * j * j - 1) * (2 * j - 3) - 39 * (j - 1) * (8 * j * j - 4 * j + 3) == 8 * j ** 3 - 12 * j * j - 293 * j + 147 for j in range(1, 120)), "beta_j - 39/10")
    tt = sp.symbols("t")
    shifted = sp.Poly(sp.expand(8 * (tt + 7) ** 3 - 12 * (tt + 7) ** 2 - 293 * (tt + 7) + 147), tt)
    require(all(cf > 0 for cf in shifted.all_coeffs()), "beta_j >= 39/10 for every j >= 7")
    # Duplication identity T^2 = Q (Q^2 - 2 xi) through order nj (exact).
    qs = [Fraction(1)] + ej[1:]
    ts = [Fraction(1)] + [-(2 * j - 1) * ej[j] for j in range(1, nj + 1)]
    conv = lambda x, y: [sum(x[i] * y[k - i] for i in range(k + 1)) for k in range(nj + 1)]
    q2s = conv(qs, qs)
    rhs = conv(qs, [q2s[k] - (2 if k == 1 else 0) for k in range(nj + 1)])
    require(conv(ts, ts) == rhs, "T^2 = Q (Q^2 - 2 xi)")

    sq, a_head, b_head = e0_prefix(P01_U, P01_AL, P01_LAM, P01_D, kc, ej)
    require(a_head[0] == (1, 0) and b_head[0] == (1, 0), "A(0) = B(0) = 1")
    c44 = (Fraction(1246050138767581, 1250000000000000), Fraction(-95983252056187, 1250000000000000))
    require(a_head[4] == c44, "P01 fingerprint: the coefficient [s^4] P2")
    require(sq[2][4] == Fraction(156185373299798939250494157053, 156250000000000000000000000000) < Fraction(2499, 2500), "P01 fingerprint: |[s^4] P2|^2")
    tops = {}
    for k in (2, 3, 4):
        require(sq[k][0] == 1, "leading coefficient")
        ranked = sorted(((val, n) for n, val in enumerate(sq[k]) if n not in (0, k)), reverse=True)
        require(ranked[0][0] < 1, "E0 prefix: a coefficient has modulus at least one")
        tops[k] = ranked
    require(tops[2][0][1] == 4 and tops[3][0][1] == 8 and tops[4][0][1] == 36 and tops[4][1][1] == 27, "positions of the largest coefficients")
    require(abs(math.sqrt(tops[3][0][0]) - 0.9998427057323938) < 1e-13, "max |[s^8] P3|")
    require(abs(math.sqrt(tops[4][0][0]) - 0.999905042007994) < 1e-13, "max |[s^36] P4|")
    require(abs(float(tops[4][0][0]) - 0.9998100930330083) < 1e-13 and float(tops[4][1][0]) < 0.9997944440800227, "P4 squared moduli")
    worst = max(tops[k][0][0] for k in (2, 3, 4))
    # t-coordinate jet t(s) = mu s A / B: first coefficients of A / B.
    gm = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    tj = [(Fraction(1), Fraction(0))]
    for n in range(1, 4):
        acc = a_head[n]
        for i in range(1, n + 1):
            pr = gm(b_head[i], tj[n - i])
            acc = (acc[0] - pr[0], acc[1] - pr[1])
        tj.append(acc)
    require(tj[1] == (Fraction(689223, 10 ** 8), Fraction(3617717, 25000000)), "t-jet T1")
    require(tj[2] == (Fraction(188532721534061, 2 * 10 ** 15), Fraction(-150223986236109, 125 * 10 ** 13)), "t-jet T2")
    require(tj[3] == (Fraction(-45931770579656847996089, 10 ** 24), Fraction(-2238264821813226712929, 25 * 10 ** 22)), "t-jet T3")
    # u has no zero in |s| <= 26/25 (exact) and the tail.
    rc = Fraction(26, 25)
    ceil_mod = [Fraction(math.isqrt(a * a + b * b) + 1, P01_D) for a, b in P01_U]
    usum = sum(m * rc ** (k + 1) for k, m in enumerate(ceil_mod))
    require(usum < 1 and abs(float(usum) - 0.9279381242) < 1e-9, "sum |u_j| R^j < 1")
    tail = e0_tail(P01_U, P01_AL, P01_LAM, P01_D, kc, rc, ej)
    require(tail["min_abs_u"] > 0.54, "|u| > 27/50 on the circle")
    mu_hi = 1.2813
    require(mu_hi ** 4 > float(P01_LAM) and mu_hi * 1.04 / tail["min_abs_u"] < 559 / 225 < 2.5, "|z| <= 559/225")
    require(any(b for _, b in P01_U) and P01_U[0][0] != 0, "the chart is neither real nor even")
    # Position against the pinned baseline.
    require(P01_LAM > Fraction(8, 3) > Fraction(5, 2), "T1 is confirmed: the chart beats both equivariant ceilings")
    require(P01_LAM - Fraction(8, 3) == Fraction(419, 15000) and P01_LAM - Fraction(5, 2) == Fraction(973, 5000), "margins")
    require(OUR_M - P01_LAM == Fraction(29, 5000) > 0, "SUPERSEDED: 13473/5000 < 6751/2500")
    res["e0"] = {
        "mu4_p01": [P01_LAM.numerator, P01_LAM.denominator],
        "mu4_pinned": [OUR_M.numerator, OUR_M.denominator],
        "exact_orders": kc,
        "largest_coefficient_sq": float(worst),
        "largest_at": {"P2": tops[2][0][1], "P3": tops[3][0][1], "P4": tops[4][0][1]},
        "tail": tail,
        "sum_abs_u_R": float(usum),
        "verdict": "valid disc, superseded by 6751/2500",
    }

    # ---- c4', c6' ----
    ring, gens, c4, c6, con5 = weierstrass_invariants()
    p, q, r, u2, v, w, a, b, c, d, e, f = gens
    c4_p01 = 16 * a ** 2 * p ** 2 - 32 * a * b * p - 24 * a * p ** 3 + 96 * a * r + 16 * b ** 2 + 24 * b * p ** 2 - 96 * d + 9 * p ** 4 - 72 * p * r + 144 * u2
    require(c4 == c4_p01 and l1_norm(c4) == 529 and len(c4.terms()) == 10, "c4' and its norm 529")
    index = {g: i for i, g in enumerate(gens)}

    def kill(poly, dead):
        idx = [index[g] for g in dead]
        return ring.from_dict({mon: co for mon, co in poly.terms() if all(mon[i] == 0 for i in idx)})

    zero_all = lambda poly, keep: kill(poly, [g for g in gens if g not in keep])
    require(kill(c4, (p, a, r)) == 16 * b ** 2 - 96 * d + 144 * u2 and l1_norm(kill(c4, (p, a, r))) == 256, "inversion-symmetric c4' (256)")
    require(zero_all(c4, (d, u2)) == -96 * d + 144 * u2 and l1_norm(zero_all(c4, (d, u2))) == 240, "order-four c4' (240)")
    require(len(c6.terms()) == 27 and l1_norm(c6) == 21671, "c6': 27 monomials, norm 21671")
    require(zero_all(c6, (w, f)) == 2592 * w - 1728 * f and zero_all(c4, (w, f)) == 0, "order-six c6' = -1728 f + 2592 w")
    require(con5 == p * d - r * b - 2 * u2 * a - 3 * v + 2 * e, "weight-five relation")
    c6_sharp = c6 + 864 * p * con5
    require(l1_norm(c6_sharp) == 16487 and len(c6_sharp.terms()) == 26, "sharper c6 bound 16487")
    names = [str(g) for g in gens]
    weight = dict(zip(names, [1, 2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 6]))
    homog = lambda poly, wt: all(sum(m * weight[n] for m, n in zip(mon, names)) == wt for mon in poly.monoms())
    require(homog(c4, 4) and homog(c6, 6) and homog(con5, 5), "weights")
    require(Fraction(495) < 529, "the pinned ceiling 495 is below 529")
    res["invariants"] = {"c4_norm": 529, "c4_pinned": 495, "c6_monomials": 27, "c6_norm_p01": 21671, "c6_norm_sharpened": 16487}

    # ---- equianharmonic y^2 = x^3 - 1 ----
    a4e, a6e = 0, -1
    require((-48 * a4e, -864 * a6e, -16 * (4 * a4e ** 3 + 27 * a6e ** 2)) == (0, 864, -432), "c4, c6, Delta of y^2 = x^3 - 1")
    qv = Fraction(7, 2)
    nb = 40
    an = [Fraction(4, 28)]  # wp = z^-2 + (g3/28) z^4 + ..., g2 = 0, g3 = 4
    for n in range(1, nb + 1):
        an.append(Fraction(1, n * (6 * n + 7)) * sum(an[i] * an[n - 1 - i] for i in range(n)))
    bn = [an[n] * qv ** (n + 1) for n in range(nb + 1)]
    require(bn[0] == Fraction(1, 2), "b0 = 1/2")
    require(all(0 < bn[n] <= Fraction(1, 2) * Fraction(1, 26) ** n for n in range(nb + 1)), "b_n <= 26^-n / 2")
    require(all(13 <= 6 * n + 7 for n in range(1, 500)), "induction step 13/(6n+7) <= 1")
    # coefficients of U, V, U^2 for the chart z = mu s, mu^6 = 7/2
    v_co = [-(3 * n + 2) * bn[n] for n in range(nb + 1)]
    u2_co = [2 * bn[n] + sum(bn[i] * bn[n - 1 - i] for i in range(n)) for n in range(nb + 1)]
    require(all(u2_co[n] == (3 * n + 2) * (2 * n + 1) * bn[n] for n in range(nb + 1)), "[s^(6n+2)] U^2 = (3n+2)(2n+1) b_n")
    require(v_co[0] == -1 and u2_co[0] == 1, "equality coefficients f = -1 and 2w = 1")
    require(all(abs(x) <= 1 for x in v_co) and all(0 < x <= 1 for x in u2_co) and all(x <= Fraction(1, 2) for x in bn), "all coefficients at most one")
    require(all(26 * (3 * n + 2) * (2 * n + 1) - (3 * n + 5) * (2 * n + 3) == 150 * n * n + 163 * n + 37 for n in range(200)), "(3n+2)(2n+1)/26^n decreases")
    wv, fv = bn[0], v_co[0]
    require(2592 * wv - 1728 * fv == 3024 == 864 * qv, "c6' = 864 mu^6 at mu^6 = 7/2")
    require(Fraction(2592, 2) + 1728 == 3024, "ceiling 864 q <= 2592/2 + 1728")
    lo_eq, hi_p01, hi_new = float(qv) ** (1 / 6), (21671 / 864) ** (1 / 6), (16487 / 864) ** (1 / 6)
    require(abs(lo_eq - 1.2321909292) < 1e-9 and abs(hi_p01 - 1.7109114586) < 1e-9 and lo_eq < hi_new < hi_p01, "equianharmonic bracket")
    mpmath.mp.dps = 30
    l_eq = mpmath.beta(mpmath.mpf(1) / 6, mpmath.mpf(1) / 2) / 3
    require(abs(l_eq - mpmath.mpf("2.4286506478875816118199417")) < mpmath.mpf("1e-24"), "equianharmonic real period")
    res["equianharmonic"] = {
        "equivariant_sup_mu6": [7, 2],
        "mu_lower": lo_eq,
        "mu_upper_p01": hi_p01,
        "mu_upper_sharpened": hi_new,
        "mu6_upper_p01": [21671, 864],
        "mu6_upper_sharpened": [16487, 864],
    }

    # ---- 11a1 control ----
    ts_, ws_, vs_ = sp.symbols("t w V")
    xs_, ys_ = ts_ / ws_, -1 / ws_
    curve = sp.expand((ys_ ** 2 + ys_ - xs_ ** 3 + xs_ ** 2 + 10 * xs_ + 20) * ws_ ** 3)
    require(sp.expand(curve - (ws_ - ws_ ** 2 - ts_ ** 3 + ts_ ** 2 * ws_ + 10 * ts_ * ws_ ** 2 + 20 * ws_ ** 3)) == 0, "11a1 in (t, w)")
    fixed = sp.expand((ws_ - (ts_ ** 3 - ts_ ** 2 * ws_ + ws_ ** 2 - 10 * ts_ * ws_ ** 2 - 20 * ws_ ** 3)).subs(ws_, ts_ ** 3 * vs_) / ts_ ** 3)
    require(sp.expand(fixed - (vs_ - (1 - ts_ ** 2 * vs_ + (ts_ ** 3 - 10 * ts_ ** 4) * vs_ ** 2 - 20 * ts_ ** 6 * vs_ ** 3))) == 0, "11a1 fixed-point equation")
    rr, bb = Fraction(1, 4), Fraction(5, 4)
    move = rr ** 2 * bb + (rr ** 3 + 10 * rr ** 4) * bb ** 2 + 20 * rr ** 6 * bb ** 3
    lipv = rr ** 2 + 2 * (rr ** 3 + 10 * rr ** 4) * bb + 60 * rr ** 6 * bb ** 2
    require(move == Fraction(11345, 65536) < Fraction(1, 4) and lipv == Fraction(3639, 16384) < 1, "11a1 contraction box")
    require(Fraction(3, 16) * Fraction(4, 3) == rr and Fraction(16, 9) * Fraction(3, 4) ** 2 == 1, "11a1 Cauchy bound with mu = 3/16")
    b2_, b4_ = -4, -20
    require(b2_ ** 2 - 24 * b4_ == 496, "c4(11a1) = 496")
    up_p01, up_ours = (529 / 496) ** 0.25, (495 / 496) ** 0.25
    require(abs(up_p01 - 1.0162334804) < 1e-9 and up_ours < 1 < up_p01, "11a1: the pinned 495 gives mu* < 1")
    res["11a1"] = {"mu_lower": [3, 16], "mu_upper_p01": up_p01, "mu_upper_pinned": up_ours}

    # ---- heights ----
    hd = lambda m4: -math.log(m4) / 4 - 3 * math.log(2) / 4
    p_lo, p_hi = hd(529 / 96), hd(float(P01_LAM))
    o_lo, o_hi = hd(165 / 32), hd(float(OUR_M))
    require(abs(p_lo + 0.9465204455) < 1e-9 and abs(p_hi + 0.7676728280) < 1e-9, "P01 height bracket")
    require(p_lo < o_lo < o_hi < p_hi, "the pinned bracket lies strictly inside the P01 bracket")
    require(abs(p_lo + 1.310533 - 0.3640125545) < 1e-9 and abs(p_hi + 1.310533 - 0.5428601720) < 1e-9, "P01 differences from the stable height")
    l_e0 = mpmath.gamma(mpmath.mpf(1) / 4) ** 2 / (2 ** mpmath.mpf("1.75") * mpmath.sqrt(mpmath.pi))
    require(abs(l_e0 - mpmath.mpf("2.2048787979931655455588988")) < mpmath.mpf("1e-24"), "side of the period lattice of dx/(2y) on E0")
    res["heights_e0"] = {"p01": [p_lo, p_hi], "pinned": [o_lo, o_hi]}
    # Archimedean terms -log mu of the other two curves; P01 leaves the finite bad-place terms symbolic.
    a11_p01, a11_pin, a11_hi = -math.log(529 / 496) / 4, -math.log(495 / 496) / 4, -math.log(3 / 16)
    require(abs(a11_p01 + 0.0161031263) < 1e-9 and abs(a11_hi - 1.6739764336) < 1e-9, "P01 archimedean terms of 11a1")
    require(0 < a11_pin < 0.000505 and abs(a11_pin - 0.000504541) < 1e-9, "11a1: the pinned ceiling makes the archimedean term positive")
    eq_p01, eq_new, eq_hi = -math.log(21671 / 864) / 6, -math.log(16487 / 864) / 6, -math.log(3.5) / 6
    require(abs(eq_p01 + 0.5370262452) < 1e-9 and abs(eq_hi + 0.2087938281) < 1e-9 and eq_p01 < eq_new < eq_hi, "archimedean terms of y^2 = x^3 - 1")
    res["archimedean_terms"] = {"11a1_lower_p01": a11_p01, "11a1_lower_pinned": a11_pin, "11a1_upper_p01": a11_hi,
                                "equianharmonic_p01": [eq_p01, eq_hi], "equianharmonic_sharpened": [eq_new, eq_hi]}
    return res


# --------------------------------------------------------------------------
# Stage p02: genus two, 277.a.277.1 marked at the Weierstrass point (-1, 0), and y^2 = x^5 - 1
# --------------------------------------------------------------------------
def chain_gram(coeffs, scale, nq=400):
    """Gram matrix of x^i dx / (scale sqrt(D)), i = 0, 1, on the genus-two curve y^2 = D(x).

    Periods over the chain of cycles around the segments joining consecutive branch points
    (sorted by real part, then imaginary part), by Gauss-Chebyshev quadrature; the Hermitian
    form is (i/2) p^T J^-1 conj(p). The three orientation signs of the chain are fixed by the
    first bilinear relation and by positivity. Numerical (IEEE doubles), not an enclosure.
    """
    mpmath.mp.dps = 40
    roots = [complex(r) for r in mpmath.polyroots(coeffs, maxsteps=500, extraprec=400)]
    roots.sort(key=lambda z: (round(z.real, 9), z.imag))
    lead = cmath.sqrt(complex(coeffs[0]))
    per = []
    for k in range(4):
        e0, e1 = roots[k], roots[k + 1]
        mid, half = (e0 + e1) / 2, (e1 - e0) / 2
        others = [r for j, r in enumerate(roots) if j not in (k, k + 1)]
        consts = [cmath.sqrt(mid - r) for r in others]
        acc0 = acc1 = 0j
        for i in range(1, nq + 1):
            x = mid + math.cos((2 * i - 1) * math.pi / (2 * nq)) * half
            prod = lead * 1j
            for r, c in zip(others, consts):
                prod *= cmath.sqrt((x - r) / (mid - r)) * c
            w = (math.pi / nq) / (prod * scale)
            acc0 += w
            acc1 += w * x
        per.append((2 * acc0, 2 * acc1))
    found = []
    for s1, s2, s3 in itertools.product((1, -1), repeat=3):
        # inverse of the chain intersection matrix [[0,s1,0,0],[-s1,0,s2,0],[0,-s2,0,s3],[0,0,-s3,0]]
        inv = [[0, -s1, 0, -s1 * s2 * s3], [s1, 0, 0, 0], [0, 0, 0, -s3], [s1 * s2 * s3, 0, s3, 0]]
        bil = sum(per[a][0] * inv[a][b] * per[b][1] for a in range(4) for b in range(4))
        h = [[0.5j * sum(per[a][i] * inv[a][b] * per[b][j].conjugate() for a in range(4) for b in range(4)) for j in range(2)] for i in range(2)]
        if abs(bil) < 1e-9 and h[0][0].real > 0 and (h[0][0] * h[1][1] - h[0][1] * h[1][0]).real > 0:
            found.append(h)
    require(len(found) == 1, "period chain: the orientation is not determined")
    h = found[0]
    require(max(abs(h[i][j].imag) for i in range(2) for j in range(2)) < 1e-9, "Gram matrix is real")
    require(abs(h[0][1] - h[1][0]) < 1e-9, "Gram matrix is symmetric")
    return h[0][0].real, h[0][1].real, h[1][1].real


def stage_p02():
    res = {}
    xs, ys, us, vs, rs = sp.symbols("x y U V r")
    hx = xs ** 3 + xs ** 2 + xs + 1
    fcurve = ys ** 2 + hx * ys + xs ** 2 + xs
    # ---- models ----
    zs, ts = sp.symbols("z t")
    shifted = sp.expand(fcurve.subs({xs: zs - 1, ys: ts}))
    require(sp.expand(shifted - (ts ** 2 + (2 * zs - 2 * zs ** 2 + zs ** 3) * ts + zs ** 2 - zs)) == 0, "target in (z, t)")
    require(sp.diff(fcurve, xs).subs({xs: -1, ys: 0}) == -1 and fcurve.subs({xs: -1, ys: 0}) == 0, "P = (-1, 0), F_x(P) = -1")
    guv = vs ** 2 + (1 - 2 * us + 2 * us ** 2) * vs + us ** 4 - us ** 5
    require(sp.expand(shifted.subs({zs: 1 / us, ts: vs / us ** 3}) * us ** 6 - guv) == 0, "relation between U and V")
    qu = 4 * us ** 5 - 8 * us ** 3 + 8 * us ** 2 - 4 * us + 1
    require(sp.expand((1 - 2 * us + 2 * us ** 2) ** 2 - 4 * (us ** 4 - us ** 5) - qu) == 0, "W^2 = Q(U)")
    dsext = sp.expand(hx ** 2 - 4 * (xs ** 2 + xs))
    require(sp.Poly(dsext, xs).all_coeffs() == [1, 2, 3, 4, -1, -2, 1], "completed-square sextic")
    require(sp.discriminant(qu, us) == 2 ** 8 * 277 and sp.discriminant(dsext, xs) == 2 ** 12 * 277, "discriminants 2^8 * 277 and 2^12 * 277")
    require(sp.expand(sp.diff(guv, vs) - (2 * vs + 1 - 2 * us + 2 * us ** 2)) == 0, "G_V = 1 mod 2: smooth at 2")

    # ---- integral recurrences ----
    n = 44
    z = [0] * (n + 1)
    for _ in range(n + 1):
        z2 = smul(z, z, n)
        z3 = smul(z2, z, n)
        z = sadd(n, (1, 2, [1]), (2, 1, z), (1, 0, z2), (-2, 1, z2), (1, 1, z3))
    require(z[:11] == [0, 0, 1, 2, 5, 12, 30, 77, 205, 565, 1608], "prefix of z(t)")
    w = z[2:]
    na = n - 2
    a = sinv(w, na)
    require(a[:11] == [1, -2, -1, 0, -1, -3, -10, -31, -95, -288, -872], "prefix of A(t)")
    a2 = smul(a, a, na)
    a3 = smul(a2, a, na)
    a4 = smul(a2, a2, na)
    cubic = sadd(na, (1, 0, a3), (2, 1, a2), (-1, 0, a2), (1, 2, a), (-2, 3, a), (1, 5, [1]))
    require(not any(cubic), "A^3 + (2t-1) A^2 + (t^2 - 2t^3) A + t^5 = 0")
    require(all(isinstance(c, int) for c in a), "A has integer coefficients: scale 1 at every finite prime")
    # control: A^4 (A - 1) = T, T = t^10
    nt = 8
    ac = [1] + [0] * nt
    for _ in range(nt + 1):
        inv4 = sinv(smul(smul(ac, ac, nt), smul(ac, ac, nt), nt), nt)
        ac = sadd(nt, (1, 0, [1]), (1, 1, inv4))
    require(ac[:7] == [1, 1, -4, 26, -204, 1771, -16380], "prefix of the control series A(T)")
    ac2 = smul(ac, ac, nt)
    ac4 = smul(ac2, ac2, nt)
    require(sadd(nt, (1, 0, smul(ac4, ac, nt)), (-1, 0, ac4)) == [0, 1] + [0] * (nt - 1), "A^4 (A - 1) = t^10")

    # ---- complex discs, original parameter ----
    # target: contraction box |t| <= 2/7, |w| <= 4
    tr, wr = Fraction(2, 7), Fraction(4)
    geo = 1 / (1 - 2 * tr)
    require(geo + tr ** 2 * wr ** 2 + tr ** 5 * geo * wr ** 3 == Fraction(9421, 2401) < 4, "target box image 9421/2401")
    require(2 * tr ** 2 * wr + 3 * tr ** 5 * geo * wr ** 2 == Fraction(2080, 2401) < 1, "target box Lipschitz 2080/2401")
    # every root of the cubic for A has modulus at most 5/3 on |t| <= 2/7
    c2, c1, c0 = 1 + 2 * tr, tr ** 2 + 2 * tr ** 3, tr ** 5
    amax = Fraction(5, 3)
    require(c2 + c1 / amax + c0 / amax ** 2 < amax, "|A| <= 5/3 on |t| <= 2/7")
    fk = {
        4: [(1, 0, a2), (-2, 2, a), (-1, 4, [1])],
        5: [(1, 0, a3), (6, 1, a2), (-16, 3, a), (-7, 5, [1])],
        6: [(1, 0, a3), (6, 1, a3), (27, 2, a2), (-66, 4, a), (-20, 6, [1])],
        7: [(1, 0, a4), (8, 1, a3), (28, 2, a3), (104, 3, a2), (-244, 5, a), (-48, 7, [1])],
        8: [(1, 0, a4), (8, 1, a4), (44, 2, a3), (112, 3, a3), (370, 4, a2), (-836, 6, a), (-85, 8, [1])],
    }
    powmax = {id(a): amax, id(a2): amax ** 2, id(a3): amax ** 3, id(a4): amax ** 4}
    sup_all, worst_ratio = Fraction(0), Fraction(0)
    for k, terms in fk.items():
        ser = sadd(na, *terms)
        require(ser[0] == 1, "monic witness")
        require(all(abs(ser[i]) <= 4 ** i for i in range(na + 1)), f"target witness of order {k}: |coefficient| <= 4^n")
        worst_ratio = max(worst_ratio, max(Fraction(abs(ser[i]), 4 ** i) for i in range(1, na + 1)))
        sup = sum(abs(coef) * tr ** shift * powmax.get(id(sr), 1) for coef, shift, sr in terms)
        sup_all = max(sup_all, sup)
    require(sup_all < 62 < 140, "the five pole-cleared witnesses are below 62 on |t| = 2/7")
    require(62 * Fraction(7, 8) ** 31 < 1 and na >= 38 and 140 * Fraction(7, 8) ** 38 < 1 < 140 * Fraction(7, 8) ** 37, "target tails")
    # control: box |t| <= 10/13, |A - 1| <= 1/5
    tc = Fraction(10, 13)
    require(tc ** 10 / Fraction(4, 5) ** 4 == Fraction(24414062500, 137858491849) < Fraction(1, 5), "control box image")
    require(4 * tc ** 10 / Fraction(4, 5) ** 5 == Fraction(122070312500, 137858491849) < 1, "control box Lipschitz")
    require(Fraction(3, 4) * Fraction(40, 39) == tc and Fraction(6, 5) ** 4 == Fraction(1296, 625), "control radius and bound")
    require(Fraction(1296, 625) * Fraction(39, 40) ** 29 < 1 < Fraction(1296, 625) * Fraction(39, 40) ** 28, "control tail from 29 on")
    ac3 = smul(ac2, ac, nt)
    for ser in (ac2, ac3, ac4):
        require(all(abs(ser[j]) * Fraction(3, 4) ** (10 * j) <= 1 for j in range(nt + 1)), "control prefix")
    res["linear_charts"] = {"target_mu": [1, 4], "target_sup_bound": float(sup_all), "target_largest_scaled_coefficient": float(worst_ratio),
                            "control_mu": [3, 4], "orders_checked_target": na}

    # ---- nonlinear chart r^2 = x + 1 ----
    b2poly = 1 - 2 * rs ** 4 + 2 * rs ** 6 - rs ** 8 + rs ** 10 / 4
    require(sp.expand(dsext.subs(xs, rs ** 2 - 1) - 4 * rs ** 2 * b2poly) == 0, "D(r^2 - 1) = 4 r^2 B(r)^2")
    nb = 120
    bsq = [Fraction(0)] * (nb + 1)
    for k, val in ((0, 1), (4, -2), (6, 2), (8, -1), (10, Fraction(1, 4))):
        bsq[k] = Fraction(val)
    bser = ssqrt(bsq, nb)
    require(all(bser[k] == 0 for k in range(1, nb + 1, 2)) and bser[2] == 0, "B is even, no r^2 term")
    # B(iu) = sqrt(1 - g(u)), g = 2u^4 + 2u^6 + u^8 + u^10/4: every nonconstant coefficient is negative
    biu = [bser[k] * (-1) ** (k // 2) if k % 2 == 0 else Fraction(0) for k in range(nb + 1)]
    require(all(biu[k] < 0 for k in range(4, nb + 1, 2)), "nonconstant coefficients of B(iu) have one sign")
    gfun = lambda u: 2 * u ** 4 + 2 * u ** 6 + u ** 8 + u ** 10 / 4
    rho_p02, mu_p02, rho_dec = Fraction(147, 200), Fraction(73, 100), Fraction(73563, 100000)
    require(gfun(mu_p02) < gfun(rho_p02) < gfun(rho_dec) < 1, "g(rho) < 1 for rho = 73/100, 147/200, 73563/100000")
    poly0 = lambda u: u ** 10 + 4 * u ** 8 + 8 * u ** 6 + 8 * u ** 4 - 4
    lo0, hi0 = Fraction(735630431, 10 ** 9), Fraction(735630432, 10 ** 9)
    require(poly0(lo0) < 0 < poly0(hi0), "0.735630431 < rho_0 < 0.735630432")
    require(all(sum(abs(bser[k]) * rho ** k for k in range(1, nb + 1)) < 1 for rho in (rho_p02, rho_dec)), "partial sums of |b_n| rho^n stay below one")
    require(Fraction(3, 2) * Fraction(146, 147) ** 60 < 1 < Fraction(3, 2) * Fraction(146, 147) ** 59 and rho_p02 / mu_p02 == Fraction(147, 146), "P02 tail from 60 on")
    # t(r) = r B - r^2 + r^4 - r^6/2 solves the curve with z = r^2, first jet 1
    nr = 60
    tser = sadd(nr, (1, 1, bser[:nr]), (-1, 2, [1]), (1, 4, [1]), (Fraction(-1, 2), 6, [1]))
    zr = [0, 0, 1]
    lin = sadd(nr, (2, 0, zr), (-2, 0, smul(zr, zr, nr)), (1, 0, smul(smul(zr, zr, nr), zr, nr)))
    resid = sadd(nr, (1, 0, smul(tser, tser, nr)), (1, 0, smul(lin, tser, nr)), (1, 0, smul(zr, zr, nr)), (-1, 0, zr))
    require(not any(resid) and tser[1] == 1 and tser[0] == 0, "t(r) solves the curve, t = r + O(r^2)")
    # control: sqrt(1 - r^10) has coefficients of modulus at most one, summing to one
    csq = ssqrt([Fraction(1), Fraction(-1)], 40)
    require(all(c < 0 for c in csq[1:]) and sum(-c for c in csq[1:]) < 1, "control nonlinear chart: scale one")
    h_lin, h_p02, h_rat, h_dec = math.log(4), math.log(100 / 73), math.log(200 / 147), math.log(100000 / 73563)
    h_alg_lo, h_alg_hi = -math.log(float(hi0)), -math.log(float(lo0))
    require(h_alg_lo < h_alg_hi < h_dec < h_rat < h_p02 < h_lin and abs(h_alg_lo - 0.3070274) < 1e-6, "target HeightLe values")
    require(h_lin < math.log(8), "numerically below the log 8 of Module #81 (different marked point)")
    h_ctl = -math.log(2) / 5 - math.log(5) / 8  # scales 2^(1/5) above 2 and 5^(1/8) above 5, checked below
    require(abs(h_ctl + 0.3398092) < 1e-6 and h_ctl < 0 < math.log(4 / 3), "control HeightLe values")
    res["height_le"] = {"target_linear": h_lin, "target_p02_rational": h_p02, "target_rational_147_200": h_rat,
                        "target_rational_73563_100000": h_dec, "target_algebraic": [h_alg_lo, h_alg_hi],
                        "control_rational": 0.0, "control_extension": h_ctl}

    # ---- finite models of the control at 2 and 5 ----
    gs, ds_, zc, yc, xc = sp.symbols("gamma delta Z Y X")
    # 2: gamma^10 = -4, i = gamma^5/2, x = gamma^2 Z, y = i (2Y + 1)
    lhs2 = (gs ** 5 / 2 * (2 * yc + 1)) ** 2 - ((gs ** 2 * zc) ** 5 - 1)
    red2 = sp.rem(sp.expand(lhs2), gs ** 10 + 4, gs)
    require(sp.expand(red2 + 4 * (yc ** 2 + yc - zc ** 5)) == 0, "Y^2 + Y = Z^5 over Q(gamma)")
    require(sp.rem(sp.expand(gs ** 4 * gs - 2 * (gs ** 5 / 2)), gs ** 10 + 4, gs) == 0, "gamma^4/(2i) = 1/gamma")
    lhs5 = (ds_ ** 5 * yc) ** 2 - ((ds_ ** 2 * xc + 1) ** 5 - 1)
    target5 = ds_ ** 10 * (yc ** 2 - (xc ** 5 + ds_ ** 6 * xc ** 4 + 2 * ds_ ** 4 * xc ** 3 + 2 * ds_ ** 2 * xc ** 2 + xc))
    require(sp.rem(sp.expand(lhs5 - target5), ds_ ** 8 - 5, ds_) == 0, "good model at 5 over Q(delta)")
    require(sp.gcd(sp.Poly(xc ** 5 + xc, xc, modulus=5), sp.Poly(5 * xc ** 4 + 1, xc, modulus=5)).degree() == 0, "Y^2 = X^5 + X is smooth mod 5")
    qtau = [0] * 31
    for _ in range(31):
        q3 = smul(smul(qtau, qtau, 30), qtau, 30)
        qtau = sadd(30, (1, 2, [1]), (-1, 1, q3))
    require(qtau[2] == 1 and all(isinstance(c, int) for c in qtau), "q = tau^2 - tau q^3 is integral")
    v2_gamma, v5_delta = Fraction(vp(4, 2), 10), Fraction(vp(5, 5), 8)  # gamma^10 = -4, delta^8 = 5
    require((v2_gamma, v5_delta) == (Fraction(1, 5), Fraction(1, 8)), "|1/gamma|_2 = 2^(1/5), |1/delta|_5 = 5^(1/8)")

    # ---- sharp 2-adic constraint for the control ----
    xw, ww = sp.symbols("x w")
    zexpr = ww * xw ** 5 / 2
    require(sp.expand((zexpr ** 2 - 2 * zexpr + 2 - xw ** 5) * 4 / xw ** 10 - (ww ** 2 - 4 * ww / xw ** 5 + 8 / xw ** 10 - 4 / xw ** 5)) == 0, "equation for w = 2z/x^5")
    ex = Fraction(-3, 10)  # |x| = 2^ex
    require(1 + 2 * ex == Fraction(2, 5) == Fraction(-1, 2) - 3 * ex, "both comparisons give 2^(2/5) at |x| = 2^(-3/10)")
    require(-2 - 5 * ex == Fraction(-1, 2) < 0 and -3 - 10 * ex == 0, "reduction w^2 + 1/T is purely inseparable data")
    require(1 + ex - (-ex) == Fraction(2, 5), "|x/(2y)| / |x|^-1 = 2^(2/5): v_2 >= 2m/5")
    dens = [2 ** (-(-2 * m // 5)) * 5 ** (-(-m // 8)) for m in (1, 2, 3, 4)]
    require(dens == [10, 10, 20, 20], "control finite denominators 10, 10, 20, 20")

    # ---- bases ----
    dims = [(m + 1) + len([j for j in range(m + 1) if 2 * j + 5 <= 2 * m]) for m in (1, 2, 3, 4)]
    require(dims == [2, 3, 5, 7] and dims[1:] == [(2 * m - 1) for m in (2, 3, 4)], "dim H^0(mK) = 2, 3, 5, 7")
    semig = sorted({2 * i + 5 * j for i in range(6) for j in range(3)})
    require([len([s for s in semig if s <= k]) for k in (4, 5, 6, 7, 8)] == [3, 4, 5, 6, 7] and [g for g in range(8) if g not in semig] == [1, 3], "semigroup <2,5>")

    # ---- masses and Gram matrices (numerical) ----
    mpmath.mp.dps = 30
    gam = lambda p, q: mpmath.gamma(mpmath.mpf(p) / q)
    m5 = mpmath.pi * gam(2, 5) * gam(1, 10) / (10 * gam(3, 5) * gam(9, 10))
    w5 = mpmath.pi * gam(1, 5) * gam(3, 10) / (10 * gam(4, 5) * gam(7, 10))
    require(abs(m5 - mpmath.mpf("4.16587011301285125637606759")) < mpmath.mpf("1e-24"), "M_5 closed form")
    require(m5 < 571 * mpmath.pi / 200 < mpmath.mpf(6281) / 700 < 9 and 4 < m5, "M_5 < 571 pi / 200 < 6281/700; also M_5 > 4")
    g5 = chain_gram([1, 0, 0, 0, 0, -1], 2.0)
    require(abs(g5[0] - float(w5)) < 1e-10 and abs(g5[1]) < 1e-10 and abs(g5[2] - float(m5)) < 1e-10, "control Gram matrix agrees with the closed forms")
    gd = chain_gram([1, 2, 3, 4, -1, -2, 1], 1.0)  # theta = dx/(2y+h), x theta
    gq = chain_gram([4, 0, -8, 8, -4, 1], 1.0)  # omega = dU/W, U omega
    require(abs(gq[2] - gd[0]) < 1e-9 and abs(gq[1] - (gd[0] + gd[1])) < 1e-9 and abs(gq[0] - (gd[0] + 2 * gd[1] + gd[2])) < 1e-9, "the two models of 277.a give the same Gram matrix")
    theta2 = gd[0]
    require(1572859 / 250000 <= theta2 <= 2099977 / 250000 and abs(theta2 - 7.0814226324) < 1e-9, "P02 mass interval contains ||theta||^2 = 7.0814226324")
    require(theta2 / 9 < 1 < theta2 / 4 and float(m5) / 9 < 1 < float(m5) / 4, "the least integer scale is n = 3 on both curves")
    det = gd[0] * gd[2] - gd[1] ** 2
    k_00 = gd[2] / det  # P = (0, 0), parameter x: evaluation vector (1, 0)
    k_w = (gd[0] + 2 * gd[1] + gd[2]) / det  # Weierstrass point, parameter y: evaluation vector (1, -1)
    require(abs(k_w - gq[0] / (gq[0] * gq[2] - gq[1] ** 2)) < 1e-9, "K_W from the (omega, U omega) basis")
    require(abs(k_00 - 0.1516628250) < 1e-9 and abs(k_w - 0.2118293956) < 1e-9, "Bergman values")
    require(k_w < 25 / (16 * math.pi) and k_00 < 9 / math.pi, "both proven m = 1 mass bounds hold and neither is sharp")
    res["mass"] = {"theta_sq": theta2, "gram_theta_xtheta": [gd[0], gd[1], gd[2]], "M5": float(m5), "control_omega_sq": float(w5),
                   "least_integer_scale": 3, "bergman_at_0_0": k_00, "bergman_at_weierstrass": k_w,
                   "bound_module81": 9 / math.pi, "bound_p02": 25 / (16 * math.pi)}

    # ---- FormsLe ----
    # I = int_0^inf r^3 / P(r) dr > 4/25 by exact lower Riemann sums (r = 1/s on [1, inf))
    pr = lambda r: 4 * r ** 5 + 8 * r ** 3 + 8 * r ** 2 + 4 * r + 1
    ps = lambda s: 4 + 8 * s ** 2 + 8 * s ** 3 + 4 * s ** 4 + s ** 5
    ncell = 600
    lower = Fraction(0)
    for k in range(ncell):
        r0, r1 = Fraction(k, ncell), Fraction(k + 1, ncell)
        lower += (r0 ** 3 / pr(r1) + 1 / ps(r1)) / ncell
    require(lower > Fraction(4, 25), "int_0^inf r^3/P(r) dr > 4/25")
    i_num = mpmath.quad(lambda r: r ** 3 / pr(r), [0, 1, mpmath.inf])
    p02_frac = Fraction(21818785613099409, 135713000000000000)
    require(Fraction(4, 25) < p02_frac < lower and float(lower) < float(i_num) and abs(float(i_num) - 0.1633520966) < 1e-9, "P02 lower bound for the integral")
    require(4 * math.pi * float(i_num) < 1 / k_w, "angular bound is below the exact minimum 1/K_W")
    thr_p02 = math.log(5 / (4 * math.sqrt(math.pi)))
    thr_w, thr_00 = 0.5 * math.log(k_w), 0.5 * math.log(k_00)
    require(abs(thr_p02 + 0.3492213916) < 1e-9 and thr_w < thr_p02 and abs(thr_w + 0.7759870331) < 1e-9, "target m = 1 at the Weierstrass point")
    require(thr_00 < 0.5 * math.log(9 / math.pi) and abs(thr_00 + 0.9430477394) < 1e-9, "target m = 1 at (0, 0)")
    thr_c1 = -0.5 * math.log(float(m5)) - math.log(10)
    thr_c2 = -math.log(float(m5)) - math.log(10)
    require(abs(thr_c1 + 3.0160476752) < 1e-9, "control m = 1 threshold")
    rho0 = float(lo0)
    sub = lambda m: -m * math.log(math.sqrt(math.pi) * rho0)
    require(thr_p02 < sub(1) < 0 and abs(sub(1) + 0.2653375) < 1e-6, "subharmonic bound -m log(sqrt(pi) rho_0)")
    require(-math.log(3) < thr_w and -math.log(30) < thr_c1 and -2 * math.log(3) - math.log(10) < thr_c2, "lower families lie below the thresholds")
    res["forms_le"] = {"target_m1_p02": thr_p02, "target_m1_exact_numeric": thr_w, "target_m1_at_0_0_exact_numeric": thr_00,
                       "target_m1_at_0_0_module81": 0.5 * math.log(9 / math.pi), "target_subharmonic_per_m": sub(1),
                       "control_m1_exact": thr_c1, "control_m2_exact": thr_c2, "integral_lower_exact": float(lower), "integral": float(i_num)}

    # ---- reduction at 277 ----
    p = 277
    um = sp.symbols("U")
    fac = sp.Poly(4 * (um - 84) * (um + 12) ** 2 * (um ** 2 + 60 * um - 70), um, modulus=p)
    require(fac == sp.Poly(qu.subs(us, um), um, modulus=p), "Q mod 277")
    cub = sp.Poly((um - 84) * (um ** 2 + 60 * um - 70), um, modulus=p)
    require(sp.gcd(cub, cub.diff()).degree() == 0 and cub.eval(-12) % p != 0, "the residual cubic is squarefree and prime to U + 12")
    x0, y0 = 22, 101
    h0 = x0 ** 3 + x0 ** 2 + x0 + 1
    f0 = y0 * y0 + h0 * y0 + x0 * x0 + x0
    fx0, fy0 = (3 * x0 * x0 + 2 * x0 + 1) * y0 + 2 * x0 + 1, 2 * y0 + h0
    require(f0 == 277 * 4106 and f0 % (p * p) != 0 and fx0 % p == 0 and fy0 % p == 0, "node (22, 101), regular total space")
    hess = ((6 * x0 + 2) * y0 + 2, 3 * x0 * x0 + 2 * x0 + 1, 2)
    require(hess == (13536, 1497, 2) and (hess[0] * hess[2] - hess[1] ** 2) % p == 124, "Hessian and its determinant mod 277")
    require(((hess[0] // 2) % p, hess[1] % p) == (120, 112) and (112 * 112 - 4 * 120) % p == 153, "tangent cone 120 X^2 + 112 XY + Y^2")
    require(pow(153, (p - 1) // 2, p) == p - 1, "153 is a nonsquare mod 277: the node is nonsplit")
    res["reduction_277"] = {"node": [22, 101], "tangent_cone_disc": 153, "split": False}
    return res


# --------------------------------------------------------------------------
# Stage p03: constant towers, the exponent 160, the pole window
# --------------------------------------------------------------------------
LEAN_DIR = "statements_only/statements_only"
LEAN_FRAGMENTS = {
    "AbcInequalityRelative.lean": [
        "RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))",
    ],
    "AbcInequalityFields.lean": [
        "(2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)",
        "(2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)",
    ],
    "EffectiveSubspace.lean": [
        "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))",
    ],
    "FueterPolyaConjecture.lean": [
        "let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)",
        "let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)",
        "let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)",
        "let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2",
        "100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100",
        "def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)",
    ],
    "EffectiveFaltingsCosets.lean": [
        "(k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)",
    ],
}


def comparison_constant(b, n, k):
    """FueterPolyaConjecture.comparisonConstant, with the intermediate values."""
    e = 100 * (b + 1) * k * (10 ** 4 * b ** 2 * (2 * b) ** b * k + 1)
    ab = 4 * n * (5 + (b + 2) * e + 2 * b)
    h = (3 ** (25 + b) * e ** (b + 2)) ** (8 * n ** 2)
    y = 7 * n * h * b * e ** 3 * ab ** 2
    return 100 * b * n * e ** 3 * ab * y ** (2 * b) + 100, (e, ab, h, y)


def laurent_power(c, e, top):
    """z^e (1 + c z^3)^e as {exponent: coefficient}, exponents at most top."""
    out, coef, j = {}, Fraction(1), 0
    while e + 3 * j <= top:
        if coef:
            out[e + 3 * j] = coef
        coef = coef * (e - j) / (j + 1) * c
        j += 1
    return out


def stage_p03():
    res = {}
    # ---- the released literals ----
    root = Path(__file__).resolve().parents[2] / LEAN_DIR
    seen = 0
    for name, fragments in LEAN_FRAGMENTS.items():
        path = root / name
        if path.is_file():
            text = path.read_text(encoding="utf-8")
            require(all(frag in text for frag in fragments), f"{name}: a released literal is not where it was read")
            seen += len(fragments)
    res["lean_literals_checked"] = seen

    # ---- factorial budgets ----
    fact = math.factorial
    for d in range(1, 7):
        for n in range(4):
            q = fact(d + 3) ** 80 * (n + 2)
            h_all = fact(d + 3) ** (80 * (d + 1)) * (n + 2) ** (d + 1)
            h_fix = fact(d + 3) ** 160 * (n + 2) ** 2
            require(h_all == q ** (d + 1) and h_fix == q ** 2 and h_all >= h_fix and (h_all == h_fix) == (d == 1), "H_all = Q^(d+1), H_fix = Q^2")
    f, m = 24, 2
    q = f ** 80 * m
    h160, h159, hcube = f ** 160 * m ** 2, f ** 159 * m ** 2, f ** 160 * m ** 3
    require(q == 2 ** 241 * 3 ** 80 and h160 == 2 ** 482 * 3 ** 160 and h159 == 2 ** 479 * 3 ** 159 and hcube == 2 ** 483 * 3 ** 160, "factorizations at (d, n) = (1, 0)")
    require((q.bit_length(), h160.bit_length(), h159.bit_length(), hcube.bit_length()) == (368, 736, 732, 737), "bit lengths 368, 736, 732, 737")
    require(math.isqrt(h160) == q and math.isqrt(h159) ** 2 != h159 and math.isqrt(hcube) ** 2 != hcube, "only the 160-budget is a square")
    # The same budget from an asymmetric rank-height pair: the factorization does not identify a mechanism.
    require((f ** 79 * m) * (f ** 81 * m) == h160, "79 + 81 gives the same budget as 80 + 80")
    res["budget"] = {"q_bits": 368, "H160_bits": 736, "H159_bits": 732, "Hcube_bits": 737, "mechanism_for_160": "none: OPEN"}

    # ---- comparisonConstant ----
    bits = {args: comparison_constant(*args)[0].bit_length() for args in ((1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2), (4, 2, 2))}
    require(list(bits.values()) == [2050, 5611, 7194, 2174, 75519], "bit lengths of comparisonConstant")
    c111, inner = comparison_constant(1, 1, 1)
    require([v.bit_length() for v in inner] == [22, 26, 857, 976], "intermediate bit lengths at (1, 1, 1)")
    require(all(comparison_constant(*a)[0] == 100 for a in ((0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 0, 0))), "a zero argument gives 100")
    grid = [(b, n, k) for b in (1, 2) for n in (1, 2) for k in (1, 2)]
    require(all(comparison_constant(b + db, n + dn, k + dk)[0] > comparison_constant(b, n, k)[0] for b, n, k in grid for db, dn, dk in ((1, 0, 0), (0, 1, 0), (0, 0, 1))), "strictly increasing in each argument")
    dec = str(c111)
    require(len(dec) == 617 and hashlib.sha256(dec.encode()).hexdigest() == "bc20674b0c7962fbbf5ee91e33d5ef6c4fce5138c10e2185824dc17bb19930e5", "comparisonConstant(1,1,1): 617 digits and its digest")
    require(len(str(24 ** 160)) == 221, "24^160 has 221 digits")
    res["comparison_constant_bits"] = {"_".join(map(str, k)): v for k, v in bits.items()}

    # ---- subspace signature against the abc budget ----
    def s_single(rho, r_forms, d, t):
        return (16 * (rho + r_forms + 1)) ** (3 * rho + 70) * (d + 1) ** 7 * (t + 1) ** 6 * (((d + 1) * (t + 1)).bit_length()) ** 7

    require(all(v.bit_length() == math.floor(math.log2(v)) + 1 for v in (2, 3, 4, 7, 8)), "Nat.log 2 v + 1 is the bit length")
    require(Fraction(s_single(2, 2, 1, 1), s_single(2, 2, 1, 0)) == Fraction(2187, 2), "singleBound precision ratio 2187/2")
    require(Fraction(f ** 160 * 3 ** 2, f ** 160 * 2 ** 2) == Fraction(9, 4) != Fraction(2187, 2), "abc precision ratio 9/4")
    require(s_single(2, 2, 1, 0).bit_length() == 495 and h160 > s_single(2, 2, 1, 0), "bit length 495 of the subspace exponent")

    # ---- pole window ----
    for g in range(1, 21):
        gens = range(2 * g, 4 * g)
        reach = {0}
        for _ in range(4):
            reach |= {a + b for a in reach for b in gens if a + b <= 9 * g}
        require(all(v in reach for v in range(2 * g, 9 * g + 1)), "[2g, 4g-1] generates every integer from 2g on")
        short = range(2 * g, 4 * g - 1)
        require(4 * g - 1 not in short and all(a + b != 4 * g - 1 for a in short for b in short), "[2g, 4g-2] misses 4g-1")
        require(all(a + b >= 4 * g for a in gens for b in gens), "every generator in [2g, 4g-1] is indispensable")

    # ---- archimedean counterexample: orders 2 and 3 bounded, no bounded monic order 4 ----
    eps, c = Fraction(1, 1000), Fraction(3, 10)
    require(64 * eps ** 3 == Fraction(1, 15625000), "discriminant of y^2 = x^3 - eps x")
    top = 60
    xser = laurent_power(c, -2, top)
    # y = t^-3 sqrt(1 - eps t^4) = sum_k s_k eps^k t^(4k-3), sqrt(1-u) = sum s_k u^k
    sk, k = [Fraction(1)], 0
    while 4 * (k + 1) - 3 <= top:
        k += 1
        sk.append(sk[-1] * (Fraction(1, 2) - (k - 1)) / k * -1)
    require(all(s < 0 for s in sk[1:]) and sk[1] == Fraction(-1, 2), "sqrt(1-u) has negative nonconstant coefficients")
    yser = {}
    for k, s in enumerate(sk):
        for e, v in laurent_power(c, 4 * k - 3, top).items():
            yser[e] = yser.get(e, 0) + s * eps ** k * v
    require(min(xser) == -2 and xser[-2] == 1 and min(yser) == -3 and yser[-3] == 1, "x and y are monic of orders 2 and 3")
    require(all(abs(v) <= 1 for v in xser.values()), "every coefficient of x is at most one")
    ybound = Fraction(9, 10) + Fraction(28561, 3430000)
    require(ybound == Fraction(3115561, 3430000) < 1 and (1 - c) ** -3 * eps * (1 + c) ** 4 == Fraction(28561, 3430000), "bound 3115561/3430000")
    require(all(abs(v) <= ybound for e, v in yser.items() if e != -3), "every nonleading coefficient of y is below the bound")
    # all orders: (j+1) c^j and binom(j+2, 2) c^j decrease, l^1 norm of the elliptic correction
    require(all(c * Fraction(j + 2, j + 1) < 1 and c * Fraction(j + 3, j + 1) < 1 for j in range(1, 400)) and 3 * c == Fraction(9, 10), "coefficient ratios below one")
    # curve identity through a truncation
    def lmul(s1, s2, cut):
        out = {}
        for e1, v1 in s1.items():
            for e2, v2 in s2.items():
                if e1 + e2 <= cut:
                    out[e1 + e2] = out.get(e1 + e2, 0) + v1 * v2
        return out

    cut = 24
    y2, x2 = lmul(yser, yser, cut), lmul(xser, xser, cut + 2)
    x3 = lmul(x2, xser, cut)
    resid = {e: y2.get(e, 0) - x3.get(e, 0) + eps * xser.get(e, 0) for e in set(y2) | set(x3) | {e for e in xser if e <= cut}}
    require(not any(resid.values()), "y^2 = x^3 - eps x in the z-expansion")
    require(x2[-4] == 1 and x2[-1] == Fraction(-6, 5) == -4 * c, "[z^-1] x^2 = -6/5")
    require(xser.get(-1, 0) == 0 and yser.get(-1, 0) == 0, "x, y and 1 have no z^-1 term")
    require(all(e % 3 == 1 for e in xser) and all(e % 3 == 0 or e >= 1 for e in yser), "no lower-order correction can reach z^-1")
    res["pole_window"] = {"curve": "y^2 = x^3 - x/1000, t = z(1 + 3 z^3/10)", "forced_coefficient": [-6, 5],
                          "y_nonleading_bound": [3115561, 3430000], "orders_checked": top}
    return res


# --------------------------------------------------------------------------
# Stage p04: carrying sweep (hindsight filter: every item is a control, nothing new)
# --------------------------------------------------------------------------
P04_TABLE = {
    2: {5: "2|2", 7: "2|1,1", 11: "1,1|2", 13: "1,1|2", 17: "1,1|1,1", 19: "2|2", 23: "1,1|2", 29: "2|2", 31: "1,1|2", 37: "2|1,1", 41: "1,1|2"},
    3: {5: "3|1,2*", 7: "3|1,2*", 11: "1,1,1|1,2*", 13: "3|1,2*", 17: "3|1,2*", 19: "3|1,2*", 23: "3|1,2*", 29: "3|1,2*", 31: "3|1,2*", 37: "3|1,2*", 41: "1,1,1|1,2*"},
    4: {5: "2*,2*|2*,2*", 7: "2*,2*|1,1,2", 11: "1,1,2|2*,2*", 13: "1,1,2|2*,2*", 17: "1,1,2|1,1,2", 19: "2*,2*|2*,2*", 23: "1,1,2|2*,2*", 29: "2*,2*|2*,2*", 31: "1,1,2|2*,2*", 37: "2*,2*|1,1,2", 41: "1,1,2|2*,2*"},
}


def factor_binomial(d, q, p):
    """Irreducible factors (monic, low degree first) of X^d - q modulo p, for d <= 4 and p prime to dq."""
    poly = [(-q) % p] + [0] * (d - 1) + [1]
    factors = []
    for r in range(p):
        if pow(r, d, p) == q % p:
            quo, rem = pdivmod(poly, [(-r) % p, 1], p)
            require(rem == [0], "root division")
            poly = quo
            factors.append([(-r) % p, 1])
    deg = len(poly) - 1
    if deg in (2, 3):
        factors.append(poly)
    elif deg == 4:
        split = None
        for u in range(p):
            for w in range(p):
                quo, rem = pdivmod(poly, [w, u, 1], p)
                if not any(rem):
                    split = ([w, u, 1], quo)
                    break
            if split:
                break
        factors.extend(split if split else [poly])
    else:
        require(deg == 0, "unexpected cofactor")
    require(sum(len(f) - 1 for f in factors) == d, "degrees add up")
    return sorted(factors, key=len)


def frobenius_pair_rank(h, p):
    """Rank over F_p of the two rows lambda and lambda o Frobenius, lambda = constant coefficient."""
    fdeg = len(h) - 1
    if fdeg == 1:
        return 1
    xp = pmod_pow([0, 1] + [0] * (fdeg - 2), p, h, p)
    row, cur = [], [1] + [0] * (fdeg - 1)
    for _ in range(fdeg):
        row.append(cur[0])
        cur = pmod_mul(cur, xp, h, p)
    require(row[0] == 1, "Frobenius fixes one")
    return 2 if any(row[1:]) else 1


def stage_p04():
    res = {}
    primes_q = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    comps, indep = 0, {2: 0, 3: 0, 4: 0}
    for d in (2, 3, 4):
        for q in primes_q:
            cells = []
            for ell in (43, 47):
                parts = []
                for h in factor_binomial(d, q, ell):
                    rank = frobenius_pair_rank(h, ell)
                    parts.append(f"{len(h) - 1}{'*' if rank == 2 else ''}")
                    comps += 1
                    indep[d] += rank == 2
                cells.append(",".join(parts))
            require("|".join(cells) == P04_TABLE[d][q], f"P04 table row (d, q) = ({d}, {q})")
    require(len(primes_q) * 3 == 33 and comps == 121 and indep == {2: 0, 3: 11, 4: 26} and sum(indep.values()) == 37, "33 fields, 121 components, 37 independent pairs")
    require(comps * 9 == 1089, "1089 coordinate checks")
    # coordinate carriers: D_individual = ell^(m d), D_common = D_individual^r (the rank cap of B168), so the
    # ratio is ell^(m d (r - 1)), largest at (d, r, m, ell) = (4, 4, 3, 47)
    best = max((ell ** (m * d * (r - 1)), d, r, m, ell) for d in (2, 3, 4) for r in (2, 3, 4) for m in (1, 2, 3) for ell in (43, 47))
    require(best == (47 ** 36, 4, 4, 3, 47), "largest coordinate ratio 47^36")
    # extremal Frobenius row: Q(5^(1/3)), ell = 47, h = X^2 - 8X + 17
    ell = 47
    facs = factor_binomial(3, 5, ell)
    require([len(h) - 1 for h in facs] == [1, 2] and facs[1] == [17, (-8) % ell, 1], "X^3 - 5 = (X - a)(X^2 - 8X + 17) mod 47")
    require(pow(-4, (ell - 1) // 2, ell) == ell - 1, "discriminant -4 is a nonsquare mod 47")
    rmat = [[1, 0, -17], [0, 1, 8]]
    phi = [[1, 8], [0, -1]]
    require([[sum(phi[i][k] * phi[k][j] for k in range(2)) for j in range(2)] for i in range(2)] == [[1, 0], [0, 1]], "Phi^2 = 1")
    arow = rmat[0]
    crow = [sum(phi[0][k] * rmat[k][j] for k in range(2)) for j in range(3)]
    require(arow == [1, 0, -17] and crow == [1, 8, 47], "rows A and C")
    require((arow[0] * crow[1] - arow[1] * crow[0]) % ell != 0, "A and C are independent mod 47")
    bases = {"A": [[47, 0, 17], [0, 1, 0], [0, 0, 1]], "C": [[47, 39, 0], [0, 1, 0], [0, 0, 1]], "AC": [[47, 0, 17], [0, 47, 39], [0, 0, 1]]}
    det3 = lambda mm: (mm[0][0] * (mm[1][1] * mm[2][2] - mm[1][2] * mm[2][1]) - mm[0][1] * (mm[1][0] * mm[2][2] - mm[1][2] * mm[2][0])
                       + mm[0][2] * (mm[1][0] * mm[2][1] - mm[1][1] * mm[2][0]))
    cols = lambda mm: [[mm[i][j] for i in range(3)] for j in range(3)]
    dot = lambda r, v: sum(a * b for a, b in zip(r, v))
    require(all(dot(arow, v) % ell == 0 for v in cols(bases["A"])) and det3(bases["A"]) == 47, "carrier of A")
    require(all(dot(crow, v) % ell == 0 for v in cols(bases["C"])) and det3(bases["C"]) == 47, "carrier of C")
    require(all(dot(arow, v) % ell == 0 and dot(crow, v) % ell == 0 for v in cols(bases["AC"])) and det3(bases["AC"]) == 2209, "common carrier")
    mac = bases["AC"]
    g1 = math.gcd(*[v for r in mac for v in r])
    minors = [mac[i][k] * mac[j][l] - mac[i][l] * mac[j][k] for i, j in itertools.combinations(range(3), 2) for k, l in itertools.combinations(range(3), 2)]
    g2 = math.gcd(*minors)
    require((g1, g2 // g1, det3(mac) // g2) == (1, 47, 47), "Smith invariants (1, 47, 47)")
    # Minkowski Gram matrix of the power basis of Q(q^(1/d)): diag(d q^(2i/d)), determinant d^d q^(d-1)
    for d in (2, 3, 4):
        zeta = cmath.exp(2j * math.pi / d)
        require(all(abs(sum(zeta ** (k * (i - j)) for k in range(d)) - (d if i == j else 0)) < 1e-12 for i in range(d) for j in range(d)), "root-of-unity orthogonality")
        require(sum(Fraction(2 * i, d) for i in range(d)) == d - 1, "exponent of q in the determinant")
    # dyadic rounding in 1/m + m/s^2
    for s in range(1, 9):
        for m in range(1, 17):
            require(Fraction(1, m) + Fraction(m, s * s) - Fraction(2, s) == Fraction((m - s) ** 2, m * s * s), "rounding excess identity")
    require(Fraction(1, 16) + Fraction(16, 64) - Fraction(2, 8) == Fraction(64, 1024) and (Fraction(1, 16) + Fraction(16, 64)) / Fraction(2, 8) == Fraction(5, 4), "s = 8, m = 16: overhead 5/4")
    require(Fraction(1, 2) * (2 + Fraction(1, 2)) == Fraction(5, 4) and (Fraction(1, 2) * 3) ** 2 / 2 == Fraction(9, 8), "dyadic overheads 5/4 and 3/(2 sqrt 2)")
    # R1 barrier with dyadic m: c >= kappa sqrt(x)/(2K) and m <= 4 K sqrt(x)/kappa give c >= kappa^2 m/(8 K^2)
    for kap, kk, sx in ((Fraction(1, 200), Fraction(3), Fraction(10 ** 4)), (Fraction(1, 7), Fraction(5, 2), Fraction(81))):
        require(kap * sx / (2 * kk) == kap ** 2 / (8 * kk ** 2) * (4 * kk * sx / kap), "dyadic coefficient kappa^2/(8K^2)")
    res.update(fields=33, components=comps, independent_pairs=sum(indep.values()), largest_ratio="47^36",
               common_smith=[1, 47, 47], new_items=0, verdict="controls reproduce B164-B168, B225, B238")
    return res


# --------------------------------------------------------------------------
# Stage p05: the Spec Z candidate matrix (controls behind the five rows and Test C)
# --------------------------------------------------------------------------
def ec_add_11a1(p1, p2):
    """Group law on y^2 + y = x^3 - x^2 - 10x - 20 over Q; None is the origin."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    (x1, y1), (x2, y2) = p1, p2
    if x1 == x2 and y1 + y2 + 1 == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 - 2 * x1 - 10) / (2 * y1 + 1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + 1 - x1 - x2
    return x3, -(lam * (x3 - x1) + y1) - 1


def minors_gcd(mat, size):
    n = len(mat)
    vals = []
    for rows in itertools.combinations(range(n), size):
        for cols in itertools.combinations(range(n), size):
            sub = sp.Matrix([[mat[i][j] for j in cols] for i in rows])
            vals.append(int(sub.det()))
    return math.gcd(*vals)


def rank_mod(mat, p):
    m = [[v % p for v in row] for row in mat]
    rank, rows, cols = 0, len(m), len(m[0])
    for c in range(cols):
        piv = next((r for r in range(rank, rows) if m[r][c]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][c], -1, p)
        m[rank] = [v * inv % p for v in m[rank]]
        for r in range(rows):
            if r != rank and m[r][c]:
                fac = m[r][c]
                m[r] = [(a - fac * b) % p for a, b in zip(m[r], m[rank])]
        rank += 1
    return rank


def stage_p05():
    res = {}
    fr = Fraction
    curve = lambda x, y: y * y + y - (x ** 3 - x * x - 10 * x - 20)
    pts = [(5, 5), (5, -6), (16, 60), (16, -61)]
    require(all(curve(x, y) == 0 for x, y in pts), "the four points lie on 11a1")
    # They are exactly the nonzero multiples of a point of order five.
    base = (fr(5), fr(5))
    mult, cur = [], base
    for _ in range(4):
        mult.append(cur)
        cur = ec_add_11a1(cur, base)
    require(cur is None and sorted((int(x), int(y)) for x, y in mult) == sorted(pts), "the points are the nonzero 5-torsion")
    # All four reduce to the node (5, 5) of the fibre at 11.
    require(all((x - 5) % 11 == 0 and (y - 5) % 11 == 0 for x, y in pts), "all four points reduce to (5, 5) mod 11")
    require((3 * 25 - 2 * 5 - 10) % 11 == 0 and (2 * 5 + 1) % 11 == 0 and curve(5, 5) % 11 == 0, "(5, 5) is the singular point mod 11")
    mat = [[1, x, y, x * y] for x, y in pts]
    require(mat == [[1, 5, 5, 25], [1, 5, -6, -30], [1, 16, 60, 960], [1, 16, -61, -976]], "evaluation matrix")
    det = int(sp.Matrix(mat).det())
    require(det == -161051 == -(11 ** 5), "det = -11^5")
    d1, d2, d3 = minors_gcd(mat, 1), minors_gcd(mat, 2), minors_gcd(mat, 3)
    require([d1, d2 // d1, d3 // d2, abs(det) // d3] == [1, 11, 11, 1331], "Smith form diag(1, 11, 11, 1331)")
    require(rank_mod(mat, 11) == 1 and all(rank_mod(mat, p) == 4 for p in (2, 3, 5, 7, 13, 17)), "rank 1 mod 11, rank 4 elsewhere")
    # The inference drawn from it is void. In the rank test of B239 a relation is forced only when the local
    # modulus exceeds the archimedean bound of the same rows. Here the modulus 11^5 is far below the Hadamard
    # bound, the margin is negative, no rank loss is forced or expected, and the outcome is the same for every
    # candidate: Test C separates no two rows of the matrix.
    had_sq = 1
    for rowv in mat:
        had_sq *= sum(val * val for val in rowv)
    require(had_sq == 676 * 962 * 925457 * 956554 and det * det * 10 ** 7 < had_sq, "Test C: the modulus 11^5 is below the Hadamard bound")
    margin = 0.5 * (math.log(det * det) - math.log(had_sq))
    require(-8.5 < margin < -8.4, "Test C: negative margin")
    res["test_c"] = {"det": det, "smith": [1, 11, 11, 1331], "rank_mod_11": 1, "margin": margin, "separates_rows": False}

    # prompt controls
    s = sp.symbols("s", nonzero=True)
    jac = 3 * s ** 2
    def row(f, n):
        for _ in range(n):
            f = sp.diff(f, s) / jac
        return f
    wmat = sp.Matrix(4, 4, lambda i, j: row(s ** j, i))
    require(sp.simplify(wmat.det() * jac ** 6) == 12, "derivative rows change by the sixth power of the Jacobian")
    require(sp.diag(2, 14).det() == 28 and sp.Matrix([[3, 1], [2, 3]]).det() == 7 and 28 % 7 == 0 and 28 % 49 != 0, "single different in Q(sqrt 7)")
    # signed traces on 11a1
    def count(p):
        return 1 + sum(1 for x in range(p) for y in range(p) if curve(x, y) % p == 0)
    require((count(5), count(7)) == (5, 10) and (5 + 1 - count(5), 7 + 1 - count(7)) == (1, -2), "a_5 = 1, a_7 = -2")
    # oriented five-cycles of the A5 quintic
    u = sp.symbols("u")
    quintic = [3, 13, -15, -18, -1, 1]  # low degree first
    fpoly = sum(cf * u ** i for i, cf in enumerate(quintic))
    require(sp.discriminant(fpoly, u) == 1760557681 == 41959 ** 2, "disc = 41959^2")
    signs = []
    for p in (5, 7):
        modp = [cf % p for cf in quintic]
        require(sp.Poly(fpoly, u, modulus=p).is_irreducible, "the quintic is irreducible mod p")
        conj = [[0, 1, 0, 0, 0]]
        for _ in range(4):
            conj.append(pmod_pow(conj[-1], p, modp, p))
        require(pmod_pow(conj[-1], p, modp, p) == conj[0], "Frobenius has order five")
        vand = [1, 0, 0, 0, 0]
        for i in range(5):
            for j in range(i + 1, 5):
                vand = pmod_mul(vand, [(a - b) % p for a, b in zip(conj[i], conj[j])], modp, p)
        require(vand[1:] == [0, 0, 0, 0] and vand[0] * vand[0] % p == 1760557681 % p, "the oriented Vandermonde lies in F_p")
        signs.append("+" if vand[0] == 41959 % p else "-")
        require(vand[0] == 1, "V_p = 1")
    require(signs == ["-", "+"], "orientation signs (-, +) at 5 and 7")
    # chi_3 = Ind(C5, lambda) - Ind(A4, 1) - Ind(D5, 1) + 2 on the classes 1, (2,2), 3, 5A, 5B, in Q(sqrt 5)
    half = fr(1, 2)
    chi3 = [(3, 0), (-1, 0), (0, 0), (half, half), (half, -half)]
    ind_c5 = [(12, 0), (0, 0), (0, 0), (-half, half), (-half, -half)]
    ind_a4 = [5, 1, 2, 0, 0]
    ind_d5 = [6, 2, 0, 1, 1]
    require(all((ind_c5[i][0] - ind_a4[i] - ind_d5[i] + 2, ind_c5[i][1]) == chi3[i] for i in range(5)), "Artin induction identity of B214")
    sizes = [1, 15, 20, 12, 12]
    norm = sum(sz * (a * a + 5 * b * b) for sz, (a, b) in zip(sizes, chi3))
    require(sum(sizes) == 60 and norm == 60, "chi_3 is irreducible")
    # B180 counterfeit, in Z[phi] with elements a + b sqrt 5 written as pairs:
    # L_pm = 1 pm sqrt5 T + 11 T^2, Q_pm = 1 - 11^m phi_pm T^(2m) + 11^(2m) T^(4m).
    r5 = lambda x, y: (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    lp, lm = [(1, 0), (0, 1), (11, 0)], [(1, 0), (0, -1), (11, 0)]
    prod = [(0, 0)] * 5
    for i, x in enumerate(lp):
        for j, y in enumerate(lm):
            z = r5(x, y)
            prod[i + j] = (prod[i + j][0] + z[0], prod[i + j][1] + z[1])
    require(prod == [(1, 0), (0, 0), (17, 0), (0, 0), (121, 0)], "L_+ L_- = 1 + 17 T^2 + 121 T^4")
    phi_p, phi_m = (half, half), (half, -half)
    require((phi_p[0] - phi_m[0], phi_p[1] - phi_m[1]) == (0, 1) and r5(phi_p, phi_m) == (-1, 0), "phi_+ - phi_- = sqrt 5, so Q_+ - Q_- = -11^m sqrt5 T^(2m)")
    # A common root of L_+ and Q_- would give z^(2m) + z^(-2m) = phi_-, with (z + 1/z)^2 = 5/11; the left side is rational.
    s2 = fr(5, 11)
    cheb = [fr(2), s2 - 2]
    for _ in range(6):
        cheb.append((s2 - 2) * cheb[-1] - cheb[-2])
    require(cheb[1] == fr(-17, 11) and all(abs(c) <= 2 for c in cheb) and all(4 * (c - half) ** 2 != 5 for c in cheb), "no cancellation between L_pm and Q_mp for m <= 7")
    # pricing
    require((5 - 1) + (7 - 1) + 4 * 5 // 2 == 20 > 16 == 4 ** 2 and 10 + 4 == 14 and 7 <= 16 <= 28, "pricing 20 > 16 at m = 4, x = 7")
    res["controls"] = {"a5": 1, "a7": -2, "orientation": signs, "disc_sqrt": 41959, "price": [20, 16]}

    # Three-Pillar scores (Diophantine / analytic / geometric), each 0..3, pass = (3, 3, 3)
    scores = {
        "habiro_q_de_rham": (0, 1, 1),
        "condensed_liquid": (1, 0, 0),
        "big_witt_lambda": (1, 1, 1),
        "fargues_fontaine_multi_leg": (0, 1, 1),
        "adelic_isdisc_germs": (2, 0, 1),
    }
    require(all(max(v) <= 2 and min(v) < 3 for v in scores.values()) and not any(v == (3, 3, 3) for v in scores.values()), "no row passes the filter")
    require(all(sum(v) <= sum((2, 1, 2)) for v in scores.values()), "no row improves on the Wave 12 common object (2, 1, 2)")
    res["three_pillar"] = {k: list(v) for k, v in scores.items()}
    res["rows_passing"] = 0
    return res


# --------------------------------------------------------------------------
# Stage p06: dimension two, E0 x E0 and its Kummer surface
# --------------------------------------------------------------------------
def stage_p06():
    res = {}
    fr = Fraction
    # H(u) = (1 + sqrt(1 + 8u))/2, H^2 = H + 2u, h_n = (-1)^(n-1) 2^n C_(n-1)
    nh = 40
    hs = [1] + [0] * nh
    for n in range(1, nh + 1):
        # coefficient of u^n in H^2 - H - 2u: 2 h_n + sum_{0<i<n} h_i h_(n-i) - h_n - 2 [n = 1]
        hs[n] = (2 if n == 1 else 0) - sum(hs[i] * hs[n - i] for i in range(1, n))
    require(all(hs[n] == (-1) ** (n - 1) * 2 ** n * catalan(n - 1) for n in range(1, nh + 1)), "h_n = (-1)^(n-1) 2^n C_(n-1)")
    sq = smul(hs, hs, nh)
    require(sq == sadd(nh, (1, 0, hs), (2, 1, [1])), "H^2 = H + 2u")
    # omega / dt = 1/(2H - 1) = (1 + 8 t^4)^(-1/2)
    tw = [2 * v for v in hs]
    tw[0] -= 1
    require(smul(tw, tw, nh) == [1, 8] + [0] * (nh - 1), "(2H - 1)^2 = 1 + 8u")
    # seeds: |mu|^4 = 1/8 at infinity, 1/2 above 2
    require(all(fr(abs(hs[n]), 8 ** n) == fr(catalan(n - 1), 4 ** n) <= fr(1, 4 * n) for n in range(1, nh + 1)), "infinite seed: C_(n-1)/4^n <= 1/(4n)")
    require(fr(hs[1] + 2, 8) == fr(1, 2) and fr(hs[1] + 2, 2) == 2, "exceptional coefficient b_(4,1) = 4")
    require(all(hs[n] % 2 ** n == 0 for n in range(1, nh + 1)), "above 2: signed Catalan integers")
    # necessity of the scale region
    require(all(catalan(n - 1) * n * (2 * n - 1) >= 4 ** (n - 1) for n in range(1, 200)), "C_(n-1) >= 4^(n-1)/(n(2n-1))")
    require(all(catalan(2 ** r - 1) % 2 == 1 for r in range(1, 9)), "C_(2^r - 1) is odd")
    require(all(vp(catalan(p ** r - 1), p) == 0 for p in (3, 5, 7, 11) for r in (1, 2, 3)), "C_(p^r - 1) is a p-adic unit")
    # full rectangular tail at r = 1/2, N = 4
    qq = fr(8) * fr(1, 8) * fr(1, 2) ** 4
    tail = (2 * qq ** 4 - qq ** 8) / (1 - qq) ** 2
    require(qq == fr(1, 16) and tail == fr(131071, 3774873600), "tail 131071/3774873600")
    inv_tw = sinv(tw, nh)  # omega / dt as a series in u = t^4
    require(inv_tw[1] == -4 and fr(inv_tw[1], 8) ** 2 == fr(1, 4), "[s1^4 s2^4] G = 1/4 at the infinite seeds")
    # mixed chart mu_i = 1/8, t_2 = mu_2 s_2 (1 + s_1/100) on |s_i| <= 2: |t_1| <= 1/4, |t_2| <= 51/200,
    # |H(u) - 1| <= sum |h_n| |u|^n <= 4 |u|, and the factor (1 + s_1/100)^-k is at most (50/49)^4.
    for rho in (fr(1, 4), fr(51, 200)):
        uu = rho ** 4
        partial = sum(abs(hs[n]) * uu ** n for n in range(1, nh + 1))
        require(partial + (8 * uu) ** (nh + 1) / (1 - 8 * uu) <= 4 * uu, "|H(u) - 1| <= 4|u| on the mixed chart")
    mixed = (1 + 6 * fr(1, 4) ** 4) * (1 + 6 * fr(51, 200) ** 4) * fr(50, 49) ** 4
    require(mixed <= fr(305, 294) ** 4 < 2, "mixed chart: every pole-cleared witness is below (305/294)^4 < 2")
    # resolution chart s = a^2, t = b/a: da ^ db = (1/2) ds ^ dt
    a, b = sp.symbols("a b", nonzero=True)
    jac = sp.Matrix([[sp.diff(a ** 2, a), sp.diff(a ** 2, b)], [sp.diff(b / a, a), sp.diff(b / a, b)]]).det()
    require(sp.simplify(jac) == 2, "ds ^ dt = 2 da ^ db")
    parity = {2: 0, 3: 1, 4: 0}  # x, -y, x^2 under [-1]
    descend = [(k1, k2) for k1 in (2, 3, 4) for k2 in (2, 3, 4) if (parity[k1] + parity[k2]) % 2 == 0]
    require(len(descend) == 5 and (3, 3) in descend, "five of the nine product witnesses are invariant")
    # masses
    mpmath.mp.dps = 30
    area = mpmath.gamma(mpmath.mpf(1) / 4) ** 4 / (8 * mpmath.sqrt(2) * mpmath.pi)
    # independent of the closed form: the lattice of dx/(2y) is square with side the real period
    period = mpmath.quad(lambda x: 1 / mpmath.sqrt(x ** 3 - 2 * x), [mpmath.sqrt(2), 2, 4, mpmath.inf])
    require(abs(period ** 2 - area) < mpmath.mpf("1e-12") and abs(area - mpmath.mpf("4.8614905138397865")) < mpmath.mpf("1e-15"), "area of E0 for dx/(2y)")
    require(fr(16, 5) ** 4 / (8 * 2 * 4) == fr(1024, 625) and fr(5) ** 4 / (8 * 1 * 3) == fr(625, 24), "rational bounds for the area")
    require(mpmath.mpf(1024) / 625 < area < mpmath.mpf(625) / 24 and fr(1024, 625) ** 2 / 2 == fr(524288, 390625) > 1, "1024/625 < A < 625/24")
    require(fr(625, 24) ** 2 / 32 ** 2 == fr(390625, 589824) < 1 and fr(390625, 589824) / 2 == fr(390625, 1179648), "c = 32^-m: masses below 390625/589824")
    mass_a, mass_s = area ** 2 / 1024, area ** 2 / 2048
    require(mass_a < 1 and mass_s < 1, "actual masses of 32^-m Omega^m")
    # no nonzero rational scalar lies in every local ball: v_2(c) >= m/2 and c integral elsewhere, but |c| <= A^-m < 1
    require(all(-(-m // 2) >= 1 for m in range(1, 9)) and area > mpmath.sqrt(2) > 1, "finite balls force |c| >= 1, mass forces |c| < 1")
    res["product"] = {"area": float(area), "mass_32": float(mass_a), "mass_32_kummer": float(mass_s),
                      "scale_region": {"infinite": "|mu|^4 <= 1/8", "above_2": "|mu|^4 <= 2", "odd": "|mu| <= 1"},
                      "pinned_T1_mu4": [6751, 2500]}
    require(OUR_M / fr(1, 8) > 21, "the prescribed linear seed is 21 times below the pinned T1 scale on each factor")

    # ---- CM graph (reproduces B239) ----
    xx, yy = sp.symbols("x y")
    lam = (sp.I * yy - yy) / (-xx - xx)
    xq = sp.expand(lam ** 2).subs(yy ** 2, xx ** 3 - 2 * xx)
    require(sp.cancel(sp.expand(xq * 2 * sp.I * xx - (xx ** 2 - 2))) == 0, "x([1+i]P) = (x^2 - 2)/(2 i x)")
    pts = [(fr(-1), fr(1)), (fr(2), fr(2)), (fr(9, 4), fr(-21, 8))]
    require(all(y * y == x ** 3 - 2 * x for x, y in pts), "the three points lie on E0")
    mat = []
    for i, (x, _) in enumerate(pts):
        scale = 16 if i == 2 else 1
        mat.append([int(scale * v) for v in (1, x * x, x * x - 2)])
    require(mat == [[1, 1, -1], [1, 4, 2], [16, 81, 49]], "evaluation matrix")
    smat = sp.Matrix(mat)
    require(smat.det() == 0 and smat.rank() == 2 and smat * sp.Matrix([2, -1, 1]) == sp.zeros(3, 1), "rank two, kernel (2, -1, 1)")
    c0, c1 = [r[0] for r in mat], [r[1] for r in mat]
    cross = (c0[1] * c1[2] - c0[2] * c1[1], c0[2] * c1[0] - c0[0] * c1[2], c0[0] * c1[1] - c0[1] * c1[0])
    require(cross == (17, -65, 3) and sum(v * v for v in cross) == 4523 and math.gcd(*cross) == 1, "primitive volume 4523")
    perms = list(itertools.permutations(range(3)))
    sign = lambda pm: (-1) ** sum(pm[i] > pm[j] for i in range(3) for j in range(i + 1, 3))
    terms = [sign(pm) * mat[0][pm[0]] * mat[1][pm[1]] * mat[2][pm[2]] for pm in perms]
    require(sum(terms) == 0, "Leibniz expansion of the vanishing determinant")
    require(sum(t for t in terms if t > 0) == 292 == -sum(t for t in terms if t < 0) and 292 <= 294 < 1105 == 5 * 13 * 17, "Leibniz groups 292")
    off = sp.Matrix([[1, 1, -1], [1, 4, 2], [16, 81, 0]])
    require(off.det() == -147, "off-graph control -147")
    res["cm_graph"] = {"rank": 2, "primitive_volume_sq": 4523, "off_graph_det": -147, "status": "reproduces B239"}
    res["literal_archive"] = "h0(mK) = 1 on both surfaces: IsGeneralType 2 fails, the archive predicate does not apply"
    return res


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
STAGES = [
    ("custody", stage_custody),
    ("p01", stage_p01),
    ("p02", stage_p02),
    ("p03", stage_p03),
    ("p04", stage_p04),
    ("p05", stage_p05),
    ("p06", stage_p06),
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


def stable(obj):
    """Round floats to ten significant digits so that the result digest does not depend on the last bits."""
    if isinstance(obj, float):
        return float(f"{obj:.10g}")
    if isinstance(obj, list):
        return [stable(v) for v in obj]
    if isinstance(obj, dict):
        return {k: stable(v) for k, v in obj.items()}
    return obj


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--archive", type=Path, default=None, help="source TAR; its SHA-256 is checked in stage custody")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    ground = str(sp.polys.domains.GROUND_TYPES)
    CONFIG["archive"] = args.archive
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
        done[name] = {"result": stable(json.loads(json.dumps(result))), "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done})
    runtime = time.perf_counter() - t_start
    results = {name: done[name]["result"] for name, _ in selected}
    digest = hashlib.sha256(json.dumps(results, sort_keys=True).encode()).hexdigest()
    summary = {
        "script": SCRIPT_NAME,
        "stage": args.stage,
        "ground_types": ground,
        "sha256": sha,
        "resumed": resumed,
        "results": results,
        "results_sha256": digest,
    }
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(
            f"PASS: {SCRIPT_NAME} | stage={args.stage} | ground={ground} | sha256={sha[:16]} | "
            f"results={digest[:16]} | runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB"
        )
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "p03", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["p03"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"], "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "p03", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    except TimeoutError as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)


