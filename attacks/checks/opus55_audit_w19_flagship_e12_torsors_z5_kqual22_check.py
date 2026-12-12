#!/usr/bin/env python3
"""Opus 5.5 cross-family audit verifier for the W18-W19 flagship Astra reports.

Audit: attacks/wave-19/opus55_audit_w19_flagship_e12_torsors_z5_kqual22.md
Pinned base: 7cf4cd524ce295cae0eeb751a5f4129eefae06a2 (read through `git show`).

Run (offline; numpy is required for the L-value and modular-symbol stages):
    uv run --offline --with sympy --with numpy python3 -B \
        attacks/checks/opus55_audit_w19_flagship_e12_torsors_z5_kqual22_check.py --selftest

Stages: custody, archive anchors, Block 1 (E^12 strata, curves, character theory,
Euler-product models), Block 2 (torsor/K3/Fermat/Bolza arithmetic, X4 integral model),
Block 3 (full Z5 census: Tate, isogeny classes, AGM areas, Sym^2 L-values,
modular degrees, modular-symbol optimality), Block 4 (implication register), privacy.
`--selftest` adds mutation controls; every mutated input must be rejected.
Independent of the audited Astra checkers: no code is imported from them.
"""
import argparse, cmath, hashlib, io, itertools, json, math, os, re, subprocess, sys, tarfile, time, types
from fractions import Fraction as Fr
from math import gcd, prod
try:
    import numpy as np
except ImportError:  # pragma: no cover
    sys.exit("numpy missing: run with `uv run --offline --with sympy --with numpy python3 -B ...`")
import sympy
import mpmath

PIN = "7cf4cd524ce295cae0eeb751a5f4129eefae06a2"
TAR = "attacks/wave-15r/statements_only.tar"
TAR_SIZE = 346624
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
REPORTS = {
    "attacks/wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md": ("0d94629", "3df670f4ff7360182cd4ad1c3ec52ba00fc591b794da721b38daf5522b679f61"),
    "attacks/wave-19/astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md": ("8d84bc4", "51183642269829a3ff091903960215b356eda94b4d13299179fe74ba02bb56c2"),
    "attacks/wave-19/astra_w19_weil_chatelet_torsors_and_open_endpoints.md": ("39e59bb", "03b6b33c0abd12c2fb0c932ba6da7381c1fd9382cc067fa0d8407d678ce3ea57"),
    "attacks/wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md": ("9816652", "be4bef5a1572669a133156b2726969a4952ec2fe0592179b8e7548e7788d1156"),
    "attacks/wave-18/astra_w18_geometric_core_collapse_and_polyval.md": ("422b460", "6f7c3557eaf8ccf3109a40c6d77966ef7df03dee68d319ee05cd7ccc28ea2bb3"),
    "attacks/wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md": ("46f55d9", "f607a81c2e6ed39ecc841da16ef8a06d0c437a25f3e6d54ad190379ce1fc85ca"),
}
Z5 = "attacks/wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md"
E12 = "attacks/wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md"
F13 = "attacks/wave-19/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink.md"
GEO = "attacks/wave-18/astra_w18_geometric_core_collapse_and_polyval.md"
ROOT = None
LOG = []


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def say(msg):
    LOG.append(msg)
    print(msg, flush=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(*args):
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    need(r.returncode == 0, "git " + " ".join(args[:2]) + " failed")
    return r.stdout


def pinned(path):
    return git("show", PIN + ":" + path)


def find_root():
    here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if os.path.isdir(os.path.join(here, ".git")) and os.path.exists(os.path.join(here, TAR)):
        return here
    r = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    need(r.returncode == 0, "not inside the repository")
    return r.stdout.strip()


# ============================================================================
# Elliptic-curve toolkit (written for this audit; Tate's algorithm after
# Cremona's formulation, Kraus/Cremona reduced models, Velu 2- and 3-isogenies,
# Cohen Alg. 7.4.7 AGM periods).
# ============================================================================
def vp(n, p):
    """p-adic valuation of a nonzero integer or Fraction."""
    if isinstance(n, Fr):
        return vp(n.numerator, p) - vp(n.denominator, p)
    n = int(n)
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def factor(n):
    n = abs(int(n))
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


def binv(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def cinv(a):
    b2, b4, b6, b8 = binv(a)
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return c4, c6, disc


def change(a, r=0, s=0, t=0):
    """Coordinate change x = x' + r, y = y' + s x' + t (u = 1)."""
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s,
            a2 - s * a1 + 3 * r - s * s,
            a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1)


def _has_root_mod(coeffs, p):
    """coeffs = [c0, c1, c2] of c2 X^2 + c1 X + c0 (or longer); test root in F_p."""
    for x in range(p):
        v = 0
        for c in reversed(coeffs):
            v = v * x + c
        if v % p == 0:
            return True
    return False


def _nroots_mod(coeffs, p):
    n = 0
    for x in range(p):
        v = 0
        for c in reversed(coeffs):
            v = v * x + c
        if v % p == 0:
            n += 1
    return n


def tate(a, p):
    """Tate's algorithm. Returns dict(kod, f, cp, nscale, vdisc_min, split)."""
    a = tuple(int(x) for x in a)
    nscale = 0
    while True:
        b2, b4, b6, b8 = binv(a)
        c4, c6, D = cinv(a)
        n = vp(D, p)
        if n == 0:
            return dict(kod="I0", f=0, cp=1, nscale=nscale, vdisc=0, split=None)
        # move singular point to (0,0)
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
                r = (-pow(12, -1, p) * b2) % p
            else:
                r = (-pow(12 * c4, -1, p) * (c6 + b2 * c4)) % p
            t = (-pow(2, -1, p) * (a[0] * r + a[2])) % p
        a = change(a, r, 0, t)
        b2, b4, b6, b8 = binv(a)
        assert a[2] % p == 0 and a[3] % p == 0 and a[4] % p == 0, ("tate step1", a, p)
        if c4 % p != 0:
            split = _has_root_mod([-a[1], a[0], 1], p)
            cp = n if split else (2 if n % 2 == 0 else 1)
            return dict(kod="I%d" % n, f=1, cp=cp, nscale=nscale, vdisc=n, split=split)
        if a[4] % (p * p) != 0:
            return dict(kod="II", f=n, cp=1, nscale=nscale, vdisc=n, split=None)
        if b8 % p ** 3 != 0:
            return dict(kod="III", f=n - 1, cp=2, nscale=nscale, vdisc=n, split=None)
        if b6 % p ** 3 != 0:
            cp = 3 if _has_root_mod([-(a[4] // p ** 2), a[2] // p, 1], p) else 1
            return dict(kod="IV", f=n - 2, cp=cp, nscale=nscale, vdisc=n, split=None)
        # make p | a1, a2 ; p^2 | a3, a4 ; p^3 | a6
        if p == 2:
            s = a[1] % 2
            t = 2 * ((a[4] // 4) % 2)
        else:
            s = (-a[0] * pow(2, -1, p)) % p
            t = (-a[2] * pow(2, -1, p * p)) % (p * p)
        a = change(a, 0, s, t)
        assert a[0] % p == 0 and a[1] % p == 0 and a[2] % p ** 2 == 0 and a[3] % p ** 2 == 0 and a[4] % p ** 3 == 0, ("tate step6", a, p)
        bb = a[1] // p
        cc = a[3] // p ** 2
        dd = a[4] // p ** 3
        w = 27 * dd * dd - bb * bb * cc * cc + 4 * bb ** 3 * dd - 18 * bb * cc * dd + 4 * cc ** 3
        x = 3 * cc - bb * bb
        if w % p != 0:
            cp = 1 + _nroots_mod([dd, cc, bb, 1], p)
            return dict(kod="I0*", f=n - 4, cp=cp, nscale=nscale, vdisc=n, split=None)
        if x % p != 0:
            if p == 2:
                r = cc
            elif p == 3:
                r = bb * cc
            else:
                r = (bb * cc - 9 * dd) * pow(2 * x, -1, p)
            r = p * (r % p)
            a = change(a, r, 0, 0)
            m = 1
            mx = p * p
            my = p * p
            cp = 0
            while True:
                xa2 = a[1] // p
                assert a[2] % my == 0 and a[4] % (mx * my) == 0
                xa3 = a[2] // my
                xa6 = a[4] // (mx * my)
                if (xa3 * xa3 + 4 * xa6) % p != 0:
                    cp = 4 if _has_root_mod([-xa6, xa3, 1], p) else 2
                    break
                if p == 2:
                    tt = my * xa6
                else:
                    tt = my * ((-xa3 * pow(2, -1, p)) % p)
                a = change(a, 0, 0, tt)
                my *= p
                m += 1
                xa2 = a[1] // p
                assert a[2] % my == 0 and a[3] % (p * mx) == 0 and a[4] % (mx * my) == 0
                xa3 = a[2] // my
                xa4 = a[3] // (p * mx)
                xa6 = a[4] // (mx * my)
                if (xa4 * xa4 - 4 * xa2 * xa6) % p != 0:
                    cp = 4 if _has_root_mod([xa6, xa4, xa2], p) else 2
                    break
                if p == 2:
                    rr = mx * ((xa6 * xa2) % 2)
                else:
                    rr = mx * ((-xa4 * pow(2 * xa2, -1, p)) % p)
                a = change(a, rr, 0, 0)
                mx *= p
                m += 1
            return dict(kod="I%d*" % m, f=n - m - 4, cp=cp, nscale=nscale, vdisc=n, split=None)
        # triple root
        rp = (-dd) if p == 3 else (-bb * pow(3, -1, p))
        r = p * (rp % p)
        a = change(a, r, 0, 0)
        assert a[2] % p ** 2 == 0 and a[4] % p ** 4 == 0, ("tate step8", a, p)
        x3 = a[2] // p ** 2
        x6 = a[4] // p ** 4
        if (x3 * x3 + 4 * x6) % p != 0:
            cp = 3 if _has_root_mod([-x6, x3, 1], p) else 1
            return dict(kod="IV*", f=n - 6, cp=cp, nscale=nscale, vdisc=n, split=None)
        tt = x6 if p == 2 else x3 * pow(2, -1, p)
        tt = -p * p * (tt % p)
        a = change(a, 0, 0, tt)
        if a[3] % p ** 4 != 0:
            return dict(kod="III*", f=n - 7, cp=2, nscale=nscale, vdisc=n, split=None)
        if a[4] % p ** 6 != 0:
            return dict(kod="II*", f=n - 8, cp=1, nscale=nscale, vdisc=n, split=None)
        a = (a[0] // p, a[1] // p ** 2, a[2] // p ** 3, a[3] // p ** 4, a[4] // p ** 6)
        nscale += 1


def reduced_model(c4, c6):
    b2 = (-c6) % 12
    if b2 > 6:
        b2 -= 12
    assert (b2 * b2 - c4) % 24 == 0
    b4 = (b2 * b2 - c4) // 24
    num = -b2 ** 3 + 36 * b2 * b4 - c6
    assert num % 216 == 0
    b6 = num // 216
    a1 = b2 % 2
    a3 = b6 % 2
    assert (b2 - a1) % 4 == 0 and (b4 - a1 * a3) % 2 == 0 and (b6 - a3) % 4 == 0
    return (a1, (b2 - a1) // 4, a3, (b4 - a1 * a3) // 2, (b6 - a3) // 4)


def integral_model(a):
    """Scale a rational model to an integral one: a_i -> u^i a_i."""
    a = [Fr(x) for x in a]
    u = 1
    primes = set()
    for x in a:
        primes |= set(factor(x.denominator))
    for p in primes:
        k = 0
        for i, x in zip((1, 2, 3, 4, 6), a):
            if x != 0:
                k = max(k, -(-max(0, -vp(x, p)) // i))
        u *= p ** k
    out = tuple(x * u ** i for i, x in zip((1, 2, 3, 4, 6), a))
    assert all(x.denominator == 1 for x in out)
    return tuple(int(x) for x in out)


def minimal_model(a):
    a = integral_model(a)
    c4, c6, D = cinv(a)
    u = 1
    for p in factor(D):
        if vp(D, p) >= 12:
            u *= p ** tate(a, p)["nscale"]
    c4m, c6m = c4 // u ** 4, c6 // u ** 6
    assert c4m * u ** 4 == c4 and c6m * u ** 6 == c6
    m = reduced_model(c4m, c6m)
    assert cinv(m)[:2] == (c4m, c6m)
    return m


def local_data(a):
    a = minimal_model(a)
    D = cinv(a)[2]
    out = {}
    for p in sorted(factor(D)):
        out[p] = tate(a, p)
        assert out[p]["nscale"] == 0
    return a, out


def conductor(a):
    a, loc = local_data(a)
    N = 1
    for p, d in loc.items():
        N *= p ** d["f"]
    return N


# ---- isogenies (Velu) -------------------------------------------------------

def _rat_roots(coeffs):
    """Rational roots of integer polynomial sum coeffs[i] x^i (exact, via sympy)."""
    import sympy
    x = sympy.Symbol("x")
    poly = sympy.Poly(sum(sympy.Integer(c) * x ** i for i, c in enumerate(coeffs)), x)
    out = set()
    for fac, _ in poly.factor_list()[1]:
        if fac.degree() == 1:
            cs = fac.all_coeffs()
            out.add(Fr(int(-cs[1]), int(cs[0])) if True else None)
    return sorted(out)


def velu_isogenies(a):
    """All rational 2- and 3-isogenous minimal models of a."""
    b2, b4, b6, b8 = binv(a)
    a1, a2, a3, a4, a6 = [Fr(x) for x in a]
    res = []
    for x0 in _rat_roots([b6, 2 * b4, b2, 4]):
        t = 3 * x0 * x0 + Fr(b2, 2) * x0 + Fr(b4, 2)
        w = x0 * t
        new = (a1, a2, a3, a4 - 5 * t, a6 - b2 * t - 7 * w)
        res.append((2, minimal_model(new)))
    for x0 in _rat_roots([b8, 3 * b6, 3 * b4, b2, 3]):
        t = 6 * x0 * x0 + b2 * x0 + b4
        u = 4 * x0 ** 3 + b2 * x0 * x0 + 2 * b4 * x0 + b6
        w = u + x0 * t
        new = (a1, a2, a3, a4 - 5 * t, a6 - b2 * t - 7 * w)
        res.append((3, minimal_model(new)))
    return res


def isogeny_class(a):
    """BFS over 2- and 3-isogenies. Returns dict model -> degree of the cyclic isogeny from a."""
    a = minimal_model(a)
    deg = {a: 1}
    queue = [a]
    while queue:
        cur = queue.pop(0)
        for d, nxt in velu_isogenies(cur):
            if nxt not in deg:
                deg[nxt] = deg[cur] * d
                queue.append(nxt)
    return deg


# ---- period lattice via AGM (Cohen, Algorithm 7.4.7) ------------------------

def periods(a, dps=40):
    """Return (w1, w2) basis of the Neron period lattice of dx/(2y+a1x+a3) (mpmath mpc)."""
    import mpmath as mp
    mp.mp.dps = dps
    b2, b4, b6, b8 = binv(a)
    D = cinv(a)[2]
    roots = mp.polyroots([4, b2, 2 * b4, b6], maxsteps=200, extraprec=200)
    if D > 0:
        e = sorted([mp.re(r) for r in roots], reverse=True)
        e1, e2, e3 = e
        w1 = mp.pi / mp.agm(mp.sqrt(e1 - e3), mp.sqrt(e1 - e2))
        w2 = mp.mpc(0, 1) * mp.pi / mp.agm(mp.sqrt(e1 - e3), mp.sqrt(e2 - e3))
    else:
        e1 = [mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf(10) ** (-dps // 2)][0]
        aa = 3 * e1 + mp.mpf(b2) / 4
        bb = mp.sqrt(3 * e1 * e1 + mp.mpf(b2) / 2 * e1 + mp.mpf(b4) / 2)
        w1 = 2 * mp.pi / mp.agm(2 * mp.sqrt(bb), mp.sqrt(2 * bb + aa))
        w2 = -w1 / 2 + mp.mpc(0, 1) * mp.pi / mp.agm(2 * mp.sqrt(bb), mp.sqrt(2 * bb - aa))
    return mp.mpc(w1), mp.mpc(w2)


def area(a, dps=40):
    import mpmath as mp
    w1, w2 = periods(a, dps)
    return abs(mp.im(mp.conj(w1) * w2))


def jdrop(a):
    """J_E = gcd(|Delta|, |c4|^3) for a minimal model."""
    c4, c6, D = cinv(a)
    return gcd(abs(D), abs(c4) ** 3)

ec = types.SimpleNamespace(**{k: globals()[k] for k in ("vp", "factor", "binv", "cinv", "change", "tate", "reduced_model", "integral_model", "minimal_model", "local_data", "conductor", "velu_isogenies", "isogeny_class", "periods", "area", "jdrop")})

# ============================================================================
# Unitary Sym^2 L-values (approximate functional equation) and modular symbols
# ============================================================================
def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0].tolist()


def ap_table(a, P):
    """a_p for all primes p <= P; minimal model a; bad primes from Tate data."""
    a, loc = ec.local_data(a)
    b2, b4, b6, b8 = ec.binv(a)
    out = {}
    for p in primes_upto(P):
        if p in loc:
            d = loc[p]
            if d["f"] == 1:
                out[p] = 1 if d["split"] else -1
            else:
                out[p] = 0
            continue
        if p == 2:
            cnt = 1
            for x in range(2):
                for y in range(2):
                    if (y * y + a[0] * x * y + a[2] * y - (x ** 3 + a[1] * x * x + a[3] * x + a[4])) % 2 == 0:
                        cnt += 1
            out[p] = p + 1 - cnt
            continue
        x = np.arange(p, dtype=np.int64)
        f = (4 * x + (b2 % p)) % p
        f = (f * x + (2 * b4) % p) % p
        f = (f * x + b6 % p) % p
        leg = -np.ones(p, dtype=np.int64)
        leg[(x * x) % p] = 1
        leg[0] = 0
        out[p] = int(-leg[f].sum())
    return out, loc


def spf_table(M):
    spf = np.zeros(M + 1, dtype=np.int64)
    for p in primes_upto(M):
        blk = spf[p::p]
        blk[blk == 0] = p
    return spf


def sym2_coeffs(ap, loc, M, addfac=None):
    """Dirichlet coefficients b_n (n<=M) of the unitary L(s, Sym^2 f).
    addfac: dict p -> list of local Euler polynomial coefficients in X=p^{-s} (1 + c1 X + ...),
    used at additive primes (default trivial factor)."""
    addfac = addfac or {}
    pk = {}
    for p in primes_upto(M):
        vals = [1.0]
        q = p
        if p in loc and loc[p]["f"] >= 2:
            poly = addfac.get(p, [1.0])
        elif p in loc:
            poly = [1.0, -1.0 / p]
        else:
            lam2 = ap[p] ** 2 / p
            e1 = lam2 - 1.0
            poly = [1.0, -e1, e1, -1.0]
        # 1/poly power series
        while q <= M:
            k = len(vals)
            v = 0.0
            for j in range(1, len(poly)):
                if k - j >= 0:
                    v -= poly[j] * vals[k - j]
            vals.append(v)
            q *= p
        pk[p] = vals
    spf = spf_table(M)
    b = np.zeros(M + 1)
    b[1] = 1.0
    for n in range(2, M + 1):
        p = int(spf[n])
        m = n
        k = 0
        while m % p == 0:
            m //= p
            k += 1
        b[n] = pk[p][k] * b[m]
    return b


TAU = np.arange(-7.0, 9.0, 0.02)
ETAU = np.exp(TAU)


def _phi_kernels(x):
    """Return Phi1(x), Phi0(x), and phi(x) for an array x>0 (trapezoid in tau)."""
    out1 = np.empty_like(x)
    out0 = np.empty_like(x)
    outp = np.empty_like(x)
    h = TAU[1] - TAU[0]
    for i in range(0, len(x), 1500):
        xs = x[i:i + 1500][:, None]
        u = xs ** (2.0 / 3.0) * ETAU[None, :]
        g = np.exp(-2 * np.pi * u - np.pi * xs * xs / (u * u))
        out1[i:i + 1500] = (2 / (np.pi * xs[:, 0])) * h * (u * u * g).sum(axis=1)
        out0[i:i + 1500] = (2 * xs[:, 0] / np.pi) * h * (g / u).sum(axis=1)
        outp[i:i + 1500] = 4 * xs[:, 0] * h * g.sum(axis=1)
    return out1, out0, outp


def lvalue_at_1(b, sqrtQ, eps=1.0):
    M = len(b) - 1
    n = np.arange(1, M + 1, dtype=float)
    x = n / sqrtQ
    keep = x < 10.0
    p1, p0, _ = _phi_kernels(x[keep])
    lam = float((b[1:][keep] * (p1 + eps * p0)).sum())
    return 2 * np.pi ** 3 * lam / sqrtQ


def theta_defect(b, sqrtQ, eps=1.0, y=1.2):
    M = len(b) - 1
    n = np.arange(1, M + 1, dtype=float)
    vals = []
    for yy in (y, 1.0 / y):
        x = n * yy / sqrtQ
        keep = x < 10.0
        _, _, ph = _phi_kernels(x[keep])
        vals.append(float((b[1:][keep] * ph).sum()))
    th_y, th_inv = vals
    return abs(th_inv - eps * y * th_y) / max(abs(th_inv), 1e-300), th_y, th_inv


def an_table(ap, loc, M):
    """a_n for n <= M (q-expansion of the newform) from a_p."""
    spf = spf_table(M)
    pk = {}
    for p in primes_upto(M):
        vals = [1, ap[p]]
        q = p * p
        while q <= M:
            if p in loc:
                vals.append(vals[-1] * ap[p])
            else:
                vals.append(ap[p] * vals[-1] - p * vals[-2])
            q *= p
        pk[p] = vals
    a = np.zeros(M + 1)
    a[1] = 1
    for n in range(2, M + 1):
        p = int(spf[n])
        m = n
        k = 0
        while m % p == 0:
            m //= p
            k += 1
        a[n] = pk[p][k] * a[m]
    return a


def modsym_periods(an, c):
    """Periods F((a+i)/c) - F((-d+i)/c) for all units d mod c, a = d^{-1} mod c."""
    M = len(an) - 1
    n = np.arange(1, M + 1)
    w = an[1:] / n * np.exp(-2 * np.pi * n / c)
    fold = np.zeros(c, dtype=complex)
    np.add.at(fold, n % c, w)
    S = c * np.fft.ifft(fold)
    out = []
    for d in range(1, c):
        if math.gcd(d, c) != 1:
            continue
        a = pow(d, -1, c)
        out.append(S[a % c] - S[(-d) % c])
    return np.array(out)


def lattice_coords(P, w1, w2):
    w1 = complex(w1)
    w2 = complex(w2)
    y = P.imag / w2.imag
    x = (P.real - y * w2.real) / w1.real
    return x, y


def index_of(vecs):
    g = 0
    v = [tuple(t) for t in vecs]
    # gcd of all 2x2 minors, computed incrementally via a running HNF basis
    basis = []
    for (x, y) in v:
        basis.append((x, y))
    # HNF via repeated gcd
    a, b = 0, 0  # lattice generated: use Smith-like reduction
    import itertools
    rows = [list(r) for r in basis if r != (0, 0)]
    # integer row reduction to triangular form
    while True:
        rows = [r for r in rows if r != [0, 0]]
        if not rows:
            return 0
        nz = [r for r in rows if r[0] != 0]
        if len(nz) <= 1:
            break
        nz.sort(key=lambda r: abs(r[0]))
        piv = nz[0]
        new = [piv]
        for r in rows:
            if r is piv:
                continue
            if r[0] != 0:
                q = r[0] // piv[0]
                r = [r[0] - q * piv[0], r[1] - q * piv[1]]
            new.append(r)
        rows = new
    piv = [r for r in rows if r[0] != 0]
    rest = [r[1] for r in rows if r[0] == 0]
    g2 = 0
    for t in rest:
        g2 = math.gcd(g2, t)
    if not piv:
        return 0
    return abs(piv[0][0]) * g2 if g2 else 0

lfun = types.SimpleNamespace(**{k: globals()[k] for k in ("primes_upto", "ap_table", "spf_table", "sym2_coeffs", "lvalue_at_1", "theta_defect", "an_table", "modsym_periods", "lattice_coords", "index_of")})

# ============================================================================
# Finite groups A5, SL(2,5), S5: Burnside-Dixon character tables, subgroups,
# linear characters and induced columns (Frobenius reciprocity)
# ============================================================================
def build(kind):
    if kind in ('A5','S5'):
        els=[p for p in itertools.permutations(range(5))]
        if kind=='A5':
            els=[p for p in els if sum(1 for i in range(5) for j in range(i+1,5) if p[i]>p[j])%2==0]
        mulf=lambda p,q: tuple(p[q[i]] for i in range(5)); e=tuple(range(5))
    else:
        els=[(a,b,c,d) for a in range(5) for b in range(5) for c in range(5) for d in range(5) if (a*d-b*c)%5==1]
        mulf=lambda x,y: ((x[0]*y[0]+x[1]*y[2])%5,(x[0]*y[1]+x[1]*y[3])%5,(x[2]*y[0]+x[3]*y[2])%5,(x[2]*y[1]+x[3]*y[3])%5); e=(1,0,0,1)
    idx={g:i for i,g in enumerate(els)}; n=len(els)
    mul=np.array([[idx[mulf(a,b)] for b in els] for a in els],dtype=np.int64)
    eid=idx[e]; inv=np.array([int(np.nonzero(mul[i]==eid)[0][0]) for i in range(n)])
    return els,mul,inv,eid
def classes(mul,inv):
    n=len(mul); cl=-np.ones(n,dtype=np.int64); reps=[]
    for x in range(n):
        if cl[x]<0:
            k=len(reps); reps.append(x)
            for g in range(n): cl[mul[mul[g,x],inv[g]]]=k
    return cl,reps
def char_table(mul,inv,eid):
    n=len(mul); cl,reps=classes(mul,inv); r=len(reps); size=np.bincount(cl,minlength=r)
    a=np.zeros((r,r,r))
    for k,z in enumerate(reps):
        for x in range(n): a[cl[x],cl[mul[inv[x],z]],k]+=1
    rng=np.random.default_rng(12345); B=sum(rng.standard_normal()*a[:,j,:] for j in range(r))
    w,V=np.linalg.eig(B); assert min(abs(w[i]-w[j]) for i in range(r) for j in range(i+1,r))>1e-6
    e0=cl[eid]; chars=[]
    for t in range(r):
        om=V[:,t]/V[e0,t]
        for j in range(r): assert np.allclose(a[:,j,:]@om, om[j]*om, atol=1e-8)
        d2=n/np.sum(np.abs(om)**2/size); d=round(math.sqrt(d2.real)); assert abs(d*d-d2)<1e-6
        chars.append(d*om/size)
    X=np.array(chars); assert np.allclose(X.conj()*size@X.T, n*np.eye(r), atol=1e-8)
    return X,cl,reps,size
def gen_sub(gens,mul,eid):
    S={eid}; q=[eid]
    while q:
        x=q.pop()
        for g in gens:
            y=int(mul[x,g])
            if y not in S: S.add(y); q.append(y)
    return frozenset(S)
def all_subgroups(mul,eid):
    n=len(mul); cyc={}
    for g in range(n): cyc.setdefault(gen_sub([g],mul,eid),[g])
    subs=dict(cyc); frontier=list(cyc.items())
    while frontier:
        new=[]
        for H,gH in frontier:
            for C,gC in cyc.items():
                if C<=H: continue
                J=gen_sub(gH+gC,mul,eid)
                if J not in subs: subs[J]=gH+gC; new.append((J,gH+gC))
        frontier=new
    return subs
def columns(kind):
    els,mul,inv,eid=build(kind); X,cl,reps,size=char_table(mul,inv,eid); n=len(els)
    chi=X[:,cl]  # chi[k][g]
    subs=all_subgroups(mul,eid); cols=set(); perm_cols=set()
    for H,gH in subs.items():
        Hl=sorted(H)
        Hp=gen_sub([int(mul[mul[a,b],mul[inv[a],inv[b]]]) for a in Hl for b in Hl],mul,eid) if len(Hl)>1 else H
        for K in subs:
            if not (Hp<=K<=H): continue
            m=len(H)//len(K); g0=None
            for g in Hl:
                y=g; o=1
                while y not in K: y=int(mul[y,g]); o+=1
                if o==m: g0=g; break
            if g0 is None: continue
            lab={}; y=eid
            for i in range(m):
                for k in K: lab[int(mul[y,k])]=i
                y=int(mul[y,g0])
            assert len(lab)==len(H)
            for j in range(m):
                if math.gcd(j,m)!=1: continue
                th=np.array([cmath.exp(2j*math.pi*j*lab[h]/m) for h in Hl])
                v=(chi[:,Hl].conj()@th)/len(Hl); vr=np.rint(v.real)
                assert np.allclose(v,vr,atol=1e-8)
                col=tuple(int(t) for t in vr); cols.add(col)
                if m==1: perm_cols.add(col)
    return dict(els=els,mul=mul,inv=inv,eid=eid,X=X,cl=cl,reps=reps,size=size,subs=subs,cols=cols,perm=perm_cols)
def label(kind,D):
    X,els,cl,reps=D['X'],D['els'],D['cl'],D['reps']; idx={g:i for i,g in enumerate(els)}
    dims=[int(round(x.real)) for x in X[:,cl[D['eid']]]]
    if kind=='S5':
        t=cl[idx[(1,0,2,3,4)]]; lab={}
        for k,d in enumerate(dims):
            v=round(X[k,t].real)
            lab[k]={1:('1' if v==1 else 'sgn'),4:('4+' if v==2 else '4-'),5:('5+' if v==1 else '5-'),6:'6'}[d]
        order=['1','sgn','4+','4-','5+','5-','6']
    elif kind=='A5':
        lab={}; seen3=0
        for k,d in enumerate(dims):
            if d==3: lab[k]='3a' if seen3==0 else '3b'; seen3+=1
            else: lab[k]={1:'1',4:'4',5:'5'}[d]
        order=['1','3a','3b','4','5']
    else:
        z=cl[idx[(4,0,0,4)]]; lab={}; s2=s3=0
        for k,d in enumerate(dims):
            v=round(X[k,z].real)
            if d==2: lab[k]='2a' if s2==0 else '2b'; s2+=1
            elif d==3: lab[k]='3a' if s3==0 else '3b'; s3+=1
            elif d==4: lab[k]='4o' if v==4 else '4s'
            else: lab[k]={1:'1',5:'5',6:'6s'}[d]
        order=['1','2a','2b','3a','3b','4o','4s','5','6s']
    perm=[ [k for k in lab if lab[k]==o][0] for o in order]
    return order,perm,dims


# ============================================================================
# Stage 0: custody
# ============================================================================
def stage_custody(tar_sha=TAR_SHA, reports=REPORTS):
    raw = open(os.path.join(ROOT, TAR), "rb").read()
    need(len(raw) == TAR_SIZE and sha(raw) == tar_sha, "TAR size/SHA-256")
    # the TAR is an untracked data file; its members are compared with the tracked archive tree below
    for path, (first, digest) in reports.items():
        need(sha(pinned(path)) == digest, "pinned report SHA " + path)
        wt = os.path.join(ROOT, path)
        need(os.path.exists(wt) and sha(open(wt, "rb").read()) == digest, "working-tree report SHA " + path)
        adds = git("log", "--diff-filter=A", "--format=%H", PIN, "--", path).decode().split()
        need(adds and adds[-1].startswith(first), "first-add commit " + path)
    tf = tarfile.open(fileobj=io.BytesIO(raw))
    lean = sorted(m.name for m in tf.getmembers() if m.isfile() and m.name.endswith(".lean"))
    need(len(lean) == 41, "41 archive members")
    for name in lean:
        base = name.split("/")[-1]
        need(tf.extractfile(name).read() == pinned("statements_only/statements_only/" + base), "archive member " + base)
    head = git("rev-parse", "HEAD").decode().strip()
    changed = set(git("diff", "--name-only", PIN, head).decode().split())
    watched = set(reports) | {TAR} | {"statements_only/statements_only/" + n.split("/")[-1] for n in lean}
    need(not (changed & watched), "audited inputs changed after the pin")
    say(f"[custody] TAR {TAR_SIZE} B sha {tar_sha[:12]}; 6 reports match pin and tree; 41 members byte-equal; HEAD {head[:7]} (+{len(changed)} files since pin, none audited)")
    return {m.split("/")[-1][:-5]: tf.extractfile(m).read().decode() for m in lean}


# ============================================================================
# Stage 1: literal archive anchors
# ============================================================================
ANCHORS = {
    "LangSilvermanConjecture": {"archSqNorm": 30, "placeOrder": 39, "normalizedLogAbs": 46, "finLogNorm": 75, "finLogNormSum": 86, "relFaltingsHeight": 90},
    "BombieriLangConjecture": {"BombieriLang": 105, "BombieriLangWith": 138, "HyperbolicFinite": 174, "LangVojtaGenerated": 205, "BombieriLangBound": 217, "LangVojtaFiniteness": 220, "Statement": 223},
    "BombieriLangHeights": {"LevelWith": 311, "GeneralWith": 317, "SpecialWith": 321, "HyperbolicWith": 325, "Level": 331, "HyperbolicAlgorithm": 402, "WithForms": 415, "FromEquations": 418, "Statement": 424},
    "PolynomialValues": {"LandauFew": 19, "FewIfBelow": 22, "SectorPacking": 29, "sector": 38, "DegreeTwo": 41, "Statement": 53},
}


def stage_anchors(files, anchors=ANCHORS):
    for f, defs in anchors.items():
        lines = files[f].split("\n")
        for name, ln in defs.items():
            need(re.match(r"\s*(noncomputable\s+)?(def|abbrev|structure|theorem)\s+" + re.escape(name) + r"\b", lines[ln - 1]), f"anchor {f}:{name}@{ln}")
    ls = files["LangSilvermanConjecture"].split("\n")
    need("WithZero.log" in "\n".join(ls[38:41]), "placeOrder uses WithZero.log")
    need("archSqNorm" in "\n".join(ls[89:92]) and "finLogNormSum" in "\n".join(ls[89:92]), "relFaltingsHeight combines both terms")
    blh = files["BombieriLangHeights"].split("\n")
    need("ack 19 (g + 5)" in blh[330] and "ack 21 (g + 5)" in blh[334] and "ack 21 (g + 6)" in blh[336], "printed Heights bounds ack 19/21")
    need("ack 17 (g + 5)" in blh[415], "WithForms uses ack 17")
    say("[anchors] LS L30-L92 definitions, BLC/BLH clause lines, PolynomialValues L19-L54 located literally")


# ============================================================================
# Block 1: E^12 strata, the four curves, characters, Euler-product models
# ============================================================================
B1_CURVES = {  # model -> (J_E, D, admissible H-range from inherited covers, d1)
    "x^3-x": ((0, 0, 0, -1, 0), 64, 2, (5, 6), 6),
    "x^3-2x": ((0, 0, 0, -2, 0), 512, 4, (5, 8), 8),
    "x^3-6x": ((0, 0, 0, -6, 0), 13824, 4, (5, 8), 8),
    "x^3-150x+375": ((0, 0, 0, -150, 375), 6750000, 12, (1, 12), 12),
}


def drop(a, p):
    c4, c6, D = ec.cinv(a)
    return min(ec.vp(D, p), 3 * ec.vp(c4, p)) if c4 else ec.vp(D, p)


def stage_block1_curves(curves=B1_CURVES):
    out = {}
    for name, (a, J, D, Hr, d1) in curves.items():
        m = ec.minimal_model(a)
        need(m == a, "model already minimal " + name)
        _, loc = ec.local_data(a)
        n = {p: drop(a, p) for p in loc}
        need(all(n[p] == 0 for p in loc if loc[p]["f"] == 1), "multiplicative drop 0 " + name)
        Jc = prod(p ** k for p, k in n.items())
        need(Jc == J == ec.jdrop(a), f"J_E {name}")
        s = {p: Fr(k, 12) for p, k in n.items() if k}
        Dc = 1
        for v in s.values():
            Dc = Dc * v.denominator // gcd(Dc, v.denominator)
        need(Dc == D, "denominator lcm " + name)
        need(all(D * -(-H // D) == d1 for H in range(Hr[0], Hr[1] + 1)), "d1 = D ceil(H/D) " + name)
        for p, k in n.items():
            need(-(-6 * k // 12) * 12 - 6 * k in ((0,) if k % 2 == 0 else (6,)), "sixfold rounding " + name)
        out[name] = (ec.conductor(a), {p: (loc[p]["kod"], n[p]) for p in loc})
    need([out[k][0] for k in curves] == [32, 256, 2304, 248400], "conductors 32, 256, 2304, 248400")
    need(out["x^3-150x+375"][0] == 248400 and out["x^3-150x+375"][1] == {2: ("II", 4), 3: ("II", 3), 5: ("I0*", 6), 23: ("I1", 0)}, "mixed curve local data")
    need(out["x^3-6x"][1] == {2: ("III", 9), 3: ("III", 3)} and out["x^3-x"][1] == {2: ("III", 6)} and out["x^3-2x"][1] == {2: ("III", 9)}, "III data")
    say("[block1] four curves: J_E 64, 512, 13824, 6750000; D 2,4,4,12; d1 6,8,8,12; zero drop at multiplicative/good primes; N(x^3-150x+375)=248400")


def stage_block1_strata(r1):
    rows = re.findall(r"^\| ([^|]+) \| (\d+) \| (\d+) \| (\d+) \|$", r1, re.M)
    labels = 0
    for lab, n, k6, k12 in rows:
        n, k6, k12 = int(n), int(k6), int(k12)
        need(k6 == -(-n // 2) and k12 == n, "dyadic row " + lab)
        labels += len(lab.split(","))
    need(len(rows) == 11 and labels == 24, "24 finite dyadic labels")
    need([j for j in range(2, 40) if min(j + 8, 12) % 2] == [3], "star-l1 odd index")
    need([j for j in range(4, 40) if min(j + 10, 18) % 2] == [5, 7], "star-deep odd indices")
    tern = re.findall(r"^\| (II|IV|IV\*|II\*) \| (\d+), (\d+), (\d+) \| (\d+), (\d+), (\d+) \|$", r1, re.M)
    comps = {"II": 1, "IV": 3, "IV*": 7, "II*": 9}
    need(len(tern) == 4, "ternary table")
    for t, *vals in tern:
        n = [int(x) for x in vals[:3]]
        k6 = [int(x) for x in vals[3:]]
        need(n == [2 + sw + comps[t] - 1 for sw in (1, 2, 3)], "Ogg ternary " + t)
        need(k6 == [-(-x // 2) for x in n], "ternary rounding " + t)
    # p >= 5 potentially good drops and I_n^*
    got = {}
    for k in range(1, 6):
        a = ec.minimal_model((0, 0, 0, 0, 5 ** k * 2))
        got[ec.local_data(a)[1][5]["kod"]] = drop(a, 5)
    for k in range(1, 4):
        a = ec.minimal_model((0, 0, 0, 5 ** k * 2, 0))
        got[ec.local_data(a)[1][5]["kod"]] = drop(a, 5)
    need(got == {"II": 2, "IV": 4, "I0*": 6, "IV*": 8, "II*": 10, "III": 3, "III*": 9}, "p>=5 drops")
    c4, c6, _ = ec.cinv((1, 1, 1, -10, -10))
    tw = ec.minimal_model((0, 0, 0, -27 * 25 * c4, -54 * 125 * c6))
    need(ec.local_data(tw)[1][5]["kod"].startswith("I") and ec.local_data(tw)[1][5]["kod"].endswith("*") and drop(tw, 5) == 6, "I_n^* drop 6")
    need(not any(a * a + 5 * b * b == 2 for a in range(-2, 3) for b in range(-1, 2)), "a^2+5b^2=2 unsolvable")
    say("[block1] strata: 24+2 dyadic and 12 ternary classes; k6=ceil(n/2), k12=n; star tails odd only at 3 and 5,7; p>=5 drops 2,3,4,6,8,9,10, I_n^* 6; Q(sqrt-5) prime over 2 nonprincipal")


T_ART = {
    "A5": [("3a", (0, -1, 1, 1, 0), 6, [{"3b"}, {"4", "5"}], 2, 7, 4)],
    "SL25": [("2a", (0, -1, 0, 0, 0, 0, 1, 0, 0), 3, [{"4s", "6s"}], 1, 4, 12)],
    "S5": [("4-", (0, 1, 0, -1, 0, 0, 1), 5, [{"sgn"}, {"6"}], 2, 7, None), ("5+", (0, 1, 1, 0, -1, 1, 0), 7, [{"sgn"}, {"5-"}, {"4+", "6"}], 3, 10, None)],
}
GROUP_COUNTS = {"A5": (59, 17, 5), "SL25": (76, 32, 9), "S5": (156, 43, 7)}
_GROUPS = {}


def group_data(kind):
    if kind not in _GROUPS:
        D = columns(kind)
        order, perm, dims = label(kind, D)
        X = D["X"][perm]
        n = len(D["els"])
        r = len(order)
        cols = sorted(tuple(c[p] for p in perm) for c in D["cols"])
        pcols = [tuple(c[p] for p in perm) for c in D["perm"]]
        Nt = np.rint(np.einsum("ic,jc,kc,c->ijk", X, X.conj(), X.conj(), D["size"]).real / n).astype(int)
        fus = {o: [[int(round((np.sum(X[c] * X[order.index(o)] * X[p].conj() * D["size"]) / n).real)) for p in range(r)] for c in range(r)] for o in order}
        _GROUPS[kind] = dict(order=order, dims={o: dims[p] for o, p in zip(order, perm)}, cols=cols, pcols=pcols, Nt=Nt, fus=fus, nsub=len(D["subs"]))
    return _GROUPS[kind]


def check_artin(kind, spec, counts):
    G = group_data(kind)
    order, cols, dims = G["order"], G["cols"], G["dims"]
    need((G["nsub"], len(cols), int(np.linalg.matrix_rank(np.array(cols, dtype=float)))) == counts, kind + " subgroup/column/rank counts")
    res = []
    for tgt, nv, C, comp, mn, wmn, tail in spec:
        nv = np.array(nv)
        ti = order.index(tgt)
        need(nv[0] == 0 and nv[ti] == -1, "target vector shape")
        need(min(int(np.dot(c, nv)) for c in cols) >= 0, f"{kind} {tgt}: b(I)>=0 on every column")
        M = np.einsum("ijk,k->ij", G["Nt"], nv)
        Cc = max(int(np.abs(M).sum(axis=1).max()), max(abs(int(np.dot(c, nv))) for c in G["pcols"]))
        need(Cc == C, f"{kind} {tgt}: C")
        for S in comp:
            idx = [order.index(s) for s in S]
            need(any(c[ti] > 0 and c[0] == 0 and {order[k] for k in range(len(order)) if c[k] and k != ti} == S and all(c[k] == c[ti] for k in idx) for c in cols), f"{kind} {tgt}: compulsory column {sorted(S)}")
        zeros = sum(int(x) for k, x in enumerate(nv) if k != ti and x > 0)
        wz = sum(dims[order[k]] * int(x) for k, x in enumerate(nv) if k != ti and x > 0)
        need(zeros == mn == len(comp) and wz == wmn == sum(min(dims[s] for s in S) for S in comp), f"{kind} {tgt}: primal = dual")
        if tail:
            for rho in [o for o in order if dims[o] == dims[tgt]]:
                v = [int(x) for x in nv]
                for d in range(1, tail + 1):
                    v = [sum(G["fus"][rho][c][p] * v[p] for p in range(len(order))) for c in range(len(order))]
                need(min(v) >= 0, f"{kind} {tgt}: fusion tail from {tail} for {rho}")
        res.append(f"{kind} {tgt}: {zeros} zeros, weighted {wz}, ratio {Fr(wz, dims[tgt])}, C={C}")
    return res


def stage_block1_artin(spec=T_ART, counts=GROUP_COUNTS):
    res = []
    for kind in ("A5", "SL25", "S5"):
        res += check_artin(kind, spec[kind], counts[kind])
    need(all(2 * s[2] < 16 for k in spec for s in spec[k]) and 257 > 16 ** 2 and math.exp(3) > 16, "2C<16<min(e^3, sqrt257)")
    say("[block1] characters: subgroups 59/76/156, distinct raw columns 17/32/43, ranks 5/9/7 (off-line orders vanish); " + "; ".join(res) + "; fusion tails from d=4 (A5 triplets), d=12 (spin doublets)")


def stage_block1_models():
    s, z, q, X = sympy.symbols("s z q X")
    Dq = (1 - q * z) * (1 - q ** 2 * z)
    need(sympy.expand(q ** 3 * z ** 2 * Dq.subs(z, 1 / (q ** 3 * z)) - Dq) == 0, "D_q reciprocity")
    for ell in (2, 3, 5, 7):
        loc = -sum(sympy.log(1 - ell ** j * X) for j in range(3))
        if ell in (2, 3):
            loc += sympy.log(1 - ell * X) + sympy.log(1 - ell ** 2 * X)
        ser = sympy.series(loc, X, 0, 5).removeO()
        for k in range(1, 5):
            want = 1 if ell in (2, 3) else 1 + ell ** k + ell ** (2 * k)
            need(sympy.nsimplify(k * ser.coeff(X, k)) == want, "log Z coefficient")
    mpmath.mp.dps = 30
    need(all(abs(mpmath.zeta(x)) > 0.1 for x in (1.5, 0.5, -0.5)), "zeta(3/2), zeta(1/2), zeta(-1/2) nonzero")
    w = sympy.symbols("w")
    cen = sympy.exp(w) - sympy.exp(-w)
    need(sympy.simplify(cen.subs(w, -w) + cen) == 0, "odd centred completion")
    # quadrature boxes (.10,.12), (.48,.51), (.90,.91) and Lagrange weights for p = 449, 659, 997
    mpmath.mp.dps = 40
    boxes = [(449, "0.10", "0.12"), (659, "0.48", "0.51"), (997, "0.90", "0.91")]
    us = []
    for p, lo, hi in boxes:
        u = mpmath.log(p) - 6
        need(mpmath.mpf(lo) < u < mpmath.mpf(hi), f"u box for {p}")
        us.append(u)
    U = sympy.symbols("u1 u2 u3")
    Wt = []
    for i in range(3):
        k, l = [j for j in range(3) if j != i]
        Wt.append((sympy.Rational(1, 3) - (U[k] + U[l]) / 2 + U[k] * U[l]) / ((U[i] - U[k]) * (U[i] - U[l])))
    for mom, val in ((0, 1), (1, sympy.Rational(1, 2)), (2, sympy.Rational(1, 3))):
        need(sympy.simplify(sum(Wt[i] * U[i] ** mom for i in range(3)) - val) == 0, "quadrature moment")
    wn = [float(Wt[i].subs(dict(zip(U, us)))) for i in range(3)]
    need(all(x > 0 for x in wn), "positive weights")
    # D4^4 squareclasses
    vals = [7, 11, 39, 47, -6, -10, -38, -46]
    need(all(1 - b in vals for b in (7, 11, 39, 47)), "1-b classes")
    ok = True
    for mask in range(1, 256):
        v = prod(vals[i] for i in range(8) if mask >> i & 1)
        if v > 0 and math.isqrt(v) ** 2 == v:
            ok = False
    need(ok, "255 products nonsquare")
    need(2 ** 4 == 16 and 8 ** 4 // 16 == 256 and 256 // 16 == 16, "D4^4 character sizes")
    say(f"[block1] model (6): reciprocity, log Z coefficients 1+l^k+l^2k (1 at 2,3), regular at 1/2, odd centred factor; model (11): u-boxes and weights {[round(x, 4) for x in wn]} > 0, three moments; D4^4: 255 products of 8 squareclasses nonsquare")


# ============================================================================
# Block 2: torsors, Kummer/Fermat K3, signed Fermat, Bolza, mixed Raynaud
# ============================================================================
def raynaud_D(u, e, Np, eK, vpe):
    return (u - 1) + Np * e * (e - 1) * max(1, u * eK * vpe)


def bolza_alpha(d):
    return Fr(3, 2) * d + max(Fr(0), Fr(7 - 2 * d, 16))


B2_EXPECT = {"D2": 17, "D8": 5383, "bolza": [Fr(29, 16), Fr(51, 16), Fr(73, 16), Fr(6)], "d0": 4, "C3": Fr(5, 36), "signedC": Fr(7, 48)}


def stage_block2(expect=B2_EXPECT):
    need(raynaud_D(2, 2, 4, 1, 1) == expect["D2"] and raynaud_D(8, 8, 4, 1, 3) == expect["D8"], "mixed Raynaud D values")
    for p, Np in ((2, 4), (3, 3), (5, 1), (7, 1)):
        for e in range(p, 6 * p, p):  # wild: p | e, so v_p(e) >= 1 and max{1, .} is never 1
            v = ec.vp(e, p)
            need(e * v >= 2 and raynaud_D(e, e, Np, 1, v) == (e - 1) + Np * e * (e - 1) * e * v, "max redundancy in wild case")
            need(raynaud_D(2 * e, 2 * e, Np, 1, ec.vp(2 * e, p)) >= raynaud_D(e, e, Np, 1, v), "monotone under multiples")
    need(all(8 ** h > 4 ** h and 9 ** h > 4 ** h and 5 ** h > 4 ** h for h in range(1, 20)), "kernel-length comparisons")
    seq = [bolza_alpha(d) for d in range(1, 5)]
    need(seq == expect["bolza"], "Bolza alpha_d")
    d0 = min(d for d in range(1, 20) if bolza_alpha(d) == Fr(3, 2) * d)
    need(d0 == expect["d0"] and all(bolza_alpha(d) == Fr(3, 2) * d for d in range(4, 40)), "Bolza d0")
    T = Fr(37, 16)
    need(T - Fr(1, 2) == Fr(29, 16), "Bolza target")
    grid = [Fr(i, 64) for i in range(0, 129)]
    for m in [x for x in grid if x <= Fr(7, 8)]:
        for h in grid:
            if h < m + Fr(1, 16):
                need(Fr(9, 4) + h - m <= T, "budget 9/4+h-m")
            else:
                need(Fr(9, 4) + m - h + Fr(1, 8) <= T, "budget 9/4+m-h+1/8")
    need(4 - Fr(7, 8) - Fr(15, 16) + Fr(1, 8) == T and Fr(15, 16) + Fr(11, 8) == T and 1 + Fr(1, 16) + Fr(5, 4) == T, "exact budget sums")
    need(all(Fr(33, 8) - 2 * h <= T for h in grid if h >= Fr(29, 32)) and all(Fr(13, 4) - h <= T for h in grid if h >= Fr(15, 16)), "budgets 33/8-2h1, 13/4-h")
    need(max(1 + min(Fr(5, 4) + a, Fr(3, 2) - a) - a / 2 for a in [Fr(i, 256) for i in range(-256, 513)]) == T, "budget 1+min(..)-a/2 attains 37/16")
    need(all(Fr(5, 2) - h / 2 <= T for h in grid if h >= Fr(3, 8)), "budget 5/2-h/2")
    # signed Fermat: lower groups, upper breaks, differents, floor
    def phi_at(orders, u):
        g0 = orders[0]
        return sum(Fr(orders[i] if i < len(orders) else 1, g0) for i in range(1, u + 1))
    for orders, br, dif in (([4, 4, 2, 2], [1, 2], 8), ([4, 4, 2, 2, 2, 2], [1, 3], 10)):
        lower = [i for i in range(len(orders)) if (orders[i + 1] if i + 1 < len(orders) else 1) != orders[i]]
        need([phi_at(orders, u) for u in lower] == br, "upper breaks")
        need(sum(o - 1 for o in orders) == dif, "different exponent")
    B, C = Fr(7, 16), expect["signedC"]
    need(C == B / 3 and Fr(1, 2) - C == Fr(17, 48) and 2 * B / 3 == 2 * C, "signed Fermat constants")
    for l in [Fr(i, 4800) for i in range(1, 4801)]:
        if 2 * B / 3 <= l <= Fr(17, 48):
            need(max(B - l, Fr(0), Fr(3, 2) * l - Fr(1, 2)) <= C, "signed Fermat W-log excess")
    # C3 torsor identities and the 5/36 floor
    c = sympy.cbrt(2)
    u = 1 + c
    need(sympy.simplify(sympy.expand(u ** 3 / 3 - (1 - u + u ** 2))) == 0, "u^3/3 = 1-u+u^2")
    need(Fr(17, 9) - Fr(7, 4) == expect["C3"], "wild cubic floor")
    # quartic y^2=-x^4-1 and the Selmer cubic local points
    need(max(min(1 - b, b - Fr(1, 4)) for b in [Fr(i, 1024) for i in range(0, 1025)]) == Fr(3, 8), "quartic bound 3/8")
    a = (0, 0, 0, -4, 0)
    need(ec.vp(ec.cinv(a)[2], 2) == 12, "Y^2=X^3-4X has v(Delta)=12")
    F = lambda x, y, z: 3 * x ** 3 + 4 * y ** 3 + 5 * z ** 3
    need(F(1, 0, 1) % 2 == 0 and F(0, 7, 1) == 1377 == 3 ** 4 * 17 and ec.vp(12 * 49, 3) == 1 and F(3, 1, 0) % 5 == 0 and (9 * 9) % 5 != 0, "Selmer local points")
    pi = sympy.symbols("pi")
    X3 = (-1 / pi ** 2) ** 3  # X = -pi^-2 with pi^3 = -2
    need(sympy.simplify(X3 * (pi ** 3) ** 2) == -1 and (-2) ** 2 == 4, "X^3 = -1/pi^6 = -1/4")
    Yp = sympy.Rational(-1, 2)
    need(Yp ** 2 + Yp == sympy.Rational(-1, 4), "Y^2+Y = -1/4")
    say("[block2] D(e=2)=17, D(e=8)=5383, max{1,.} redundant when wild, monotone; Bolza 29/16,51/16,73/16,6 with d0=4 and all 37/16 budgets; signed Fermat breaks (1,2),(1,3), differents 8,10, C=7/48, excess<=C on [7/24,17/48]; wild cubic 5/36; quartic 3/8; Selmer points; torsor point")


def x4_model_check():
    """Polynomial division of section 5 of the torsor report over Z[pi]/(pi^8-2)."""
    A, B, S, H, Z, p = sympy.symbols("A B S H Z p")
    gens = (A, B, S, H, Z, p)

    def red(e):
        P = sympy.Poly(sympy.expand(e), *gens)
        out = {}
        for mon, cf in P.terms():
            k = mon[5]
            key = mon[:5] + (k % 8,)
            out[key] = out.get(key, 0) + int(cf) * 2 ** (k // 8)
        return sympy.Poly.from_dict({k: v for k, v in out.items() if v}, *gens)

    def val(P):  # minimum pi-adic valuation of the coefficients
        best = None
        for mon, cf in P.terms():
            v = 8 * ec.vp(int(cf), 2) + mon[5]
            best = v if best is None else min(best, v)
        return best

    def divpi(P, k):
        out = {}
        for mon, cf in P.terms():
            e = mon[5] - k
            cf = int(cf)
            while e < 0:
                need(cf % 2 == 0, "division by pi^k not integral")
                cf //= 2
                e += 8
            key = mon[:5] + (e,)
            out[key] = out.get(key, 0) + cf
        return red(sympy.Poly.from_dict(out, *gens).as_expr())

    rho, lam = p ** 2, p ** 3
    x = H + rho * A
    y = H + rho * B
    P = x + y + H
    z = rho ** 2 * S - P
    F4 = red(x ** 4 + y ** 4 + z ** 4 + H ** 4)
    need(val(F4) >= 16, "F integral after division by 4")
    F = divpi(F4, 16)
    q = red(x ** 2 + y ** 2 + x * y + (x + y) * H + H ** 2)
    need(val(q) >= 4, "Q = q/rho^2 integral")
    Q = divpi(q, 4)
    c = P + rho * H
    u = Q.as_expr() + (1 + rho) * H ** 2
    J = S ** 2 - c * S - u
    rel = sympy.Poly(sympy.expand(J - lam * Z), S)
    need(rel.LC() == 1 and rel.degree() == 2, "monic relation in S")
    rem = sympy.Poly(F.as_expr(), S)
    while rem.degree() >= 2:
        lc, dg = rem.LC(), rem.degree()
        rem = sympy.Poly(sympy.expand(rem.as_expr() - lc * S ** (dg - 2) * (J - lam * Z)), S)
        rem = sympy.Poly(red(rem.as_expr()).as_expr(), S)
    R = red(rem.as_expr())
    need(val(R) >= 6, "remainder divisible by lambda^2")
    E2 = divpi(R, 6)
    mod2 = sympy.Poly(E2.as_expr().subs(p, 0), A, B, S, H, Z, modulus=2)
    want = sympy.Poly(Z ** 2 + H * A * B * (A + B) + H ** 3 * S + H ** 4, A, B, S, H, Z, modulus=2)
    need(mod2 == want, "second special equation")
    first = sympy.Poly(sympy.expand((J - lam * Z)).subs(p, 0), A, B, S, H, Z, modulus=2)
    need(first == sympy.Poly(S ** 2 + H * S + A ** 2 + A * B + B ** 2 + H ** 2, A, B, S, H, Z, modulus=2), "first special equation")
    need(Fr(1) + Fr(3, 8) == Fr(11, 8), "s(X4)=v(2)+v(lambda)")
    say("[block2] X4: F=(x^4+y^4+z^4+H^4)/4 and Q integral over Z[pi]/(pi^8-2); division by J-lambda*Z leaves a remainder divisible by lambda^2; reductions give S^2+HS=A^2+AB+B^2+H^2 and Z^2=HAB(A+B)+H^3S+H^4; s=11/8")


# ============================================================================
# Block 3: the Z5 census, recomputed from the triples
# ============================================================================
def md_table(text, header_start):
    lines = text.split("\n")
    i = [k for k, l in enumerate(lines) if l.startswith(header_start)][0]
    rows = []
    for l in lines[i + 2:]:
        if not l.startswith("|"):
            break
        rows.append([c.strip() for c in l.strip().strip("|").split("|")])
    return rows


def triple(s):
    l, c = s.split("=")
    a, b = l.split("+")
    return int(a), int(b), int(c)


def model(s):
    return tuple(int(x) for x in s.strip("[]").split(","))


def rad(n):
    return prod(ec.factor(n))


def close(printed, value, rel=0.0):
    """Rounding-aware comparison: |value - printed| <= half a unit in the last printed digit."""
    s = printed.strip()
    d = len(s.split(".")[1]) if "." in s else 0
    tol = 0.5 * 10 ** (-d) * 1.0001 + rel * abs(float(value))
    return abs(mpmath.mpf(s) - mpmath.mpf(value)) <= tol


def theta_search(a, loc, N):
    """Choose conductor exponent at 2 and local factor at 2 for Sym^2 by the theta relation."""
    odd = prod(p for p in loc if p != 2 and loc[p]["f"] == 1)
    best = []
    for f2 in range(2, 9):
        sq = 2 ** (f2 / 2) * odd
        M = int(12 * sq) + 10
        ap, _ = lfun.ap_table(a, M)
        for poly in ([1.0], [1.0, 1.0], [1.0, -1.0]):
            b = lfun.sym2_coeffs(ap, loc, M, {2: poly})
            for eps in (1.0, -1.0):
                best.append((lfun.theta_defect(b, sq, eps)[0], f2, tuple(poly), eps))
    best.sort()
    return best


def sym2_L(a, loc, N, f2=None, poly=(1.0,)):
    add = [p for p in loc if loc[p]["f"] >= 2]
    if add:
        sq = 2 ** (f2 / 2) * prod(p for p in loc if loc[p]["f"] == 1)
    else:
        sq = float(N)
    M = int(12 * sq) + 10
    ap, _ = lfun.ap_table(a, M)
    b = lfun.sym2_coeffs(ap, loc, M, {2: list(poly)})
    return lfun.lvalue_at_1(b, sq), lfun.theta_defect(b, sq)[0]


def genus0(N):
    if N == 1:
        return 0, [1]
    f = ec.factor(N)

    def kron(D, p):
        if p == 2:
            return 0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1)
        r = pow(D % p, (p - 1) // 2, p)
        return 0 if r == 0 else (1 if r == 1 else -1)

    def phi(n):
        return prod((p - 1) * p ** (e - 1) for p, e in ec.factor(n).items()) if n > 1 else 1

    divs = [1]
    for p, e in f.items():
        divs = [d * p ** k for d in divs for k in range(e + 1)]
    mu = Fr(N) * prod(Fr(p + 1, p) for p in f)
    n2 = 0 if N % 4 == 0 else prod(1 + kron(-4, p) for p in f)
    n3 = 0 if N % 9 == 0 else prod(1 + kron(-3, p) for p in f)
    ninf = sum(phi(gcd(d, N // d)) for d in divs)
    g = 1 + mu / 12 - Fr(n2, 4) - Fr(n3, 3) - Fr(ninf, 2)
    need(g.denominator == 1, "genus integral")
    return int(g), divs


def newdim(N):
    _, divs = genus0(N)

    def beta(n):
        r = 1
        for p, e in ec.factor(n).items():
            r *= {1: -2, 2: 1}.get(e, 0)
        return r

    return sum(beta(N // d) * genus0(d)[0] for d in divs)


def odd(n):
    while n % 2 == 0:
        n //= 2
    return n


def opt_scan(Fm, ks=(1, 2, 3)):
    a, loc = ec.local_data(Fm)
    N = ec.conductor(a)
    M = int(6.3 * N * max(ks)) + 10
    ap, _ = lfun.ap_table(a, M)
    an = lfun.an_table(ap, loc, M)
    Ps = [lfun.modsym_periods(an[:int(6.3 * N * k) + 10], N * k) for k in ks]
    res = {}
    for E, dg in ec.isogeny_class(Fm).items():
        w1, w2 = ec.periods(E, 30)
        vecs, err = [], 0.0
        for P in Ps:
            x, y = lfun.lattice_coords(P, w1, w2)
            xr, yr = np.rint(x), np.rint(y)
            err = max(err, float(np.max(np.abs(x - xr))), float(np.max(np.abs(y - yr))))
            vecs += list(set(zip(xr.astype(int).tolist(), yr.astype(int).tolist())))
        res[E] = (dg, err, lfun.index_of(vecs) if err < 1e-6 else None)
    return res


def comp(a):
    a2, loc = ec.local_data(a)
    return {p: (loc[p]["kod"], loc[p]["cp"], loc[p]["vdisc"], loc[p]["split"]) for p in loc}


def census_compute(r4):
    cen = md_table(r4, "| Triple | Quality | R | N |")
    mods = {r[0]: r for r in md_table(r4, "| Triple | Minimal Frey model |")}
    out, theta = {}, {}
    for r in cen:
        tri = r[0]
        a, b, c = triple(tri)
        Fm, Om = model(mods[tri][1]), model(mods[tri][2])
        cands = [ec.minimal_model((0, B - A, 0, -A * B, 0)) for A, B in ((a, b), (-a, -b))]
        cls = ec.isogeny_class(Fm)
        aO, loc = ec.local_data(Om)
        N = ec.conductor(Om)
        f2, poly = None, (1.0,)
        if any(loc[p]["f"] >= 2 for p in loc):
            srt = theta_search(Om, loc, N)
            f2, poly = srt[0][1], srt[0][2]
            theta[N] = (f2, poly, srt[0][3], srt[0][0], srt[1][0])
        L, td = sym2_L(Om, loc, N, f2, poly)
        AO, AF = ec.area(Om), ec.area(Fm)
        JO, JF = ec.jdrop(Om), ec.jdrop(Fm)
        out[tri] = dict(q=math.log(c) / math.log(rad(a * b * c)), R=rad(a * b * c), frey=Fm in cands, NF=ec.conductor(Fm), N=N,
                        cls=len(cls), Oin=Om in cls, deg=cls.get(Om), AO=AO, AF=AF, JO=JO, JF=JF, L=L, td=td,
                        HO=-mpmath.log(AO) / 2 - mpmath.log(JO) / 12, HF=-mpmath.log(AF) / 2 - mpmath.log(JF) / 12,
                        m=N * L / (2 * math.pi * float(AO)), g=genus0(N)[0], nd=newdim(N), a=a, b=b, c=c)
    return out, theta


def census_compare(r4, comp_):
    out, theta = comp_
    fails = []
    cen = md_table(r4, "| Triple | Quality | R | N |")
    mods = {r[0]: r for r in md_table(r4, "| Triple | Minimal Frey model |")}
    ars = {r[0]: r for r in md_table(r4, "| Triple | A(O) |")}
    fod = {r[0]: r for r in md_table(r4, "| Triple | Fourier odd")}
    need(len(cen) == len(mods) == len(ars) == len(fod) == 18, "18 census rows")
    for r in cen:
        tri = r[0]
        o = out[tri]
        N, m, rr = int(r[3]), int(r[5].split()[0]), int(r[6])
        v, d = [int(x) for x in r[5].split("(")[1].rstrip(")").replace("2^", "").split("×")]
        Fo, Fn = [int(x) for x in r[7].split("×")]
        st, Hn = r[8].split("×")
        s, t = [int(x) for x in st.strip(" ()").split(",")]
        Hn = int(Hn)
        dg, cs = [int(x) for x in mods[tri][3].split("/")]
        g, nd = [int(x) for x in mods[tri][4].split("/")]
        ar = ars[tri]
        fo = fod[tri]
        checks = {
            "quality": close(r[1], o["q"]), "R": o["R"] == int(r[2]), "Frey model": o["frey"], "N": o["N"] == o["NF"] == N,
            "class size": o["cls"] == cs, "optimal in class": o["Oin"], "degree": o["deg"] == dg,
            "A(O)": close(ar[1], o["AO"]), "L": close(ar[2], o["L"], 5e-14), "J": o["JO"] == int(ar[3]),
            "H_O/12": close(ar[4], o["HO"]), "H_F/12": close(ar[5], o["HF"]), "theta": o["td"] < 1e-12,
            "m integral": abs(o["m"] - m) < 1e-6 * m, "m split": m == 2 ** v * d and d % 2 == 1,
            "r=F_old*F_new": rr == Fo * Fn, "Smith s|t": t % s == 0, "m=s*new": s * Hn == m,
            "genus": o["g"] == g, "new dim": o["nd"] == nd,
            "ARS": rr == (2 * m if N in (3360, 1056) else m),
            "odd parts": [int(x) for x in fo[1].split("×")] == [odd(Fo), odd(Fn)] and [int(x) for x in fo[2].split("×")] == [odd(s), odd(Hn)],
        }
        if r[9] != "—":
            Bc, Bo, Bn = [int(x) for x in r[9].split("×")]
            checks["Brandt"] = Bc * Bo * Bn == m and [int(x) for x in fo[3].split("×")] == [odd(Bc), odd(Bo), odd(Bn)] and N % 4 == 2
        else:
            checks["Brandt"] = fo[3] == "—" and N % 4 != 2
        fails += [f"{tri}:{k}" for k, ok in checks.items() if not ok]
    return fails


def additional_compute(r4):
    rows = md_table(r4, "| Additional triple |")
    out = {}
    for r in rows:
        tri = r[0]
        a, b, c = triple(tri)
        N = int(r[2])
        cands = [ec.minimal_model((0, B - A, 0, -A * B, 0)) for A, B in ((a, b), (-a, -b))]
        Fm = [E for E in cands if ec.conductor(E) == N]
        need(len(Fm) == 1, "additional Frey model " + tri)
        Fm = Fm[0]
        res = opt_scan(Fm)
        good = [E for E, (dg, err, idx) in res.items() if idx == 1]
        need(len(good) == 1, "unique optimal member " + tri)
        Om = good[0]
        aO, loc = ec.local_data(Om)
        L, td = sym2_L(Om, loc, N)
        AO = ec.area(Om)
        out[tri] = dict(q=math.log(c) / math.log(rad(a * b * c)), F=Fm, O=Om, deg=res[Om][0], cls=len(res), AO=AO, L=L, td=td,
                        m=N * L / (2 * math.pi * float(AO)), compF=comp(Fm), compO=comp(Om))
    return out


def additional_compare(r4, out):
    fails = []
    for r in md_table(r4, "| Additional triple |"):
        tri = r[0]
        o = out[tri]
        m = int(r[4].split()[0])
        v, d = [int(x) for x in r[4].split("(")[1].rstrip(")").replace("2^", "").split("×")]
        Fo, Fn = [int(x) for x in r[5].split("×")]
        checks = {"quality": close(r[1], o["q"]), "A(O)": close(r[6], o["AO"]), "L": close(r[7], o["L"], 5e-14), "theta": o["td"] < 1e-12,
                  "m": abs(o["m"] - m) < 1e-6 * m, "split": m == 2 ** v * d and d % 2 == 1, "r=m": Fo * Fn == m}
        fails += [f"{tri}:{k}" for k, ok in checks.items() if not ok]
    return fails


MK = set(range(1, 20)) | {21, 25, 27, 37, 43, 67, 163}


def stage_block3(r4, census=None, extra=None):
    t0 = time.time()
    census = census or census_compute(r4)
    fails = census_compare(r4, census)
    need(not fails, "census: " + ", ".join(fails[:6]))
    theta = census[1]
    need(set(theta) == {3360, 1056, 24} and all(v[0] == (4 if N == 24 else 6) and v[1] == (1.0,) and v[2] == 1.0 and v[3] < 1e-12 and v[4] > 1e-6 for N, v in theta.items()), "theta search at 2")
    extra = extra or additional_compute(r4)
    fails = additional_compare(r4, extra)
    need(not fails, "additional: " + ", ".join(fails))
    o510 = extra["81+544=625"]
    need(o510["deg"] == 8 and o510["compF"][2][1:] == (2, 2, True) and o510["compO"][2][1:] == (16, 16, True), "N=510 multiplier 8 at split 2")
    c81 = (comp(model("[1,1,1,-104,101]")), comp(model("[1,1,1,-4,5]")))
    need(c81[0][2][2:] == (2, True) and c81[1][2][2:] == (8, True), "32+49=81: 2 -> 8")
    c128 = comp(model("[1,0,1,-334,-2368]"))
    need(prod(x[1] for x in c128.values()) == 8 and prod(x[2] for x in c128.values()) == 72, "3+125=128 Tamagawa 8 / geometric 72")
    F256 = [ec.minimal_model((0, B - A, 0, -A * B, 0)) for A, B in ((81, 175), (-81, -175))]
    F256 = [E for E in F256 if ec.conductor(E) == 210][0]
    c256 = comp(F256)
    need({p: c256[p][2] for p in c256} == {2: 8, 3: 8, 5: 4, 7: 2} and prod(x[1] for x in c256.values()) == 512, "81+175=256 orders 8,8,4,2")
    need(5 * 3 * 2 * 17 == 510 and c256[7][3] is False and c256[7][1] == 2, "81+175=256 fibre at 7 is nonsplit I2 with c7=2 (report says split)")
    need(c256[2][3] and c256[3][3] and c256[5][3], "81+175=256 split at 2,3,5")
    ap7 = 7 + 1 - (1 + sum(1 for X in range(7) for Y in range(7) if (Y * Y + F256[0] * X * Y + F256[2] * Y - (X ** 3 + F256[1] * X * X + F256[3] * X + F256[4])) % 7 == 0))
    need(ap7 == -1, "a_7 = -1 confirms nonsplit")
    mods = {r[0]: r for r in md_table(r4, "| Triple | Minimal Frey model |")}
    for tri in ("1+4374=4375", "3+125=128", "1+512=513", "13+243=256", "49+576=625"):
        res = opt_scan(model(mods[tri][1]), (1, 2) if tri.startswith("1+4374") else (1, 2, 3))
        good = [E for E, (dg, err, idx) in res.items() if idx == 1]
        need(good == [model(mods[tri][2])] and all(err < 1e-9 for dg, err, idx in res.values()), "modular-symbol optimality " + tri)
    deg_ok = sorted(d for d in MK if (d % 2 and 4 * d in MK) or (d % 2 == 0 and 2 * d in MK and (2 * d) % 4 == 0))
    need(deg_ok == [1, 2, 3, 4, 6, 8], "full-2-torsion isogeny degrees")
    need(all(int(mods[t][3].split("/")[0]) in deg_ok for t in mods), "census degrees allowed")
    # semistable Legendre-form period area and the K(1-x) bounds
    mpmath.mp.dps = 30
    for tri, o in census[0].items():
        if o["N"] in (3360, 1056, 24):
            continue
        a, b, c = o["a"], o["b"], o["c"]
        x = mpmath.mpf(min(a, b)) / c
        AFl = 16 * mpmath.ellipk(x) * mpmath.ellipk(1 - x) / c
        need(abs(AFl / o["AF"] - 1) < 1e-20, "A_F = 16K(x)K(1-x)/c " + tri)
    for k in range(1, 400):
        x = mpmath.mpf(10) ** (-k / 10) if k < 300 else mpmath.mpf(k - 299) / 200
        if x > 0.5:
            continue
        Y = 1 + mpmath.log(1 / x)
        need(Y / 3 <= mpmath.ellipk(1 - x) <= 3 * Y and mpmath.pi / 2 <= mpmath.ellipk(x) <= mpmath.pi / mpmath.sqrt(2), "K bounds")
    need(2 * 8 * 48 == 768 and Fr(240, 16) == 15, "localization constants")
    say(f"[block3] 18 census rows: Frey model, N, class/degree, A(O), L(1,Sym^2), J, H/12 (O and F), m_f=NL/(2 pi A B) integral, r/s/t/Brandt arithmetic, genus/new dim (737/48 at 3360) all match; "
        f"theta search at 2 picks f2=6,6,4 with trivial factor (next best >1e-6); 8 additional rows match; N=510 F->O degree 8 with split I2->I16 at 2; 32+49: I2->I8; "
        f"modular symbols: optimal model is the unique index-1 lattice in each of the five rows; A_F=16K(x)K(1-x)/c on 15 semistable rows; erratum: 81+175=256 has nonsplit I2 at 7 ({time.time() - t0:.1f}s)")
    return census, extra


# ============================================================================
# Block 4: the contracted implication register (gate data exported by the
# pinned F13 checker's --dag option; digests must match the printed ones)
# ============================================================================
FILES = 'AbcInequalityFields AbcInequalityRationals AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface ClassGroupsAndFields DedekindConjecture EffectiveFaltings EffectiveFaltingsCosets EffectiveMordell EffectiveMordellSharp EffectiveRidout EffectiveRoth EffectiveShafarevich EffectiveSubspace ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation FueterPolyaConjecture FueterPolyaExplicit HeightConjecture LangSilvermanConjecture MordellPlaneCurves PolynomialValues SerreUniformityQuestion ShafarevichVarieties SharpMordellConjecture SkolemPositivity SkolemProblem SzpiroConjecture SzpiroConjectureSharp TorsionConjecture UniformBombieriLang UniformMordellCount UniformMordellCountSharp VojtaConjecture ZilberPinkConjecture ZilberPinkHeights'
QUAL_GATES = '0>1;0,1>32;0,1>33;1,23>32;1,29>32;2>0;3>9;5>37;5,17,26>21;6>5;6>7;6>16;6>36;6,17,26,35>21;6,36>37;7>37;10>12;11>10;12>25;13>12;14>15;16>12;17>14;17>22;17>30;17>31;17,26,38>21;20>22;21>22;23>1;23>16;25>12;28>16;29>1;30>31;32>1;33>32;35>36;36,38>37;37>36;38>1;38>12;38>14;38>16;38>22;38>36'
EXACT_GATES = '0,1>33;2>0;3>9;5,6>7;5,17,26>21;6,17,26,35>21;11>10;12>25;17>14;17>22;17>30;17>31;17,26,38>21;25>12;33>32;35>36;37>36'
FREE_22 = ("AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau BombieriLangHeights ClassGroupsAndFields EffectiveFaltingsCosets "
           "EffectiveMordellSharp EffectiveSubspace ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation HeightConjecture "
           "LangSilvermanConjecture PolynomialValues SerreUniformityQuestion ShafarevichVarieties SharpMordellConjecture "
           "TorsionConjecture UniformBombieriLang VojtaConjecture ZilberPinkConjecture ZilberPinkHeights").split()
PRINTED_ADD = "AbcInequalityRationals BombieriLangConjecture EffectiveMordell EffectiveRoth EffectiveShafarevich UniformMordellCountSharp".split()


def decode(s):
    names = FILES.split()
    out = []
    for g in s.split(";"):
        xs, y = g.split(">")
        out.append([sorted(names[int(i)] for i in xs.split(",")), names[int(y)]])
    return sorted(out)


def closure(S, gates):
    S = set(S)
    while True:
        new = {y for xs, y in gates if y not in S and set(xs) <= S}
        if not new:
            return S
        S |= new


def register(gates):
    allf = set(FILES.split())
    single = sorted(f for f in allf if f not in closure(allf - {f}, gates))
    rest = sorted(allf - set(single))
    pairs = [[f, g] for i, f in enumerate(rest) for g in rest[i + 1:] if not ({f, g} & closure(allf - {f, g}, gates))]
    return single, pairs


def stage_block4(r6, r5, K_qual=22, K_exact=28):
    allf = set(FILES.split())
    need(len(allf) == 41, "41 files")
    dig = re.findall(r"`([0-9a-f]{64})` for printed bounds and `([0-9a-f]{64})` for free bounds", r6)
    need(len(dig) == 1, "printed digests in F13")
    qual, exact = decode(QUAL_GATES), decode(EXACT_GATES)
    canon = lambda G: sha(json.dumps(G, separators=(",", ":")).encode())
    need((canon(exact), canon(qual)) == dig[0], "canonical gate-list digests")
    need(len(qual) == 46 and len(exact) == 17, "gate counts")
    sq, pq = register(qual)
    se, pe = register(exact)
    need(sq == sorted(FREE_22) and not pq and len(sq) == K_qual, "free register: 22 singleton mandatory blocks")
    basis_e = sorted(FREE_22 + PRINTED_ADD)
    need(closure(FREE_22, qual) == allf and closure(basis_e, exact) == allf, "bases generate all 41")
    need(len(se) + len(pe) == K_exact and pe == [["EffectiveMordell", "MordellPlaneCurves"]] and len(basis_e) == K_exact, "printed register: 27 singletons + 1 pair = 28")
    need(all(len(set(b) & set(basis_e)) >= 1 for b in [[s] for s in se] + pe), "printed basis meets every block")
    need(sum(1 for xs, y in qual if y == "BombieriLangConjecture") == 1 and [["BombieriLangHeights"], "BombieriLangConjecture"] in qual, "sole free BLC gate is BLH -> BLC")
    need(not any(y == "BombieriLangConjecture" for xs, y in exact), "no printed-bound gate into BLC")
    def scc_count(gates):
        names = FILES.split()
        adj = {f: set() for f in names}
        for xs, y in gates:
            for x in xs:
                adj[x].add(y)
        reach = {}
        for f in names:
            seen, st = {f}, [f]
            while st:
                u = st.pop()
                for v in adj[u] - seen:
                    seen.add(v)
                    st.append(v)
            reach[f] = seen
        return len({frozenset(g for g in names if g in reach[f] and f in reach[g]) for f in names})

    need(scc_count(qual) == 37 and scc_count(exact) == 40, "premise-incidence SCC counts 37/40")
    cut = [g for g in qual if g != [["BombieriLangHeights"], "BombieriLangConjecture"]]
    s2, p2 = register(cut)
    need(len(s2) + len(p2) == 23 and "BombieriLangConjecture" in s2 and closure(FREE_22 + ["BombieriLangConjecture"], cut) == allf, "sensitivity: deleting BLH->BLC restores 23")
    need("The 22 free representatives are " + ", ".join(sorted(FREE_22)[:-1]) + " and " + sorted(FREE_22)[-1] + "." in r5, "r5 lists the same 22")
    # polynomial identities used in the FewIfBelow / sector discussion
    x, y, s, t = sympy.symbols("x y s t")
    q = x ** 2 - 2 * y ** 2
    need(sympy.expand(q.subs({x: 3 * x + 4 * y, y: 2 * x + 3 * y}, simultaneous=True) - q) == 0, "Pell automorph")
    a6 = sympy.expand((2 + sympy.sqrt(3)) ** 6)
    need(a6 == 1351 + 780 * sympy.sqrt(3) and 1351 % 10 == 1 and (3 * 780) % 10 == 0, "(2+sqrt3)^6 and a mod 10")
    F = (x ** 3 - y ** 2) ** 2 + x ** 2
    need(sympy.expand(F.subs({x: s ** 2, y: s ** 3})) == s ** 4, "sextic obstruction F(s^2,s^3)=s^4")
    need(sympy.expand(x ** 6 + x ** 3 * y ** 2 + y ** 4 - ((x ** 3 + y ** 2 / 2) ** 2 + sympy.Rational(3, 4) * y ** 4)) == 0, "positive sextic decomposition")
    need(len(sympy.factor_list(y ** 2 + x ** 6 + x + 1)[1]) == 1, "y^2+x^6+x+1 irreducible")
    need(all(Fr(1) + Fr(1, a) <= Fr(3, 4) * b for a in range(2, 40) for b in range(2, 40)), "(1+1/d_{k-1})/d_k <= 3/4")
    say(f"[block4] gate digests {dig[0][0][:12]}/{dig[0][1][:12]} reproduce; free register: 22 singleton blocks = basis (K_qual={K_qual}); printed: 27 singletons + [EffectiveMordell, MordellPlaneCurves] (K_exact={K_exact}); SCCs 37/40; "
        "BLH->BLC is the only free gate into BLC and its deletion restores 23; FewIfBelow/sector identities")


# ============================================================================
# Privacy scan and driver
# ============================================================================
PRIV = re.compile("|".join(["/" + "Us" + "ers/", "/" + "Vol" + "umes/", "/" + "tm" + "p/", "/\\." + "vol/", "sand" + "box:", "art" + "us@", "ly" + "tiq", "perc" + "ivio", "oper" + "ator@"]), re.I)


def privacy_hits(text):
    return [m.group(0) for m in PRIV.finditer(text)]


def stage_privacy(paths):
    for p in paths:
        if os.path.exists(p):
            need(not privacy_hits(open(p, encoding="utf-8").read()), "privacy hit in " + os.path.basename(p))
    say(f"[privacy] 0 hits across {sum(os.path.exists(p) for p in paths)} deliverable file(s)")


def stage_ledger(report_path, verifier_sha):
    if not os.path.exists(report_path):
        say("[ledger] report not present yet; skipped")
        return
    txt = open(report_path, encoding="utf-8").read()
    rows = re.findall(r"^\| (E1|T2|Z5|BL)-(\d\d) \|.*\| (VERIFIED|QUALIFIED|REFUTED) \|$", txt, re.M)
    blocks = {"E1": "1", "T2": "2", "Z5": "3", "BL": "4"}
    tally = {b: [0, 0, 0, 0] for b in blocks.values()}
    for blk, num, verdict in rows:
        t = tally[blocks[blk]]
        t[0] += 1
        t[1 + ("VERIFIED", "QUALIFIED", "REFUTED").index(verdict)] += 1
    for blk in blocks:
        ids = sorted(int(n) for b, n, v in rows if b == blk)
        need(ids == list(range(1, len(ids) + 1)), "ledger ids contiguous " + blk)
    head = {m[0]: [int(x) for x in m[1:]] for m in re.findall(r"^\| ([1-4]) \| .*? \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", txt, re.M)}
    need(head == tally, "header table equals ledger tallies")
    tot = [sum(t[i] for t in tally.values()) for i in range(4)]
    need(f"| **Total** | | **{tot[0]}** | **{tot[1]}** | **{tot[2]}** | **{tot[3]}** |" in txt, "total row")
    need(verifier_sha in txt, "report quotes the verifier SHA-256")
    say(f"[ledger] {tot[0]} claims: {tot[1]} VERIFIED, {tot[2]} QUALIFIED, {tot[3]} REFUTED; header table and verifier SHA consistent")


def expect_fail(fn, label):
    try:
        fn()
    except Fail:
        return label
    raise SystemExit("MUTATION NOT DETECTED: " + label)


def selftest(files, r1, r4, r5, r6, census, extra):
    done = []
    bad = dict(REPORTS)
    k0 = list(bad)[0]
    bad[k0] = (bad[k0][0], "0" * 64)
    done.append(expect_fail(lambda: stage_custody(reports=bad), "report SHA"))
    done.append(expect_fail(lambda: stage_custody(tar_sha=TAR_SHA[:-1] + "0"), "TAR SHA"))
    an = json.loads(json.dumps(ANCHORS))
    an["LangSilvermanConjecture"]["archSqNorm"] = 31
    done.append(expect_fail(lambda: stage_anchors(files, an), "anchor line"))
    cv = dict(B1_CURVES)
    cv["x^3-150x+375"] = ((0, 0, 0, -150, 375), 6750001, 12, (1, 12), 12)
    done.append(expect_fail(lambda: stage_block1_curves(cv), "J_E digit"))
    done.append(expect_fail(lambda: stage_block1_strata(r1.replace("| II-qH | 7 | 4 | 7 |", "| II-qH | 7 | 3 | 7 |")), "k6 rounding"))
    sp = list(T_ART["A5"][0])
    sp[2] = 5
    done.append(expect_fail(lambda: check_artin("A5", [tuple(sp)], GROUP_COUNTS["A5"]), "C bound"))
    v = list(T_ART["S5"][1])
    v[1] = (0, 1, 1, 0, -1, 0, 0)
    done.append(expect_fail(lambda: check_artin("S5", [tuple(v)], GROUP_COUNTS["S5"]), "pole vector"))
    done.append(expect_fail(lambda: check_artin("SL25", T_ART["SL25"], (76, 31, 9)), "column count"))
    ex = dict(B2_EXPECT, D2=16)
    done.append(expect_fail(lambda: stage_block2(ex), "Raynaud D"))
    ex = dict(B2_EXPECT, bolza=[Fr(29, 16), Fr(50, 16), Fr(73, 16), Fr(6)])
    done.append(expect_fail(lambda: stage_block2(ex), "Bolza alpha_2"))
    for old, new, lab in (("| 1+4374=4375 | 0.008011895251498157 |", "| 1+4374=4375 | 0.008011895251498158 |", "A(O) last digit"),
                          ("| 1+512=513 | 0.4419386506822891 | 1.461464440337753 |", "| 1+512=513 | 0.4419386506822891 | 1.461464440347753 |", "L digit"),
                          ("| 1+4374=4375 | 1.567887 | 210 | 3360 | 3360/8 | 107520 ", "| 1+4374=4375 | 1.567887 | 210 | 3360 | 3360/8 | 107522 ", "m_f"),
                          ("| 1 / 4 | 737 / 48 |", "| 1 / 4 | 737 / 49 |", "new dimension"),
                          ("| 2 / 4 | 17 / 3 |", "| 4 / 4 | 17 / 3 |", "isogeny degree")):
        mut = r4.replace(old, new)
        need(mut != r4, "mutation applied: " + lab)
        done.append(expect_fail(lambda: need(not census_compare(mut, census), lab), lab))
    mods = {r[0]: r for r in md_table(r4, "| Triple | Minimal Frey model |")}
    res = opt_scan(model(mods["3+125=128"][1]))
    done.append(expect_fail(lambda: need([E for E, (dg, err, idx) in res.items() if idx == 1] == [model(mods["3+125=128"][1])], "Frey claimed optimal"), "optimality"))
    done.append(expect_fail(lambda: stage_block4(r6, r5, K_qual=21), "K_qual=21"))
    done.append(expect_fail(lambda: stage_block4(r6.replace("09ef11b98b78", "09ef11b98b79"), r5), "register digest"))
    done.append(expect_fail(lambda: need(not privacy_hits("see " + "/" + "Us" + "ers/x"), "privacy"), "privacy detector"))
    say(f"[selftest] {len(done)} mutation controls rejected: " + ", ".join(done))


def main():
    global ROOT
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--details", action="store_true")
    args = ap.parse_args()
    ROOT = find_root()
    t0 = time.time()
    times = {}

    def run(name, fn, *a):
        t = time.time()
        r = fn(*a)
        times[name] = time.time() - t
        return r

    try:
        files = run("custody", stage_custody)
        run("anchors", stage_anchors, files)
        r1, r4, r5, r6 = (pinned(p).decode() for p in (E12, Z5, GEO, F13))
        run("block1_curves", stage_block1_curves)
        run("block1_strata", stage_block1_strata, r1)
        run("block1_artin", stage_block1_artin)
        run("block1_models", stage_block1_models)
        run("block2", stage_block2)
        run("block2_x4", x4_model_check)
        census, extra = run("block3", stage_block3, r4)
        run("block4", stage_block4, r6, r5)
        me = os.path.abspath(__file__)
        rep = os.path.join(ROOT, "attacks/wave-19/opus55_audit_w19_flagship_e12_torsors_z5_kqual22.md")
        run("privacy", stage_privacy, [me, rep])
        run("ledger", stage_ledger, rep, sha(open(me, "rb").read()))
        if args.details:
            for tri, o in census[0].items():
                say(f"  {tri}: N={o['N']} deg={o['deg']} A(O)={mpmath.nstr(o['AO'], 17)} L={o['L']:.15f} m={o['m']:.9f}")
            for N, v in census[1].items():
                say(f"  theta N={N}: f2={v[0]} local={v[1]} eps={v[2]} defect={v[3]:.1e} next={v[4]:.1e}")
        if args.selftest:
            run("selftest", selftest, files, r1, r4, r5, r6, census, extra)
        say("[timing] " + ", ".join(f"{k} {v:.2f}s" for k, v in times.items()))
    except Fail as e:
        print("FAIL:", e)
        return 1
    print(f"ALL STAGES PASS ({time.time() - t0:.1f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
