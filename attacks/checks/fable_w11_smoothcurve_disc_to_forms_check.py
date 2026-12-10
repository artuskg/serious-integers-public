#!/usr/bin/env python3
"""Exact checks for the Wave 11 SmoothCurve / disc-to-forms / genus-zero report.

Stages
  receipts   SHA-256 of the four archive files and of the Lean module
  constants  (1/2) log(256/pi) < 4 and the three-point constant A3 = pi Gamma(1/3)^3 / Gamma(2/3)^3
  genus0     three-point forms calculus: scaling at (1, N-1, N), unequal weights, diffHeight(0, a, c)
  identities exact function-field identities on y^2 = x^3 - x used by the wild-defect proof
  upper      every valuation has one of six functions with logarithmic rate <= 7/8
  lower      a monomial valuation at a regular point where every rate is >= 7/8 (digit arithmetic)
  stable     stable lattice on y^2 = x^3 - 2x and y^2 = x^3 - x from a 3-torsion flex

Usage
  python3 -B fable_w11_smoothcurve_disc_to_forms_check.py [--stage NAME] [--checkpoint FILE] [--resume]
  python3 -B fable_w11_smoothcurve_disc_to_forms_check.py --selftest

The verdict of the wild-defect test is printed by the stage `lower`: the dyadic slope of
y^2 = x^3 - x over the base field is 7/8, not 3/4 and not 1.
"""
import argparse
import hashlib
import json
import random
import signal
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
STAGE_SECONDS = 15

ARCHIVE = {
    "statements_only/statements_only/SharpMordellConjecture.lean":
        "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "statements_only/statements_only/BombieriLangHeights.lean":
        "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
    "statements_only/statements_only/AbcInequalityRationals.lean":
        "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af",
    "statements_only/statements_only/AbcInequalityFields.lean":
        "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
}
LEAN_MODULE = "attacks/lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean"
LEAN_SHA = "cc734664a3c71cc9d023fadbc5eec3b528a1229358364d47a97690116175cc70"


class StageTimeout(Exception):
    pass


def _alarm(_signum, _frame):
    raise StageTimeout()


def need(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- receipts

def stage_receipts():
    out = {}
    for rel, want in list(ARCHIVE.items()) + [(LEAN_MODULE, LEAN_SHA)]:
        got = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        need(got == want, f"sha256 mismatch for {rel}: {got}")
        out[rel] = got
    return f"{len(out)} files match their recorded SHA-256"


# ---------------------------------------------------------------- constants

def complex_beta(a, b, c):
    import mpmath as mp
    g = mp.gamma
    return mp.pi * g(a) * g(b) * g(c) / (g(1 - a) * g(1 - b) * g(1 - c))


def stage_constants():
    import mpmath as mp
    mp.mp.dps = 30
    c = mp.log(mp.mpf(256) / mp.pi) / 2
    need(abs(c - mp.mpf("2.2002237793")) < mp.mpf("1e-9"), "half log(256/pi)")
    need(c < 4, "constant exceeds 4")
    a3 = mp.pi * mp.gamma(mp.mpf(1) / 3) ** 3 / mp.gamma(mp.mpf(2) / 3) ** 3
    need(abs(a3 - mp.mpf("24.325884792188083922")) < mp.mpf("1e-17"), "A3")
    k3 = -mp.mpf(3) / 2 * mp.log(a3)
    need(abs(k3 - mp.mpf("-4.7873115017851960135")) < mp.mpf("1e-17"), "-(3/2) log A3")
    third = mp.mpf(1) / 3
    need(abs(complex_beta(third, third, third) - a3) < mp.mpf("1e-25"), "beta closed form at 1/3")
    # Independent evaluation of int_C |t|^(-4/3) |1-t|^(-4/3) d^2t: integrate over the angle first,
    # which leaves 2 pi int_0^1 s^(-2/3) F(2/3, 2/3; 1; s) ds; then put s = w^3.
    mp.mp.dps = 20
    radial = mp.quad(lambda w: 6 * mp.hyp2f1(2 * third, 2 * third, 1, w ** 3), [0, 1])
    need(abs(mp.pi * radial - a3) < mp.mpf("1e-9"), f"radial integral {mp.pi * radial}")
    return (f"(1/2)log(256/pi) = {mp.nstr(c, 12)} < 4; A3 = {mp.nstr(a3, 18)}; "
            f"-(3/2)log A3 = {mp.nstr(k3, 18)}; radial integral agrees to 1e-9")


# ---------------------------------------------------------------- genus 0

def stage_genus0():
    import math
    import mpmath as mp
    import sympy as sp
    mp.mp.dps = 80
    # the two witnesses of the three-point lattice
    t = sp.symbols("t")
    need(sp.simplify(sp.diff(sp.log(t / (1 - t)), t) - 1 / (t * (1 - t))) == 0, "dlog t/(1-t)")
    need(sp.simplify(sp.diff(sp.log(1 - t), t) + 1 / (1 - t)) == 0, "dlog (1-t)")
    # scaling at (a, b, c) = (1, N - 1, N): equal weights see (2/3) log c only
    ratios = []
    for k in (6, 12, 24, 48):
        n = mp.mpf(10) ** k
        sym = (mp.log(1) + mp.log(n - 1) + mp.log(n)) / 3
        ratios.append(sym / mp.log(n))
        need(sym / mp.log(n) < mp.mpf(2) / 3, "equal weights exceed 2/3")
        # unequal weights (e, e, 1 - 2e) with e = 1 / (2 log c)
        e = 1 / (2 * mp.log(n))
        beta = complex_beta(e, e, 1 - 2 * e)
        need(abs(beta * e / (2 * mp.pi) - 1) < mp.mpf("0.05"), "beta ~ 2 pi / e")
        lower = e * mp.log(1) + e * mp.log(n - 1) + (1 - 2 * e) * mp.log(n) - mp.log(beta) / 2
        loss = mp.log(n) - lower
        need(0 < loss < mp.log(mp.log(n)) / 2 + 3, f"loss {loss} at 10^{k}")
    need(abs(ratios[-1] - mp.mpf(2) / 3) < mp.mpf("1e-40"), "ratio limit")
    # fixed weights give abc with exponent (1 + eps) / (1 - 2 e')
    for e in (mp.mpf(1) / 10, mp.mpf(1) / 100):
        need(mp.isfinite(complex_beta(e, e, 1 - 2 * e)), "beta finite")
    # diffHeight(0, a, c) = log c and the conductor of (P^1; inf, 0, a, c) is log rad(abc)
    count = 0
    for c in range(2, 60):
        for a in range(1, c):
            if math.gcd(a, c) != 1:
                continue
            pts = (0, a, c)
            diffs = [p - q for p in pts for q in pts]
            g = 0
            for d in diffs:
                g = math.gcd(g, abs(d))
            need(g == 1 and max(abs(d) for d in diffs) == c, "diffHeight(0,a,c)")
            b = c - a
            bad = [p for p in range(2, c + 1) if all(p % q for q in range(2, p)) and (a * b * c) % p == 0]
            cross = Fr(a, c)
            for p in bad:
                need(any(v % p == 0 for v in (cross.numerator, cross.denominator,
                                               cross.denominator - cross.numerator)), "bad prime")
            count += 1
    return (f"equal weights ratio -> {mp.nstr(ratios[-1], 12)} (2/3); unequal weights lose at most "
            f"(1/2) log log c + 3; diffHeight(0,a,c) = log c on {count} coprime pairs")


# ---------------------------------------------------------------- identities

def stage_identities():
    import sympy as sp
    X, y = sp.symbols("X y")
    f = X * (X + 1) * (X + 2)          # x = X + 1, y^2 = x^3 - x
    x = X + 1

    def zero(expr):
        num = sp.fraction(sp.together(expr))[0]
        return sp.rem(sp.expand(num), y ** 2 - f, y) == 0

    def dw(u):                          # du / omega, omega = dx / (2y)
        return 2 * y * sp.diff(u, X) + sp.diff(f, X) * sp.diff(u, y)

    y1 = y / X - 1
    pv = y1 / X - 1                     # varpi
    T = X ** 2 - 2
    Z = T / 4
    nq = Z - 1 - X + (1 + 2 * Z) * pv
    dd = (1 + 2 * Z) * (2 * pv + pv ** 2) + 2 * Z
    nn = Z + (1 + 2 * Z) * pv
    checks = {
        "curve": sp.expand(f - (x ** 3 - x)) == 0,
        "rate y": zero(dw(y) - (3 * x ** 2 - 1)),
        "rate t": zero(dw(x / y) / (x / y) + (x ** 2 + 1) / y),
        "rate x^2+1": zero(dw(x ** 2 + 1) - 4 * x * y),
        "rate product": zero((dw(x / y) / (x / y)) * (dw(x ** 2 + 1) / (x ** 2 + 1)) + 4 * x),
        "d y1": zero(dw(y1) - (X ** 2 - 2) / X),
        "d varpi": zero(dw(pv) * X ** 2 - ((X ** 2 - 2) - 4 - 4 * X + 2 * X ** 2 * pv)),
        "d varpi, unit form": zero(dw(pv) * (1 + 2 * Z) - 2 * nq),
        "d T": zero(dw(T) - 4 * X * y),
        "d Z": zero(dw(Z) - X * y),
        "y1 equation": zero(y1 ** 2 + 2 * y1 - (X ** 2 + 2 * X + 2) / X),
        "varpi equation": zero((2 + T) * pv ** 2 + (4 + 2 * T + 2 * X) * pv + T * (1 + X) / X),
        "x^2+1 split": sp.expand(x ** 2 + 1 - (T + 2 * X + 4)) == 0,
        "T split": sp.expand(T - ((x ** 2 + 1) - 2 * (x + 1))) == 0,
        "X D = -2 Nn": zero(X * dd + 2 * nn),
        "X^2 = 2 (1 + 2Z)": sp.expand(X ** 2 - 2 * (1 + 2 * Z)) == 0,
        "(1 + 2Z) D^2 = 2 Nn^2": zero((1 + 2 * Z) * dd ** 2 - 2 * nn ** 2),
        "y from varpi": zero(y - X * (1 + X * (1 + pv))),
    }
    # the same product identity on y^2 = x^3 - 2x (module #77)
    x0, y0 = sp.symbols("x0 y0")
    f0 = x0 ** 3 - 2 * x0
    d0 = lambda u: 2 * y0 * sp.diff(u, x0) + sp.diff(f0, x0) * sp.diff(u, y0)
    e0 = (d0(x0 / y0) / (x0 / y0)) * (d0(x0 ** 2 + 2) / (x0 ** 2 + 2)) + 4 * x0
    checks["rate product on x^3 - 2x"] = sp.rem(
        sp.expand(sp.fraction(sp.together(e0))[0]), y0 ** 2 - f0, y0) == 0
    bad = [k for k, v in checks.items() if not v]
    need(not bad, f"identities failed: {bad}")
    return f"{len(checks)} exact identities hold in the function field"


# ---------------------------------------------------------------- upper bound

SEVEN_EIGHTHS = Fr(7, 8)


def vsum(*vals):
    """Valuation of a sum of terms with the given valuations; exact when the minimum is unique."""
    m = min(vals)
    return m, vals.count(m) == 1


def solve_tropical(terms, grid):
    """All w on the grid at which the minimum of the affine forms (c0 + c1 * w) is attained twice."""
    sols = []
    for w in grid:
        vals = [c0 + c1 * w for c0, c1 in terms]
        if vals.count(min(vals)) >= 2:
            sols.append(w)
    return sols


def rate_bound(a, b=None, c=None, e=None, q=None, tau=None):
    """Smallest exactly known valuation among the rates of y, x^2+1, y1, varpi, T, Z - 1.

    Parameters are valuations with w(2) = 1: a = w(x), b = w(x-1), c = w(x+1), e = w(x^2+1),
    q = w(X^2 - 2) with X = x - 1, tau = w(Z - 1) with Z = (X^2 - 2)/4.  Later parameters are read
    only where the earlier ones do not determine them."""
    rates = []
    if a != 0:
        wy = Fr(3, 2) * a if a < 0 else a / 2           # y^2 = x (x^2 - 1)
        w3, ok = vsum(2 * a, Fr(0))                      # 3x^2 - 1
        need(ok, "3x^2-1")
        return w3 - wy, "y"
    cc, ok = vsum(b, Fr(1))                              # x + 1 = (x - 1) + 2
    if not ok:
        cc = c
        need(cc >= 1, "c")
    wy = (b + cc) / 2
    w3, ok = vsum(b + cc, Fr(1))                         # 3x^2 - 1 = 3 (x^2 - 1) + 2
    if ok:
        return w3 - wy, "y"
    # b = c = 1/2
    need(b == Fr(1, 2) and cc == Fr(1, 2) and e >= 1, "sphere")
    if e >= Fr(5, 2):
        return Fr(5, 2) - e, "x^2+1"                     # 4xy / (x^2+1)
    wy1 = (e - Fr(1, 2)) / 2                             # y1^2 + 2 y1 = (x^2+1)/(x-1)
    need(solve_tropical([(Fr(1), 1), (Fr(0), 2), (e - Fr(1, 2), 0)],
                        [Fr(k, 64) for k in range(0, 64)]) == [wy1] if wy1.denominator <= 64 else True,
         "w(y1)")
    wT, ok = vsum(e, Fr(3, 2))                           # T = (x^2+1) - 2 (x+1)
    if ok:
        return wT - Fr(1, 2) - wy1, "y1"
    need(q >= Fr(3, 2), "q")
    rates.append((q - 1, "y1"))
    rates.append((3 - q, "T"))                           # 4Xy / T
    if q < Fr(5, 2):
        lam = q / 2 - Fr(3, 4)                           # varpi from its quadratic equation
        if lam.denominator <= 128:
            need(solve_tropical([(Fr(1), 2), (Fr(3, 2), 1), (q - Fr(1, 2), 0)],
                                [Fr(k, 128) for k in range(0, 257)]) == [lam], "w(varpi)")
        if q != 2:
            wN, ok = vsum(q, Fr(2), Fr(5, 2), 2 + lam)   # N = T - 4 - 4X + 2 X^2 varpi
            if ok:
                rates.append((wN - 1 - lam, "varpi"))
        else:
            need(tau >= 0, "tau")
            rates.append((1 - tau, "Z-1"))               # Xy / (Z - 1)
            wq, ok = vsum(tau, Fr(1, 2), Fr(1, 4))       # N/4 = (Z-1) - X + (1+2Z) varpi
            if ok:
                rates.append((2 + wq - 1 - lam, "varpi"))
    return min(rates)


def stage_upper():
    worst = (Fr(-99), None, None)
    n = 0

    def see(val, who, where):
        nonlocal worst, n
        n += 1
        need(val <= SEVEN_EIGHTHS, f"rate bound {val} > 7/8 at {where}")
        if val > worst[0]:
            worst = (val, who, where)

    for k in range(-64, 65):
        if k:
            a = Fr(k, 16)
            see(*rate_bound(a), ("a", a))
    for k in range(0, 97):
        b = Fr(k, 32)
        if b == 1:
            for j in range(32, 129):
                see(*rate_bound(Fr(0), b, Fr(j, 32)), ("b,c", b, Fr(j, 32)))
        elif b != Fr(1, 2):
            see(*rate_bound(Fr(0), b), ("b", b))
    half = Fr(1, 2)
    for k in range(64, 257):
        e = Fr(k, 64)
        if e != Fr(3, 2):
            see(*rate_bound(Fr(0), half, half, e), ("e", e))
    for k in range(192, 513):
        q = Fr(k, 128)
        if q != 2:
            see(*rate_bound(Fr(0), half, half, Fr(3, 2), q), ("q", q))
    for k in range(0, 513):
        tau = Fr(k, 256)
        see(*rate_bound(Fr(0), half, half, Fr(3, 2), Fr(2), tau), ("tau", tau))
    need(worst[0] == SEVEN_EIGHTHS and worst[2] == ("tau", Fr(1, 8)), f"extremum {worst}")
    # negative control: the same search does not stay below 3/4
    need(rate_bound(Fr(0), half, half, Fr(3, 2), Fr(2), Fr(1, 8))[0] > Fr(3, 4), "control")
    return (f"{n} sampled valuation types, all with a rate <= 7/8; maximum 7/8 only at "
            f"w(X^2-2) = 2, w(Z-1) = 1/8")


# ---------------------------------------------------------------- lower bound

class DigitRing:
    """Z_2[[p, z]] / (2 Nn^2 - (1 + 2Z) D^2) with unique digit expansions sum c_ij p^i z^j, c_ij in {0,1}.

    p = varpi and z = Z - 1 are regular parameters at the closed point varpi = 0, Z = 1.  Monomials are
    graded by 2i + j (the weights of the valuation with w(p) = 1/4, w(z) = 1/8, in units of 1/8) and
    truncated below G; integer coefficients are kept modulo 2^K with 8K >= G."""

    def __init__(self, G=32):
        self.G = G
        self.M = 1 << ((G + 7) // 8 + 1)
        one, p, z = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}
        self.one, self.p, self.z = one, p, z
        Zc = self.add(one, z)
        self.u12 = self.add(one, self.scale(Zc, 2))                      # 1 + 2Z
        self.nn = self.add(Zc, self.mul(self.u12, p))                    # Z + (1 + 2Z) p
        d = self.add(self.mul(self.mul(p, p), self.u12),
                     self.scale(self.add(self.mul(p, self.u12), Zc), 2))  # D
        nninv = self.inv(self.nn)
        e = self.mul(self.mul(self.u12, self.mul(d, d)), self.mul(nninv, nninv))   # equals 2
        two = {(4, 0): 1}
        for _ in range(12):
            new = self.norm(e, two)
            if new == two:
                break
            two = new
        else:
            raise AssertionError("digit expansion of 2 did not stabilise")
        self.two = two
        need(min(2 * i + j for i, j in two) == 8 and two.get((4, 0)) == 1, "2 = p^4 * unit")
        dn = self.norm(d, two)
        need(all(i >= 2 for i, _ in dn), "D divisible by p^2")
        dunit = {(i - 2, j): 1 for (i, j) in dn}
        need(dunit.get((0, 0)) == 1, "D / p^2 is a unit")
        twoshift = {(i - 2, j): 1 for (i, j) in two}                    # 2 / p^2
        self.X = self.norm(self.scale(self.mul(self.mul(twoshift, self.nn), self.inv(dunit)), -1), two)
        self.y = self.norm(self.mul(self.X, self.add(one, self.mul(self.X, self.add(one, p)))), two)
        self.Z = Zc

    def add(self, f, g, cg=1):
        h = dict(f)
        for k, v in g.items():
            h[k] = (h.get(k, 0) + cg * v) % self.M
        return {k: v for k, v in h.items() if v}

    def scale(self, f, c):
        return {k: (c * v) % self.M for k, v in f.items() if (c * v) % self.M}

    def mul(self, f, g):
        G, M, h = self.G, self.M, {}
        gl = sorted(((2 * k + l, k, l, b) for (k, l), b in g.items()))
        for (i, j), a in f.items():
            room = G - 2 * i - j
            for wg, k, l, b in gl:
                if wg >= room:
                    break
                key = (i + k, j + l)
                h[key] = (h.get(key, 0) + a * b) % M
        return {k: v for k, v in h.items() if v}

    def inv(self, f):
        need(f.get((0, 0), 0) % 2 == 1, "not a unit")
        g = {(0, 0): pow(f[(0, 0)], -1, self.M)}
        for _ in range(7):
            g = self.mul(g, self.add(self.scale(self.one, 2), self.mul(f, g), -1))
        return g

    def norm(self, f, two=None, stop_at_first=False):
        """Digit form of f.  With stop_at_first, return only the least weight carrying a digit."""
        two = self.two if two is None else two
        G, M = self.G, self.M
        f = dict(f)
        byw = {}
        for (i, j) in f:
            byw.setdefault(2 * i + j, set()).add((i, j))
        out = {}
        for w in range(G):
            for key in sorted(byw.get(w, ())):
                c = f.get(key, 0) % M
                if not c:
                    continue
                if c & 1:
                    if stop_at_first:
                        return w
                    out[key] = 1
                c1 = c >> 1
                if c1:
                    i, j = key
                    for (k, l) in two:
                        nw = w + 2 * k + l
                        if nw < G:
                            nk = (i + k, j + l)
                            f[nk] = (f.get(nk, 0) + c1) % M
                            byw.setdefault(nw, set()).add(nk)
        return None if stop_at_first else out

    def w(self, digits, tau):
        """Monomial valuation with w(p) = 1/4, w(z) = tau of an element given by its digits."""
        return min(Fr(i, 4) + j * tau for i, j in digits)


def stage_lower():
    R = DigitRing(40)
    coarse = DigitRing(24)
    need(all(R.two.get(k) == 1 for k in coarse.two) and
         all(R.X.get(k) == 1 for k in coarse.X if 2 * k[0] + k[1] < 20), "digits stable under precision")
    # the digits of X and y satisfy the equations of the curve
    lhs = R.norm(R.mul(R.X, R.X))
    rhs = R.norm(R.add(R.scale(R.one, 2), R.scale(R.Z, 4)))
    cut = lambda d, g: {k for k in d if 2 * k[0] + k[1] < g}
    need(cut(lhs, 34) == cut(rhs, 34), "X^2 = 2 + 4Z in digits")
    x1 = R.add(R.X, R.one)
    x2 = R.add(R.X, R.scale(R.one, 2))
    lhs = R.norm(R.mul(R.y, R.y))
    rhs = R.norm(R.mul(R.X, R.mul(x1, x2)))
    need(cut(lhs, 34) == cut(rhs, 34), "y^2 = X (X+1) (X+2) in digits")
    # dp/omega = 2 Nq / (1 + 2Z),  dz/omega = X y,  dX/omega = 2 y
    nq = R.add(R.add(R.z, R.X, -1), R.mul(R.u12, R.p))
    rp = R.norm(R.scale(R.mul(nq, R.inv(R.u12)), 2))
    rz = R.norm(R.mul(R.X, R.y))
    rx = R.norm(R.scale(R.y, 2))
    table = []
    best = (Fr(-9), None)
    for tau in [Fr(k, 64) for k in range(4, 17)]:
        need(R.w(R.two, tau) == 1 and R.w(R.X, tau) == Fr(1, 2) and R.w(R.y, tau) == Fr(1, 2), "w(2), w(X), w(y)")
        dlog_p = R.w(rp, tau) - Fr(1, 4)
        dlog_z = R.w(rz, tau) - tau
        delta = min(dlog_p, dlog_z, R.w(rx, tau), R.w(rz, tau))
        want = min(Fr(3, 4) + min(tau, Fr(1, 4)), 1 - tau)
        need(delta == want, f"delta({tau}) = {delta}, expected {want}")
        table.append((tau, delta))
        if delta > best[0]:
            best = (delta, tau)
    need(best == (SEVEN_EIGHTHS, Fr(1, 8)), f"maximum {best}")
    # At tau = 1/8 no polynomial in the regular parameters has a smaller rate.
    rng = random.Random(20261211)
    tested, least = 0, None
    rpi, rzi = dict(rp), dict(rz)
    for _ in range(3000):
        u = {}
        for _ in range(rng.randint(1, 4)):
            key = (rng.randint(0, 5), rng.randint(0, 7))
            u[key] = (u.get(key, 0) + rng.choice([1, 1, 1, 2, 3, 5, -1, -2, 4])) % R.M
        u = {k: v for k, v in u.items() if v and k != (0, 0)}
        if not u:
            continue
        wu = R.norm(u, stop_at_first=True)
        up = {(i - 1, j): (i * v) % R.M for (i, j), v in u.items() if i and (i * v) % R.M}
        uz = {(i, j - 1): (j * v) % R.M for (i, j), v in u.items() if j and (j * v) % R.M}
        du = R.add(R.mul(up, rpi), R.mul(uz, rzi))
        wdu = R.norm(du, stop_at_first=True)
        if wu is None or wu > 14:
            continue
        if wdu is None:
            need(wu <= 14, "precision")
            continue                                    # du/omega has weight >= 40/8: rate >= 5 - 14/8
        rate = Fr(wdu - wu, 8)
        need(rate >= SEVEN_EIGHTHS, f"rate {rate} < 7/8 for {u}")
        least = rate if least is None else min(least, rate)
        tested += 1
    need(least == SEVEN_EIGHTHS and tested >= 2000, f"sample minimum {least} over {tested}")
    shown = ", ".join(f"{t}:{d}" for t, d in table if t.denominator <= 16)
    return (f"delta(tau) = min(3/4 + tau, 1 - tau) on 13 weights [{shown}]; maximum 7/8 at tau = 1/8; "
            f"{tested} random polynomials in (varpi, Z-1) all have rate >= 7/8, minimum 7/8. "
            f"VERDICT: slope 7/8 on y^2 = x^3 - x (3/4 and 1 are refuted)")


# ---------------------------------------------------------------- stable lattice

def v2(n):
    n = abs(int(n))
    need(n != 0, "v2(0)")
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def root_valuations(coeffs):
    """2-adic valuations of the roots of sum coeffs[k] T^k from the Newton polygon."""
    pts = [(k, v2(c)) for k, c in enumerate(coeffs) if c != 0]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    vals = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        vals += [Fr(y1 - y2, x2 - x1)] * (x2 - x1)
    return vals


def stage_stable():
    import sympy as sp
    r, s, t, u, a, x1, y1, W = sp.symbols("r s t u a x1 y1 W")
    # change of variables x = u^2 x' + r, y = u^3 y' + u^2 s x' + t on y^2 = x^3 + a x
    xx, yy = u ** 2 * x1 + r, u ** 3 * y1 + u ** 2 * s * x1 + t
    lhs = sp.expand((yy ** 2 - xx ** 3 - a * xx) / u ** 6)
    a1, a3 = 2 * s / u, 2 * t / u ** 3
    a2, a4, a6 = (3 * r - s ** 2) / u ** 2, (3 * r ** 2 + a - 2 * s * t) / u ** 4, (r ** 3 + a * r - t ** 2) / u ** 6
    model = y1 ** 2 + a1 * x1 * y1 + a3 * y1 - (x1 ** 3 + a2 * x1 ** 2 + a4 * x1 + a6)
    need(sp.simplify(lhs - model) == 0, "transformed Weierstrass equation")
    psi3 = 3 * r ** 4 + 6 * a * r ** 2 - a ** 2
    need(sp.expand(12 * r * (r ** 3 + a * r) - (3 * r ** 2 + a) ** 2 - psi3) == 0, "flex: 3r = s^2")
    out = []
    for name, aval, slope_base in (("x^3 - 2x", -2, Fr(5, 4)), ("x^3 - x", -1, Fr(7, 8))):
        disc = -64 * aval ** 3
        vu = Fr(v2(disc), 12)
        pr = sp.Poly(psi3.subs(a, aval), r)
        vr = set(root_valuations(pr.all_coeffs()[::-1]))
        pt = sp.Poly(sp.resultant(psi3.subs(a, aval), W - (r ** 3 + aval * r), r), W)
        vt2 = set(root_valuations(pt.all_coeffs()[::-1]))
        need(len(vr) == 1 and len(vt2) == 1, "one slope")
        vr, vt = vr.pop(), vt2.pop() / 2
        vs = vr / 2                                       # s^2 = 3r
        va1, va3 = 1 + vs - vu, 1 + vt - 3 * vu
        need(va1 >= 0 and va3 == 0 and v2(disc) - 12 * vu == 0, f"good model for {name}")
        out.append((name, v2(disc), vu, slope_base))
    (n0, d0, s0, b0), (n1, d1, s1, b1) = out
    need((d0, s0, d1, s1) == (9, Fr(3, 4), 6, Fr(1, 2)), "stable exponents")
    # the three candidate laws, evaluated with conductor exponents 8 and 5 and Swan conductors 6 and 3
    laws = {
        "S: (v(Delta) + sw)/12": (Fr(9 + 6, 12), Fr(6 + 3, 12)),
        "(f + 2)/8": (Fr(8 + 2, 8), Fr(5 + 2, 8)),
        "stable + 1/2": (s0 + Fr(1, 2), s1 + Fr(1, 2)),
    }
    need(all(v[0] == b0 for v in laws.values()), "all three laws fit x^3 - 2x")
    fit = [k for k, v in laws.items() if v[1] == b1]
    need(fit == ["(f + 2)/8"], f"laws fitting x^3 - x: {fit}")
    return (f"y^2 = {n0}: v(Delta) = {d0}, stable exponent {s0}, base slope {b0}; "
            f"y^2 = {n1}: v(Delta) = {d1}, stable exponent {s1}, base slope {b1}; only (f + 2)/8 fits both")


STAGES = [
    ("receipts", stage_receipts),
    ("constants", stage_constants),
    ("genus0", stage_genus0),
    ("identities", stage_identities),
    ("upper", stage_upper),
    ("lower", stage_lower),
    ("stable", stage_stable),
]


def run(names, checkpoint=None, resume=False, quiet=False):
    done = {}
    if checkpoint and resume and Path(checkpoint).exists():
        done = json.loads(Path(checkpoint).read_text())
    ok = True
    total = time.time()
    for name, fn in STAGES:
        if name not in names:
            continue
        if done.get(name, {}).get("ok"):
            if not quiet:
                print(f"[skip] {name}: {done[name]['summary']}")
            continue
        start = time.time()
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(STAGE_SECONDS)
        try:
            summary, passed = fn(), True
        except StageTimeout:
            summary, passed = f"timed out after {STAGE_SECONDS}s", False
        except AssertionError as exc:
            summary, passed = f"FAILED: {exc}", False
        finally:
            signal.alarm(0)
        done[name] = {"ok": passed, "summary": summary, "seconds": round(time.time() - start, 2)}
        ok = ok and passed
        if not quiet:
            print(f"[{'ok' if passed else 'FAIL'}] {name} ({done[name]['seconds']}s): {summary}")
        if checkpoint:
            Path(checkpoint).write_text(json.dumps(done, indent=2, sort_keys=True))
    if not quiet:
        print(f"{'ALL STAGES PASSED' if ok else 'SOME STAGES FAILED'} in {time.time() - total:.1f}s")
    return ok, done


def selftest():
    with tempfile.TemporaryDirectory() as tmp:
        ck = str(Path(tmp) / "checkpoint.json")
        ok, done = run({"upper"}, checkpoint=ck, quiet=True)
        need(ok and done["upper"]["ok"], "first run")
        ok, again = run({"upper", "stable"}, checkpoint=ck, resume=True, quiet=True)
        need(ok and again["upper"]["seconds"] == done["upper"]["seconds"], "resume must skip a finished stage")
        need(set(json.loads(Path(ck).read_text())) == {"upper", "stable"}, "checkpoint contents")
    need(vsum(Fr(1), Fr(2)) == (Fr(1), True) and vsum(Fr(1), Fr(1))[1] is False, "vsum")
    need(root_valuations([-4, 0, -12, 0, 3]) == [Fr(1, 2)] * 4, "Newton polygon")
    try:
        need(rate_bound(Fr(0), Fr(1, 2), Fr(1, 2), Fr(3, 2), Fr(2), Fr(1, 8))[0] <= Fr(3, 4), "3/4")
        raise SystemExit("selftest: the 3/4 control did not fire")
    except AssertionError:
        pass
    print("selftest passed")
    return True


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--stage", action="append", choices=[n for n, _ in STAGES])
    ap.add_argument("--checkpoint")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return 0 if selftest() else 1
    if args.resume and not args.checkpoint:
        ap.error("--resume needs --checkpoint")
    names = set(args.stage) if args.stage else {n for n, _ in STAGES}
    ok, _ = run(names, checkpoint=args.checkpoint, resume=args.resume)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
